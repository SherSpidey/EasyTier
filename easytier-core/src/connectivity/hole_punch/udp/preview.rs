//! ChatLink interoperability preview. One inferred mapping per attempt.
//! The rendezvous and the remote listener both use stock 2.7.1 RPCs.
use super::{
    SelectPunchListener, SendPunchPacketCone, UdpHolePunchRuntime, UdpHolePunchSignaling,
    UdpNatType, UdpPunchSocket,
};
use crate::{
    config::PeerId,
    packet::{HOLE_PUNCH_PACKET_BODY_LEN, hole_punch_packet_tid, new_hole_punch_packet},
    socket::{
        IpVersion,
        udp::{UdpBindOptions, VirtualUdpSocket},
    },
};
use std::{
    collections::VecDeque,
    net::{IpAddr, Ipv4Addr, SocketAddr},
    sync::{Arc, Mutex, OnceLock},
    time::{Duration, Instant},
};
use tokio::time::{sleep, timeout};

// No addresses, ports, peer IDs, transaction IDs or credentials in the
// diagnostic stream. The short label only groups attempts within a process.
// Inbound calls have no remote ID at this layer.
pub(super) struct Round {
    started: Instant,
    role: &'static str,
    peer: u16,
    pub(super) alternate: bool,
    pub(super) stage: &'static str,
    local: usize,
    remote: usize,
    pick: &'static str,
    tx: u8,
    rx: bool,
}

impl Round {
    pub(super) fn outbound(peer: PeerId) -> Self {
        use std::hash::{BuildHasher, RandomState};
        static LABELS: OnceLock<RandomState> = OnceLock::new();
        let label = LABELS.get_or_init(RandomState::new).hash_one(peer);
        Self {
            started: Instant::now(),
            role: "out",
            peer: (label % 65535 + 1) as u16,
            alternate: false,
            stage: "lookup",
            local: 0,
            remote: 0,
            pick: "none",
            tx: 0,
            rx: false,
        }
    }

    // Only alternate on the next normally scheduled round after real sends
    // and a completed signaling exchange. Never retry an invalid observation.
    pub(super) fn try_alternate_next(&self) -> bool {
        !self.alternate && self.stage == "no_reply" && self.tx == 2 && !self.rx
    }
}

impl Drop for Round {
    fn drop(&mut self) {
        if enabled() {
            eprintln!(
                "CL_MESH_2:{}:{}:{}:{}:{}:{}:{}:{}:{}",
                self.role,
                self.peer,
                self.stage,
                self.local,
                self.remote,
                self.pick,
                self.tx,
                u8::from(self.rx),
                self.started.elapsed().as_millis().min(60000)
            );
        }
    }
}

pub(crate) fn udp_exits(samples: impl Iterator<Item = SocketAddr>) -> Vec<Ipv4Addr> {
    let mut exits = Vec::new();
    for ip in samples.filter_map(|s| match s.ip() {
        IpAddr::V4(ip) if public(ip) => Some(ip),
        _ => None,
    }) {
        if !exits.contains(&ip) {
            exits.push(ip);
            if exits.len() == 8 {
                break;
            }
        }
    }
    exits
}

pub(crate) fn enabled() -> bool {
    static ENABLED: OnceLock<bool> = OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var("CHATLINK_MESH_PREVIEW").as_deref() == Ok("1"))
}

fn public(ip: Ipv4Addr) -> bool {
    let [a, b, c, _] = ip.octets();
    a != 0
        && a < 224
        && !ip.is_private()
        && !ip.is_loopback()
        && !ip.is_link_local()
        && !ip.is_documentation()
        && !(a == 100 && (64..=127).contains(&b))
        && !(a == 198 && (b == 18 || b == 19))
        && !(a == 192 && b == 0 && c == 0)
        && !(a == 192 && b == 88 && c == 99)
}

fn label(name: &str, size: usize) -> bool {
    name.strip_prefix("chatlink-")
        .is_some_and(|s| s.len() == size && s.bytes().all(|b| b.is_ascii_hexdigit()))
}

pub(crate) fn workspace(network: &str) -> bool {
    enabled() && label(network, 32)
}

pub(in super::super) fn workspace_peer(
    route: &crate::proto::core_peer::peer::Route,
    network: &str,
    active: bool,
) -> bool {
    active && label(network, 32) && label(&route.hostname, 16)
}

pub(super) fn eligible(local: UdpNatType, remote: UdpNatType, me: PeerId, peer: PeerId) -> bool {
    // The hard side owns the fresh socket. Avoid two simultaneous initiators
    // when the NAT classification changes during discovery.
    me != peer
        && ((local.is_sym() && remote.is_cone())
            || (local.is_hard_sym() && remote.is_easy_sym())
            || (local.is_easy_sym() && remote.is_easy_sym() && me < peer)
            || (local.is_hard_sym() && remote.is_hard_sym() && me < peer))
}

#[derive(Default)]
struct Budget(VecDeque<Instant>);

impl Budget {
    fn admit(&mut self, now: Instant) -> Duration {
        let period = Duration::from_secs(120);
        while self
            .0
            .front()
            .is_some_and(|t| now.duration_since(*t) >= period)
        {
            self.0.pop_front();
        }
        if self.0.len() >= 3 {
            return period.saturating_sub(now.duration_since(self.0[0]));
        }
        if let Some(last) = self.0.back() {
            // Each hard/hard round can lease two of four listeners. The
            // peer retires idle listeners after 40 s on a 5 s tick. With a
            // 30 s gap the third round starts after the first has retired,
            // allowing up to 15 s for the first round to finish.
            let delay = Duration::from_secs(30).saturating_sub(now.duration_since(*last));
            if !delay.is_zero() {
                return delay;
            }
        }
        self.0.push_back(now);
        Duration::ZERO
    }
}

pub(super) fn reserve() -> Duration {
    static BUDGET: OnceLock<Mutex<Budget>> = OnceLock::new();
    BUDGET
        .get_or_init(Default::default)
        .lock()
        .unwrap()
        .admit(Instant::now())
}

fn valid(addr: SocketAddr) -> bool {
    matches!(addr.ip(), IpAddr::V4(ip) if public(ip)) && addr.port() >= 1024
}

const REPLY_INTERVAL_MS: u32 = 360;

pub(super) fn is_preview_exchange(request: &SendPunchPacketCone) -> bool {
    enabled()
        && request.packet_count_per_batch == 1
        && request.packet_batch_count == 2
        && request.packet_interval_ms == REPLY_INTERVAL_MS
}

// The control-plane call tells us that signaling worked. Only a matching
// datagram on the selected listener is evidence of inbound UDP. Keep the
// observer alive for the entire window, even when both sends succeed.
pub(super) async fn respond<S: VirtualUdpSocket + 'static>(
    socket: Arc<S>,
    request: &SendPunchPacketCone,
    observer: crate::socket::udp::UdpHolePunchObserver,
) -> anyhow::Result<()> {
    let mut trace = Round::outbound(0);
    trace.role = "in";
    trace.peer = 0;
    trace.stage = "invalid";
    anyhow::ensure!(
        valid(request.dest_addr) && valid(request.listener_mapped_addr),
        "invalid preview address"
    );
    let packet =
        new_hole_punch_packet(request.transaction_id, HOLE_PUNCH_PACKET_BODY_LEN).into_bytes();
    let observed = || {
        observer
            .source_addr()
            .filter(|source| valid(*source) && source.ip() == request.dest_addr.ip())
    };
    trace.stage = "send";
    for _ in 0..2 {
        let destination = observed().unwrap_or(request.dest_addr);
        if socket.send_to(&packet, destination).await.is_ok() {
            trace.tx += 1;
            trace.stage = "responded";
        }
        sleep(Duration::from_millis(REPLY_INTERVAL_MS.into())).await;
    }
    trace.rx = observed().is_some();
    if trace.tx == 0 {
        trace.stage = "send_failed";
        eprintln!("CL_MESH_1:send_failed");
        anyhow::bail!("preview response unavailable");
    } else if trace.rx {
        trace.stage = "seen";
        eprintln!("CL_MESH_1:peer_seen");
    } else {
        trace.stage = if observer.source_addr().is_some() {
            "wrong_source"
        } else {
            "silent"
        };
        eprintln!("CL_MESH_1:peer_silent");
    }
    Ok(())
}

// STUN replies may arrive out of order. Only the additional bind is known
// to come last. Do not infer a stride from two samples or mixed egresses.
pub(crate) fn observed_step(
    samples: impl Iterator<Item = SocketAddr>,
    extra: Option<SocketAddr>,
) -> Option<i32> {
    let extra = extra.filter(|a| valid(*a))?;
    let mut ports = std::collections::BTreeSet::new();
    for addr in samples {
        if addr.ip() != extra.ip() || !valid(addr) {
            return None;
        }
        ports.insert(i32::from(addr.port()));
    }
    let tail = i32::from(extra.port());
    let base = if tail > *ports.last()? {
        *ports.last()?
    } else if tail < *ports.first()? {
        *ports.first()?
    } else {
        return None;
    };
    let step = tail - base;
    (ports.len() >= 2
        && (1..=16).contains(&step.abs())
        && ports
            .iter()
            .zip(ports.iter().skip(1))
            .all(|(a, b)| b - a == step.abs()))
    .then_some(step)
}

// Reduce the lab's ranked windows to ONE prediction. A peer never receives a
// list of ports. Require repeat evidence of the same egress and a small step.
fn next_mapping(samples: &[SocketAddr]) -> Option<SocketAddr> {
    let last = *samples.last()?;
    let prev = samples.iter().rev().skip(1).find(|a| a.ip() == last.ip())?;
    let step = i32::from(last.port()) - i32::from(prev.port());
    if samples.windows(2).any(|pair| {
        !valid(pair[0])
            || pair[0].ip() != last.ip()
            || i32::from(pair[1].port()) - i32::from(pair[0].port()) != step
    }) {
        return None;
    }
    if !(1..=16).contains(&step.abs()) || !valid(last) || !valid(*prev) {
        return None;
    }
    if step > 0
        && !super::prediction::forward_windows(samples.iter().copied())
            .iter()
            .any(|(ip, base, n)| {
                IpAddr::V4(*ip) == last.ip() && *base == last.port() && *n >= step as u16
            })
    {
        return None;
    }
    let next = u16::try_from(i32::from(last.port()) + step).ok()?;
    (next >= 1024).then(|| SocketAddr::new(last.ip(), next))
}

// Some shared egresses allocate monotonically but interleave other users'
// allocations. On a later round, one small observed step is a better second
// hypothesis than re-advertising the STUN port unconditionally. Only vary
// our own advertised mapping. No extra sends, destinations or STUN probes.
fn interleaved_mapping(samples: &[SocketAddr]) -> Option<SocketAddr> {
    let &[a, b, c] = samples else { return None };
    if !samples.iter().all(|s| valid(*s) && s.ip() == c.ip()) {
        return None;
    }
    let first = i32::from(b.port()) - i32::from(a.port());
    let second = i32::from(c.port()) - i32::from(b.port());
    if first.signum() != second.signum()
        || first == second
        || !(1..=4).contains(&first.abs())
        || !(1..=4).contains(&second.abs())
    {
        return None;
    }
    let step = first.signum() * first.abs().min(second.abs());
    let port = u16::try_from(i32::from(c.port()) + step).ok()?;
    (port >= 1024).then(|| SocketAddr::new(c.ip(), port))
}

async fn bind<R: UdpHolePunchRuntime>(runtime: &R) -> anyhow::Result<Arc<R::Socket>> {
    UdpHolePunchRuntime::bind_udp(
        runtime,
        UdpBindOptions::hole_punch_control()
            .with_context(runtime.socket_context().with_ip_version(IpVersion::V4)),
    )
    .await
}

pub(super) async fn attempt<R: UdpHolePunchRuntime, S: UdpHolePunchSignaling + 'static>(
    runtime: Arc<R>,
    signaling: Arc<S>,
    peer: PeerId,
    remote_nat: UdpNatType,
    trace: &mut Round,
) -> anyhow::Result<Option<UdpPunchSocket>> {
    // RoutePeerInfo publishes NAT types, but not peer public IPs. A fresh
    // DirectConnector observation must agree with this peer's UDP listener.
    let Some((expected, observed)) = signaling
        .preview_address(peer)
        .await
        .filter(|(ips, _)| !ips.is_empty() && ips.len() <= 8 && ips.iter().copied().all(public))
    else {
        eprintln!("CL_MESH_1:no_address");
        return Ok(None);
    };
    trace.remote = expected.len();
    let tid = rand::random::<u32>();
    let select = || {
        signaling.select_punch_listener(
            peer,
            SelectPunchListener {
                force_new: remote_nat.is_sym(),
                prefer_port_mapping: false,
                transaction_id: Some(tid),
            },
        )
    };
    // A cone peer has one stable listener. Prepare it before taking the
    // time-sensitive local samples. Its 30 s lease exceeds our 15 s round.
    // For a symmetric peer keep its two observations immediately adjacent.
    trace.stage = "listener";
    let prepared = if remote_nat.is_cone() {
        Some(select().await?)
    } else {
        None
    };
    trace.stage = "stun";
    let mut samples = Vec::new();
    let mut controls = Vec::new();
    for i in 0..3 {
        if i != 0 {
            sleep(Duration::from_millis(230)).await;
        }
        let socket = bind(runtime.as_ref()).await?;
        let resolved = runtime.resolve_udp_public_addr(socket.clone()).await?;
        if !valid(resolved.mapped_addr) {
            anyhow::bail!("no public mapping");
        }
        samples.push(resolved.mapped_addr);
        trace.local = udp_exits(samples.iter().copied()).len();
        controls.push((socket, resolved));
    }
    eprintln!("CL_MESH_1:sampled");
    let offset = i32::from(samples[0].port()) - i32::from(controls[0].0.local_addr()?.port());
    let stable = controls.iter().all(|(s, r)| {
        r.mapped_addr.ip() == samples[0].ip()
            && s.local_addr()
                .is_ok_and(|a| i32::from(r.mapped_addr.port()) - i32::from(a.port()) == offset)
    });
    // A stable offset is a property of new sockets. For irregular mappings
    // keep the live socket that actually observed the address. It may still
    // change toward the peer, so only a matching reply can validate it.
    let (data, local) = if stable {
        let socket = bind(runtime.as_ref()).await?;
        let port = i32::from(socket.local_addr()?.port()) + offset;
        if (1024..=65535).contains(&port) {
            if offset == 0 {
                eprintln!("CL_MESH_1:preserving");
            } else {
                eprintln!("CL_MESH_1:shifted");
            }
            (socket, SocketAddr::new(samples[0].ip(), port as u16))
        } else {
            eprintln!("CL_MESH_1:observed");
            (controls[2].0.clone(), samples[2])
        }
    } else if let Some(addr) = next_mapping(&samples) {
        eprintln!("CL_MESH_1:predicted");
        (bind(runtime.as_ref()).await?, addr)
    } else if trace.alternate
        && remote_nat.is_cone()
        && let Some(addr) = interleaved_mapping(&samples)
    {
        eprintln!("CL_MESH_1:interleaved");
        (bind(runtime.as_ref()).await?, addr)
    } else {
        eprintln!("CL_MESH_1:observed");
        (controls[2].0.clone(), samples[2])
    };
    anyhow::ensure!(valid(local), "unusable mapping");
    // Some deployments switch between hard and incremental as egresses
    // change. A hard label alone is never a reason to guess a remote port.
    // Use two independent observations only for inferring a stride.
    trace.stage = "listener";
    let previous = if remote_nat.is_hard_sym() {
        let observation = signaling
            .select_punch_listener(
                peer,
                SelectPunchListener {
                    force_new: true,
                    prefer_port_mapping: false,
                    transaction_id: None,
                },
            )
            .await?
            .listener_mapped_addr;
        sleep(Duration::from_millis(230)).await;
        Some(observation)
    } else {
        None
    };
    let response = match prepared {
        Some(response) => response,
        None => select().await?,
    };
    let endpoint = response.listener_mapped_addr;
    trace.stage = "invalid";
    let IpAddr::V4(ip) = endpoint.ip() else {
        anyhow::bail!("not IPv4");
    };
    anyhow::ensure!(
        response.transaction_id == Some(tid) && valid(endpoint),
        "invalid listener"
    );
    // Compare both observations against the same snapshot. The first
    // observation can explain a failed attempt but cannot authorize a send.
    let first_known = match previous {
        Some(addr) if valid(addr) => Some(expected.iter().any(|v| IpAddr::V4(*v) == addr.ip())),
        Some(_) => {
            eprintln!("CL_MESH_1:changed");
            return Ok(None);
        }
        None => None,
    };
    if !expected.contains(&ip) {
        trace.stage = "unverified";
        trace.pick = match first_known {
            Some(true) => "drift",
            Some(false) => "missing",
            None => "none",
        };
        eprintln!("CL_MESH_1:changed");
        return Ok(None);
    }
    let mut destination = endpoint;
    trace.pick = if expected.len() > 1 {
        "multi"
    } else {
        "observed"
    };
    if let Some(inc) = remote_nat.get_inc_of_easy_sym() {
        // A zero hint means the original peer RPC or no consistent stride.
        // Keep EasyTier's single-step fallback. Never expand into a range.
        let delta = match (inc, observed) {
            (true, 0) => 1,
            (false, 0) => -1,
            (true, 1..=16) | (false, -16..=-1) => observed,
            _ => {
                trace.stage = "unsupported";
                eprintln!("CL_MESH_1:unsupported");
                return Ok(None);
            }
        };
        let port = u16::try_from(i32::from(endpoint.port()) + delta).ok();
        let Some(port) = port.filter(|p| *p >= 1024) else {
            return Ok(None);
        };
        destination.set_port(port);
        trace.pick = "step";
    } else if let Some(previous) = previous {
        // The peer may return the same live listener twice when its pool
        // is full. Do not extrapolate a zero/irregular step. The actual
        // selected socket remains bound for this transaction.
        if previous.ip() != endpoint.ip() {
            // A different IP invalidates the stride estimate. The current
            // listener has independently passed the checks above.
            trace.pick = if first_known == Some(true) {
                "switched"
            } else {
                "split"
            };
            eprintln!("CL_MESH_1:observed_peer");
        } else if previous == endpoint {
            trace.pick = "reused";
            eprintln!("CL_MESH_1:listener_reused");
        } else if let Some(next) = next_mapping(&[previous, endpoint]) {
            // Two points have only one difference. When the previous
            // transaction went unanswered, test the verified listener itself
            // on this round instead of assuming that difference repeats.
            if trace.alternate {
                trace.pick = "retained";
                eprintln!("CL_MESH_1:observed_peer");
            } else {
                destination = next;
                trace.pick = "step";
            }
        } else {
            eprintln!("CL_MESH_1:observed_peer");
        }
    } else if !remote_nat.is_cone() {
        trace.stage = "unsupported";
        return Ok(None);
    }
    eprintln!("CL_MESH_1:attempting");
    let packet = new_hole_punch_packet(tid, HOLE_PUNCH_PACKET_BODY_LEN).into_bytes();
    trace.stage = "send";
    data.send_to(&packet, destination).await?;
    trace.tx = 1;
    trace.stage = "signal";
    // Only the selected peer is contacted, via the workspace's scoped RPC.
    // No random fallback, fanout, port ranges or parallel socket arrays.
    let signal = signaling.send_punch_packet_cone(
        peer,
        SendPunchPacketCone {
            listener_mapped_addr: endpoint,
            dest_addr: local,
            transaction_id: tid,
            packet_count_per_batch: 1,
            packet_batch_count: 2,
            packet_interval_ms: REPLY_INTERVAL_MS,
        },
    );
    let receive = async {
        let mut buf = [0u8; 2048];
        // The initial datagram can arrive before the peer's first outbound
        // packet. Reuse the same socket, destination and transaction once.
        let retry = sleep(Duration::from_millis(250));
        tokio::pin!(retry);
        let mut retried = false;
        loop {
            let (n, source) = tokio::select! {
                biased;
                received = data.recv_from(&mut buf) => received?,
                _ = &mut retry, if !retried => {
                    retried = true;
                    data.send_to(&packet,destination).await?;
                    trace.tx += 1;
                    continue;
                }
            };
            if hole_punch_packet_tid(&buf[..n], HOLE_PUNCH_PACKET_BODY_LEN) == Some(tid) {
                if valid(source) && source.ip() == endpoint.ip() {
                    trace.rx = true;
                    return Ok::<SocketAddr, std::io::Error>(source);
                }
                trace.stage = "wrong_source";
            }
        }
    };
    let (ok, answer) = tokio::join!(signal, timeout(Duration::from_millis(1900), receive));
    let Ok(source) = answer else {
        ok?;
        if trace.stage != "wrong_source" {
            trace.stage = "no_reply";
        }
        eprintln!("CL_MESH_1:waiting");
        return Ok(None);
    };
    let source = source?;
    eprintln!("CL_MESH_1:ack_seen");
    trace.stage = "ack";
    if ok.is_err() {
        eprintln!("CL_MESH_1:handshake_failed");
        return Ok(None);
    }
    // Only a valid transaction can enter EasyTier's normal authenticated
    // transport. The worker still requires server identity and TLS pinning.
    trace.stage = "handshake";
    match runtime.connect_with_socket(data, source).await {
        Ok(socket) => {
            trace.stage = "admit";
            Ok(Some(socket))
        }
        Err(_) => {
            eprintln!("CL_MESH_1:handshake_failed");
            Ok(None)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proto::common::NatType;
    #[test]
    fn udp_exits_match_only_observed_public_ipv4_in_stun_preference_order() {
        let samples: Vec<SocketAddr> = [
            "12.0.1.2:31000",
            "10.0.1.1:3456",
            "127.0.0.1:3478",
            "[::1]:8000",
            "12.0.1.1:21212",
            "12.0.1.2:31001",
            "100.64.2.3:12345",
        ]
        .iter()
        .map(|s| s.parse().unwrap())
        .collect();
        assert_eq!(
            udp_exits(samples.into_iter()),
            vec![Ipv4Addr::new(12, 0, 1, 2), Ipv4Addr::new(12, 0, 1, 1)]
        );
        assert_eq!(
            udp_exits((1..=16).map(|i| SocketAddr::from(([12, 1, 1, i], 3478)))).len(),
            8
        );
    }
    #[test]
    fn roles_and_bounds() {
        let hard = NatType::Symmetric.into();
        let inc = NatType::SymmetricEasyInc.into();
        assert!(eligible(hard, inc, 2, 1));
        assert!(!eligible(inc, hard, 1, 2));
        assert!(eligible(hard, hard, 1, 2));
        assert!(!eligible(hard, hard, 2, 1));
        assert!(!eligible(hard, NatType::Unknown.into(), 1, 2));
        let sample = |p| SocketAddr::from(([12, 0, 1, 1], p));
        assert_eq!(
            next_mapping(&[sample(4000), sample(4005), sample(4003)]),
            None
        );
        assert_eq!(
            next_mapping(&[sample(4000), sample(4005), sample(4001)]),
            None
        );
        assert_eq!(
            next_mapping(&[sample(4000), sample(4002)]),
            Some(sample(4004))
        );
        for (x, y) in [(1100, 1100), (65534, 65535), (1025, 1024), (5000, 4900)] {
            assert_eq!(next_mapping(&[sample(x), sample(y)]), None);
        }
        for address in [
            "127.0.0.1",
            "10.0.0.1",
            "192.168.1.1",
            "100.64.0.1",
            "224.0.0.2",
            "169.254.169.254",
        ] {
            assert!(!public(address.parse().unwrap()));
        }
    }
    #[test]
    fn alternate_requires_real_miss_and_unambiguous_direction() {
        let sample = |p| SocketAddr::from(([12, 0, 1, 1], p));
        for (ports, expected) in [
            ([4000, 4001, 4003], Some(4004)),
            ([4000, 3998, 3997], Some(3996)),
            ([4000, 4002, 4004], None),
            ([4000, 4002, 4001], None),
            ([4000, 4000, 4001], None),
            ([4000, 4002, 4010], None),
            ([1027, 1026, 1024], None),
            ([65532, 65533, 65535], None),
        ] {
            assert_eq!(
                interleaved_mapping(&ports.map(sample)),
                expected.map(sample)
            );
        }
        assert_eq!(
            interleaved_mapping(&[
                sample(4000),
                SocketAddr::from(([12, 0, 1, 2], 4001)),
                sample(4003)
            ]),
            None
        );
        let mut trace = Round::outbound(1);
        trace.stage = "no_reply";
        assert!(!trace.try_alternate_next());
        trace.tx = 2;
        assert!(trace.try_alternate_next());
        trace.stage = "wrong_source";
        assert!(!trace.try_alternate_next());
    }
    #[test]
    fn stable_step_uses_only_consistent_stun_observations() {
        let sample = |p| SocketAddr::from(([12, 0, 1, 1], p));
        let samples = [sample(4012), sample(4008), sample(4008), sample(4004)];
        for (port, expected) in [
            (4016, Some(4)),
            (4000, Some(-4)),
            (4013, None),
            (4008, None),
        ] {
            assert_eq!(
                observed_step(samples.into_iter(), Some(sample(port))),
                expected
            );
        }
        assert_eq!(
            observed_step(
                samples.into_iter(),
                Some(SocketAddr::from(([12, 0, 1, 2], 4016)))
            ),
            None
        );
        assert_eq!(
            observed_step([sample(4000)].into_iter(), Some(sample(4004))),
            None
        );
    }
    #[test]
    fn scheduler_requires_known_workspace_peer_and_no_direct_connection() {
        use super::super::{UdpPunchCandidate, collect_udp_punch_tasks};
        use crate::config::P2pPolicyFlags;
        let make = |direct, allowed| UdpPunchCandidate {
            peer_id: 2,
            udp_nat_type: NatType::SymmetricEasyInc,
            feature_flag: Some(Default::default()),
            has_direct_connection: direct,
            has_recent_traffic: true,
            preview: allowed,
        };
        let policy = P2pPolicyFlags {
            disable_sym_hole_punching: true,
            ..Default::default()
        };
        let tasks = collect_udp_punch_tasks(
            1,
            NatType::Symmetric.into(),
            policy,
            [make(false, true), make(true, true), make(false, false)],
            |_| false,
        );
        assert_eq!(tasks.len(), 1);
        assert!(tasks[0].preview);
    }
    #[test]
    fn process_wide_cooldown() {
        let now = Instant::now();
        let mut b = Budget::default();
        for i in 0..=120 {
            assert_eq!(
                b.admit(now + Duration::from_secs(i)).is_zero(),
                matches!(i, 0 | 30 | 60 | 120)
            );
        }
    }
}

#[cfg(test)]
#[path = "preview_wire.rs"]
mod wire;
