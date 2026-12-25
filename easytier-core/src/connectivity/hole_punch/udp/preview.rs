//! Low-volume fallback for a symmetric client and a cone peer. The
//! rendezvous and listener both use stock EasyTier RPCs.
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

// Keep the client ABI marker in release binaries, including stripped builds.
const CLIENT_VERSION: &str = "CHATLINK_CONE_V1";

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
    *ENABLED.get_or_init(|| {
        std::hint::black_box(CLIENT_VERSION);
        std::env::var("CHATLINK_MESH_PREVIEW").as_deref() == Ok("1")
    })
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
    me != peer && local.is_sym() && remote.is_cone()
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
    let mut sent = false;
    for _ in 0..2 {
        let destination = observed().unwrap_or(request.dest_addr);
        sent |= socket.send_to(&packet, destination).await.is_ok();
        sleep(Duration::from_millis(REPLY_INTERVAL_MS.into())).await;
    }
    anyhow::ensure!(sent, "cone response unavailable");
    Ok(())
}

// Only predict a single local mapping if all three new sockets used the
// same egress and showed the same small nonzero step.
fn next_mapping(samples: &[SocketAddr]) -> Option<SocketAddr> {
    let &[a, b, c] = samples else { return None };
    if !samples.iter().all(|s| valid(*s) && s.ip() == c.ip()) {
        return None;
    }
    let step = i32::from(b.port()) - i32::from(a.port());
    if !(1..=16).contains(&step.abs()) || i32::from(c.port()) - i32::from(b.port()) != step {
        return None;
    }
    let port = u16::try_from(i32::from(c.port()) + step).ok()?;
    (port >= 1024).then(|| SocketAddr::new(c.ip(), port))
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
    retry: &mut bool,
) -> anyhow::Result<Option<UdpPunchSocket>> {
    // An alternative is only allowed on the next scheduled attempt after
    // an unanswered exchange. Cancellation and invalid data reset it.
    let alternate = std::mem::take(retry);
    let Some(expected) = signaling
        .preview_address(peer)
        .await
        .filter(|ips| !ips.is_empty() && ips.len() <= 8 && ips.iter().copied().all(public))
    else {
        return Ok(None);
    };
    // A cone peer has one stable listener. Prepare it first, so routing
    // and RPC delays cannot age the local observations.
    let tid = rand::random::<u32>();
    let response = signaling
        .select_punch_listener(
            peer,
            SelectPunchListener {
                force_new: false,
                prefer_port_mapping: false,
                transaction_id: Some(tid),
            },
        )
        .await?;
    let endpoint = response.listener_mapped_addr;
    let IpAddr::V4(ip) = endpoint.ip() else {
        return Ok(None);
    };
    if response.transaction_id != Some(tid) || !valid(endpoint) || !expected.contains(&ip) {
        return Ok(None);
    }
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
        controls.push((socket, resolved));
    }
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
            (socket, SocketAddr::new(samples[0].ip(), port as u16))
        } else {
            (controls[2].0.clone(), samples[2])
        }
    } else if let Some(addr) = next_mapping(&samples) {
        (bind(runtime.as_ref()).await?, addr)
    } else if alternate && let Some(addr) = interleaved_mapping(&samples) {
        (bind(runtime.as_ref()).await?, addr)
    } else {
        (controls[2].0.clone(), samples[2])
    };
    anyhow::ensure!(valid(local), "unusable mapping");
    let destination = endpoint;
    let packet = new_hole_punch_packet(tid, HOLE_PUNCH_PACKET_BODY_LEN).into_bytes();
    data.send_to(&packet, destination).await?;
    let mut sent_twice = false;
    let mut wrong_source = false;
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
        loop {
            let (n, source) = tokio::select! {
                biased;
                received = data.recv_from(&mut buf) => received?,
                _ = &mut retry, if !sent_twice => {
                    data.send_to(&packet,destination).await?;
                    sent_twice = true;
                    continue;
                }
            };
            if hole_punch_packet_tid(&buf[..n], HOLE_PUNCH_PACKET_BODY_LEN) == Some(tid) {
                if valid(source) && source.ip() == endpoint.ip() {
                    return Ok::<SocketAddr, std::io::Error>(source);
                }
                wrong_source = true;
            }
        }
    };
    let (ok, answer) = tokio::join!(signal, timeout(Duration::from_millis(1900), receive));
    let Ok(source) = answer else {
        ok?;
        *retry = !alternate && sent_twice && !wrong_source;
        return Ok(None);
    };
    let source = source?;
    ok?;
    // A matching transaction must still pass EasyTier's transport handshake.
    Ok(Some(runtime.connect_with_socket(data, source).await?))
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
        let cone = NatType::PortRestricted.into();
        assert!(eligible(hard, cone, 2, 1));
        assert!(eligible(inc, cone, 2, 1));
        assert!(!eligible(cone, hard, 1, 2));
        assert!(!eligible(cone, cone, 2, 1));
        assert!(!eligible(hard, cone, 1, 1));
        for a in [hard, inc, NatType::SymmetricEasyDec.into()] {
            for b in [hard, inc, NatType::SymmetricEasyDec.into()] {
                assert!(!eligible(a, b, 1, 2));
                assert!(!eligible(a, b, 2, 1));
            }
        }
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
            next_mapping(&[sample(4000), sample(4002), sample(4004)]),
            Some(sample(4006))
        );
        assert_eq!(
            next_mapping(&[sample(4006), sample(4003), sample(4000)]),
            Some(sample(3997))
        );
        for ports in [
            [1100, 1100, 1100],
            [65533, 65534, 65535],
            [1026, 1025, 1024],
            [5000, 4900, 4800],
        ] {
            assert_eq!(next_mapping(&ports.map(sample)), None);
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
    }
    #[test]
    fn scheduler_requires_known_workspace_peer_and_no_direct_connection() {
        use super::super::{UdpPunchCandidate, collect_udp_punch_tasks};
        use crate::config::P2pPolicyFlags;
        let make = |direct, allowed| UdpPunchCandidate {
            peer_id: 2,
            udp_nat_type: NatType::PortRestricted,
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
        assert_eq!(tasks.len(), 2);
        assert_eq!(tasks.iter().filter(|task| task.preview).count(), 1);
        assert!(tasks.iter().any(|task| !task.preview)); // stock path remains eligible
        for kind in [
            NatType::Symmetric,
            NatType::SymmetricEasyInc,
            NatType::SymmetricEasyDec,
        ] {
            let peer = UdpPunchCandidate {
                udp_nat_type: kind,
                ..make(false, true)
            };
            let tasks =
                collect_udp_punch_tasks(1, NatType::Symmetric.into(), policy, [peer], |_| false);
            assert!(tasks.is_empty());
        }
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
