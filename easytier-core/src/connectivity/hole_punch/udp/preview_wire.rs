// In-memory only. These IPv4 values are labels in a map. Neither the STUN
// observations, RPC transport nor the session layer uses an OS socket.
use super::super::{
    rpc::{PeerRpcUdpHolePunchSignaling, UdpHolePunchRpcEndpoint},
    *,
};
use super::attempt;
use crate::{
    config::PeerId,
    connectivity::{stun::StunInfoProvider, transport::ConnectedUdpSession},
    packet::{HOLE_PUNCH_PACKET_BODY_LEN, PacketType, ZCPacket, hole_punch_packet_tid},
    peers::peer_rpc::{PeerRpcManager, PeerRpcManagerTransport},
    proto::{
        common::{NatType, StunInfo},
        peer_rpc::{
            DirectConnectorRpc, DirectConnectorRpcClientFactory, DirectConnectorRpcServer,
            GetIpListRequest, GetIpListResponse, RoutePeerInfo, SendUdpHolePunchPacketRequest,
            UdpHolePunchRpc, UdpHolePunchRpcClientFactory, UdpHolePunchRpcServer,
        },
        rpc_types::controller::BaseController,
    },
    socket::{
        ListenerConnectionCounter,
        udp::{UdpBindOptions, UdpSessionLayer, UdpSessionSocket, VirtualUdpSocket},
    },
};
use async_trait::async_trait;
use std::{
    collections::HashMap,
    io,
    net::{Ipv4Addr, SocketAddr},
    sync::{Arc, Mutex},
    time::Duration,
};
use tokio::{
    sync::{Mutex as AsyncMutex, mpsc},
    time::timeout,
};

const A: Ipv4Addr = Ipv4Addr::new(12, 0, 0, 1);
const B: Ipv4Addr = Ipv4Addr::new(12, 0, 1, 1);
const SECOND_EXIT: Ipv4Addr = Ipv4Addr::new(12, 0, 1, 2);
const LISTENER: u16 = 9000;
const CLIENT: u16 = 20000;
const BASE: u16 = 41000;
const NETWORK: &str = "chatlink-0123456789abcdef0123456789abcdef";
fn observer() -> SocketAddr {
    ([192, 0, 2, 1], 3478).into()
}
type Datagram = (Vec<u8>, SocketAddr);
type Link = Arc<Mutex<Wire>>;

#[derive(Default, Clone, Copy, PartialEq, Eq)]
enum Mapping {
    #[default]
    Preserved,
    Shifted,
    Irregular,
    Remapped,
    Interleaved,
}

// Each listener has an independent STUN mapping. A new destination can
// either retain that mapping or receive a different one. No handshake
// result or selected candidate is passed to the simulated NAT.
#[derive(Default, Clone, Copy, PartialEq, Eq)]
enum ListenerPool {
    #[default]
    Easy,
    Irregular,
    Full,
    Sequential,
    SplitExit,
    BothKnown,
    OnlyFirstKnown,
    MultipleExits,
    NearbyExits,
    UnconfirmedExit,
    PortRestricted,
}

impl ListenerPool {
    fn nat(self) -> NatType {
        if self == Self::Easy {
            NatType::SymmetricEasyInc
        } else if self == Self::PortRestricted {
            NatType::PortRestricted
        } else {
            NatType::Symmetric
        }
    }

    fn port(self, index: usize) -> u16 {
        match self {
            Self::Easy | Self::PortRestricted => BASE,
            Self::Irregular
            | Self::Full
            | Self::SplitExit
            | Self::BothKnown
            | Self::OnlyFirstKnown
            | Self::MultipleExits
            | Self::UnconfirmedExit => [41715, 28332, 52212, 30161][index],
            Self::Sequential | Self::NearbyExits => BASE + 3 * index as u16,
        }
    }
}

#[derive(Default)]
struct Wire {
    mapping: Mapping,
    pool: ListenerPool,
    listeners: usize,
    step: u16,
    drop_first_pair: bool,
    dropped: [usize; 2],
    handshake: [usize; 2],
    received: [usize; 2],
    transaction: Option<u32>,
    targets: [Option<SocketAddr>; 2],
    sockets: HashMap<u16, mpsc::UnboundedSender<Datagram>>,
    routes: HashMap<(u16, SocketAddr), SocketAddr>,
    reverse: HashMap<(SocketAddr, SocketAddr), u16>,
    probes: usize,
    sent: [usize; 2],
    delivered: usize,
}

impl Wire {
    fn map(&mut self, local: u16, dest: SocketAddr) -> SocketAddr {
        if let Some(mapped) = self.routes.get(&(local, dest)) {
            return *mapped;
        }
        // Both sides enforce address- and port-dependent filtering.
        let count = self
            .routes
            .keys()
            .filter(|(port, _)| *port == local)
            .count() as u16;
        let mapped = if local < CLIENT {
            let observed = self.pool.port(usize::from(local - LISTENER));
            let exit = if matches!(
                self.pool,
                ListenerPool::SplitExit | ListenerPool::BothKnown | ListenerPool::OnlyFirstKnown
            ) && local == LISTENER
            {
                SECOND_EXIT
            } else {
                B
            };
            SocketAddr::from((exit, observed + count * self.step))
        } else if self.mapping == Mapping::Interleaved {
            // Allocations from the same pool with one intervening allocation
            // by another user. A second destination never uses the STUN port.
            let port = [31500, 31501, 31503, 31504][usize::from(local - CLIENT)];
            SocketAddr::from((A, port + count))
        } else if matches!(self.mapping, Mapping::Irregular | Mapping::Remapped) {
            // Unrelated STUN ports across sockets. The last observation may
            // or may not be valid on the path to B.
            let port = [31602, 49300, 25071][usize::from(local - CLIENT)];
            let delta = if self.mapping == Mapping::Remapped {
                count * 71
            } else {
                0
            };
            SocketAddr::from((A, port + delta))
        } else {
            SocketAddr::from((
                A,
                if count == 0 {
                    if self.mapping == Mapping::Shifted {
                        local + 901
                    } else {
                        local
                    }
                } else {
                    50000 + self.routes.len() as u16
                },
            ))
        };
        self.routes.insert((local, dest), mapped);
        self.reverse.insert((mapped, dest), local);
        mapped
    }

    fn send(&mut self, local: u16, data: &[u8], dest: SocketAddr) {
        let listener = local < CLIENT;
        let side = usize::from(listener);
        assert_eq!(dest.ip(), if listener { A } else { B });
        self.sent[side] += 1;
        assert!(
            self.sent.iter().sum::<usize>() <= 64,
            "unexpected probe burst"
        );
        let src = self.map(local, dest);
        let tid = hole_punch_packet_tid(data, HOLE_PUNCH_PACKET_BODY_LEN);
        if let Some(tid) = tid {
            assert_eq!(
                *self.transaction.get_or_insert(tid),
                tid,
                "transaction changed"
            );
            self.handshake[side] += 1;
            assert!(self.handshake[side] <= 2, "handshake packet budget");
            assert_eq!(
                *self.targets[side].get_or_insert(dest),
                dest,
                "target changed"
            );
            // Transit loss after NAT mapping. Both first packets disappear.
            if self.drop_first_pair && self.handshake[side] == 1 {
                self.dropped[side] += 1;
                return;
            }
        }
        // Without the exact reverse mapping, the packet is dropped.
        if let Some(receiver) = self.reverse.get(&(dest, src)) {
            if self.sockets[receiver].send((data.to_vec(), src)).is_ok() {
                self.delivered += 1;
                if tid.is_some() {
                    self.received[1 - side] += 1;
                }
            }
        }
    }
}

struct Socket {
    wire: Link,
    local: u16,
    incoming: AsyncMutex<mpsc::UnboundedReceiver<Datagram>>,
}

impl Socket {
    fn new(wire: &Link, listener: bool) -> Arc<Self> {
        let (tx, rx) = mpsc::unbounded_channel();
        let mut state = wire.lock().unwrap();
        let local = if listener {
            let port = LISTENER + state.listeners as u16;
            state.listeners += 1;
            port
        } else {
            CLIENT + (state.sockets.len() - state.listeners) as u16
        };
        assert!(state.sockets.insert(local, tx).is_none());
        Arc::new(Self {
            wire: wire.clone(),
            local,
            incoming: AsyncMutex::new(rx),
        })
    }
}

#[async_trait]
impl VirtualUdpSocket for Socket {
    fn local_addr(&self) -> io::Result<SocketAddr> {
        Ok((
            [10, 0, 0, if self.local < CLIENT { 2 } else { 1 }],
            self.local,
        )
            .into())
    }
    async fn send_to(&self, data: &[u8], dest: SocketAddr) -> io::Result<usize> {
        self.wire.lock().unwrap().send(self.local, data, dest);
        Ok(data.len())
    }
    async fn recv_from(&self, buf: &mut [u8]) -> io::Result<(usize, SocketAddr)> {
        let (data, src) = self
            .incoming
            .lock()
            .await
            .recv()
            .await
            .ok_or(io::ErrorKind::UnexpectedEof)?;
        let n = data.len().min(buf.len());
        buf[..n].copy_from_slice(&data[..n]);
        Ok((n, src))
    }
}

struct Harness(Link);
struct Accept(Arc<UdpSessionLayer<Socket>>);
#[derive(Debug)]
struct Counter;
impl ListenerConnectionCounter for Counter {
    fn get(&self) -> Option<u32> {
        Some(0)
    }
}
#[async_trait]
impl UdpPunchAcceptor for Accept {
    async fn accept(&mut self) -> anyhow::Result<UdpPunchSocket> {
        let session = self.0.accept().await?;
        let addr = session.peer_addr()?;
        Ok(UdpPunchSocket::new(session, addr, self.0.clone()))
    }
}
#[async_trait]
impl UdpHolePunchRuntime for Harness {
    type Socket = Socket;
    async fn bind_udp(&self, _: UdpBindOptions) -> anyhow::Result<Arc<Socket>> {
        Ok(Socket::new(&self.0, false))
    }
    async fn resolve_udp_public_addr(
        &self,
        s: Arc<Socket>,
    ) -> anyhow::Result<UdpResolvedPublicAddr> {
        let mut state = self.0.lock().unwrap();
        state.probes += 1;
        let mapped_addr = state.map(s.local, observer());
        Ok(UdpResolvedPublicAddr {
            mapped_addr,
            port_mapping_lease: None,
        })
    }
    async fn create_listener(&self, _: bool) -> anyhow::Result<UdpPunchListener<Socket>> {
        let socket = Socket::new(&self.0, true);
        let mapped_addr = self.0.lock().unwrap().map(socket.local, observer());
        let layer = Arc::new(UdpSessionLayer::new(socket.clone()));
        Ok(UdpPunchListener {
            socket,
            mapped_addr,
            hole_punch_observers: layer.hole_punch_observers(),
            conn_counter: Arc::new(Counter),
            acceptor: Box::new(Accept(layer)),
            port_mapping_lease: None,
        })
    }
    async fn create_port_bound_listener(&self, _: u16) -> anyhow::Result<UdpPunchListener<Socket>> {
        unreachable!("no port forwarding")
    }
    async fn connect_with_socket(
        &self,
        s: Arc<Socket>,
        dst: SocketAddr,
    ) -> anyhow::Result<UdpPunchSocket> {
        let layer = Arc::new(UdpSessionLayer::new(s));
        let session = layer.connect(dst).await?;
        Ok(UdpPunchSocket::new(session, dst, layer))
    }
}
#[async_trait]
impl StunInfoProvider for Harness {
    fn get_stun_info(&self) -> StunInfo {
        StunInfo {
            public_ip: vec![B.to_string()],
            udp_nat_type: self.0.lock().unwrap().pool.nat() as i32,
            ..Default::default()
        }
    }
    async fn get_udp_port_mapping(&self, port: u16) -> anyhow::Result<SocketAddr> {
        let mut state = self.0.lock().unwrap();
        anyhow::ensure!(state.sockets.contains_key(&port), "unbound port");
        Ok(state.map(port, observer()))
    }
    async fn get_tcp_port_mapping(&self, _: u16) -> anyhow::Result<SocketAddr> {
        unreachable!()
    }
    fn update_stun_info(&self) {}
}
struct Accepted(mpsc::UnboundedSender<ConnectedUdpSession>);
#[async_trait]
impl UdpHolePunchTransportSink for Accepted {
    async fn add_client_transport(
        &self,
        _: ConnectedUdpSession,
        _: url::Url,
    ) -> anyhow::Result<()> {
        unreachable!()
    }
    async fn add_server_transport(
        &self,
        session: ConnectedUdpSession,
        _: url::Url,
    ) -> anyhow::Result<()> {
        self.0
            .send(session)
            .map_err(|_| anyhow::anyhow!("test receiver stopped"))
    }
}

// Only the channel is simulated. The RPC codec, service and listener on B
// are the same as an unmodified peer. No application bytes use this channel.
struct Pipe {
    id: PeerId,
    tx: mpsc::UnboundedSender<ZCPacket>,
    rx: AsyncMutex<mpsc::UnboundedReceiver<ZCPacket>>,
}
#[async_trait]
impl PeerRpcManagerTransport for Pipe {
    fn my_peer_id(&self) -> PeerId {
        self.id
    }
    async fn send(&self, packet: ZCPacket, dst: PeerId) -> anyhow::Result<()> {
        assert_eq!(dst, 3 - self.id);
        let kind = if self.id == 1 {
            PacketType::RpcReq
        } else {
            PacketType::RpcResp
        };
        assert_eq!(
            packet.peer_manager_header().unwrap().packet_type,
            kind as u8
        );
        self.tx
            .send(packet)
            .map_err(|_| anyhow::anyhow!("RPC closed"))
    }
    async fn recv(&self) -> anyhow::Result<ZCPacket> {
        self.rx
            .lock()
            .await
            .recv()
            .await
            .ok_or_else(|| anyhow::anyhow!("RPC closed"))
    }
}
struct Source(Arc<PeerRpcManager>);
impl UdpHolePunchRpcSource for Source {
    fn preview_stub(
        &self,
        dst: PeerId,
    ) -> Box<dyn DirectConnectorRpc<Controller = BaseController> + Send + Sync + 'static> {
        assert_eq!((self.local_peer_id(), dst), (1, 2));
        self.0
            .rpc_client()
            .scoped_client::<DirectConnectorRpcClientFactory<BaseController>>(
                1,
                2,
                NETWORK.to_owned(),
            )
    }
    fn local_peer_id(&self) -> PeerId {
        self.0.my_peer_id()
    }
    fn rpc_stub(
        &self,
        dst: PeerId,
    ) -> Box<dyn UdpHolePunchRpc<Controller = BaseController> + Send + Sync + 'static> {
        assert_eq!((self.local_peer_id(), dst), (1, 2));
        self.0
            .rpc_client()
            .scoped_client::<UdpHolePunchRpcClientFactory<BaseController>>(1, 2, NETWORK.to_owned())
    }
}

struct Observed(Option<Ipv4Addr>, bool, i32, ListenerPool);
#[async_trait]
impl DirectConnectorRpc for Observed {
    type Controller = BaseController;
    async fn get_ip_list(
        &self,
        _: BaseController,
        _: GetIpListRequest,
    ) -> crate::proto::rpc_types::error::Result<GetIpListResponse> {
        Ok(GetIpListResponse {
            public_ipv4: if self.1 {
                Some(A.into())
            } else {
                self.0.map(Into::into)
            },
            chatlink_udp_ipv4: if matches!(
                self.3,
                ListenerPool::MultipleExits
                    | ListenerPool::NearbyExits
                    | ListenerPool::UnconfirmedExit
                    | ListenerPool::BothKnown
                    | ListenerPool::OnlyFirstKnown
            ) {
                Some(SECOND_EXIT.into())
            } else {
                self.1.then_some(self.0).flatten().map(Into::into)
            },
            chatlink_udp_exits: match self.3 {
                ListenerPool::MultipleExits
                | ListenerPool::BothKnown
                | ListenerPool::NearbyExits => {
                    vec![SECOND_EXIT.into(), B.into()]
                }
                ListenerPool::UnconfirmedExit | ListenerPool::OnlyFirstKnown => {
                    vec![SECOND_EXIT.into(), A.into()]
                }
                _ => Vec::new(),
            },
            chatlink_udp_step: self.2,
            ..Default::default()
        })
    }
    async fn send_udp_hole_punch_packet(
        &self,
        _: BaseController,
        _: SendUdpHolePunchPacketRequest,
    ) -> crate::proto::rpc_types::error::Result<crate::proto::common::Void> {
        unreachable!()
    }
}

async fn exercise(step: u16, address: Option<Ipv4Addr>, mapping: Mapping) {
    let expected = (address == Some(B) && matches!(step, 1 | 4) && mapping != Mapping::Remapped)
        .then_some(BASE + step);
    exercise_pair(ListenerPool::Easy, step, address, mapping, false, expected).await;
}

async fn exercise_pair(
    pool: ListenerPool,
    step: u16,
    address: Option<Ipv4Addr>,
    mapping: Mapping,
    drop_first_pair: bool,
    expected: Option<u16>,
) {
    exercise_round(
        pool,
        step,
        address,
        mapping,
        drop_first_pair,
        expected,
        false,
    )
    .await;
}

async fn exercise_round(
    pool: ListenerPool,
    step: u16,
    address: Option<Ipv4Addr>,
    mapping: Mapping,
    drop_first_pair: bool,
    expected: Option<u16>,
    alternate: bool,
) -> bool {
    let route: crate::proto::core_peer::peer::Route = RoutePeerInfo {
        peer_id: 2,
        hostname: Some("chatlink-0123456789abcdef".into()),
        udp_nat_type: pool.nat() as i32,
        ..Default::default()
    }
    .into();
    assert!(route.stun_info.as_ref().unwrap().public_ip.is_empty());
    assert!(!super::workspace_peer(&route, NETWORK, false));
    assert!(!super::workspace_peer(&route, "unrelated", true));
    let candidate = UdpPunchCandidate {
        preview: super::workspace_peer(&route, NETWORK, true),
        peer_id: route.peer_id,
        udp_nat_type: route.stun_info.as_ref().unwrap().udp_nat_type(),
        feature_flag: route.feature_flag,
        has_direct_connection: false,
        has_recent_traffic: true,
    };
    let policy = || crate::config::P2pPolicyFlags {
        disable_sym_hole_punching: true,
        ..Default::default()
    };
    if !matches!(pool, ListenerPool::Easy | ListenerPool::PortRestricted) {
        let reverse = UdpPunchCandidate {
            peer_id: 1,
            ..candidate.clone()
        };
        let passive =
            collect_udp_punch_tasks(2, NatType::Symmetric.into(), policy(), [reverse], |_| false);
        assert!(passive.is_empty(), "higher peer ID must wait for RPC");
    }
    let tasks =
        collect_udp_punch_tasks(1, NatType::Symmetric.into(), policy(), [candidate], |_| {
            false
        });
    assert_eq!(tasks.len(), 1);
    assert!(tasks[0].preview);
    let wire = Arc::new(Mutex::new(Wire {
        step,
        mapping,
        pool,
        drop_first_pair,
        ..Default::default()
    }));
    let runtime = Arc::new(Harness(wire.clone()));
    let (tx, mut incoming) = mpsc::unbounded_channel();
    let service = UdpHolePunchRpcEndpoint::new(
        runtime.clone(),
        Arc::new(Accepted(tx)),
        UdpSymPunchLock::default(),
        runtime.clone(),
    );
    let (tx_a, rx_a) = mpsc::unbounded_channel();
    let (tx_b, rx_b) = mpsc::unbounded_channel();
    let left = Arc::new(PeerRpcManager::new(Pipe {
        id: 1,
        tx: tx_b,
        rx: AsyncMutex::new(rx_a),
    }));
    let right = PeerRpcManager::new(Pipe {
        id: 2,
        tx: tx_a,
        rx: AsyncMutex::new(rx_b),
    });
    service.start().await;
    let hint = if pool == ListenerPool::Easy && step == 4 {
        4
    } else {
        0
    };
    let observed = Arc::new(Observed(address, mapping != Mapping::Preserved, hint, pool));
    right.rpc_server().registry().register(
        DirectConnectorRpcServer::new(Arc::downgrade(&observed)),
        NETWORK,
    );
    right.rpc_server().registry().register(
        UdpHolePunchRpcServer::new(Arc::downgrade(&service)),
        NETWORK,
    );
    right.run();
    left.run();
    let signal = Arc::new(PeerRpcUdpHolePunchSignaling::new(Arc::new(Source(
        left.clone(),
    ))));
    if pool == ListenerPool::Full {
        // Fill the running server through its normal RPC. Reuse must be
        // decided by the upstream pool, never by the test's NAT mapping.
        for index in 0..MAX_PUBLIC_UDP_HOLE_PUNCH_LISTENERS {
            let selected = signal
                .select_punch_listener(
                    2,
                    SelectPunchListener {
                        force_new: true,
                        prefer_port_mapping: false,
                        transaction_id: None,
                    },
                )
                .await
                .unwrap();
            assert_eq!(
                selected.listener_mapped_addr,
                SocketAddr::from((B, pool.port(index)))
            );
        }
    }
    let mut trace = super::Round::outbound(tasks[0].dst_peer_id);
    trace.alternate = alternate;
    let result = timeout(
        Duration::from_secs(8),
        attempt(
            runtime,
            signal,
            tasks[0].dst_peer_id,
            tasks[0].dst_nat_type,
            &mut trace,
        ),
    )
    .await
    .expect("bounded attempt")
    .unwrap();
    left.stop().await;
    right.stop().await;
    if address != Some(B) {
        assert_eq!(
            trace.stage,
            if address.is_none() {
                "lookup"
            } else {
                "unverified"
            }
        );
        assert_eq!(trace.tx, 0);
        match pool {
            ListenerPool::OnlyFirstKnown => assert_eq!(trace.pick, "drift"),
            ListenerPool::UnconfirmedExit => assert_eq!(trace.pick, "missing"),
            _ => (),
        }
        assert!(result.is_none());
        service.stop().await;
        let state = wire.lock().unwrap();
        assert_eq!(state.sent, [0, 0]);
        if address.is_none() {
            assert_eq!(state.probes, 0);
        }
        return trace.try_alternate_next();
    }
    if pool == ListenerPool::SplitExit {
        assert_eq!(trace.pick, "split");
    }
    if pool == ListenerPool::BothKnown {
        assert_eq!((trace.remote, trace.pick), (2, "switched"));
    }
    if pool == ListenerPool::MultipleExits {
        assert_eq!((trace.remote, trace.pick), (2, "multi"));
    }
    if pool == ListenerPool::NearbyExits {
        assert_eq!(
            (trace.remote, trace.pick),
            (2, if alternate { "retained" } else { "step" })
        );
    }
    assert_eq!(trace.rx, expected.is_some());
    if expected.is_none() {
        assert_eq!(trace.stage, "no_reply");
    }
    let observed_socket = matches!(mapping, Mapping::Irregular | Mapping::Remapped)
        || mapping == Mapping::Interleaved && !alternate;
    let listener_count = match pool {
        ListenerPool::Easy | ListenerPool::PortRestricted => 1,
        ListenerPool::Full => MAX_PUBLIC_UDP_HOLE_PUNCH_LISTENERS,
        _ => 2,
    };
    if let Some(port) = expected {
        assert_eq!(trace.stage, "admit");
        let (client, _) = result.expect("expected connected session").into_connected();
        let server = timeout(Duration::from_secs(1), incoming.recv())
            .await
            .unwrap()
            .unwrap();
        let local = client.session().local_addr().unwrap().port();
        assert_eq!(
            client.session().peer_addr().unwrap(),
            SocketAddr::from((B, port))
        );
        assert_eq!(
            server.session().local_addr().unwrap().port(),
            LISTENER + (listener_count - 1) as u16,
            "data must use the selected listener"
        );
        assert_eq!(
            server.session().peer_addr().unwrap(),
            SocketAddr::from((
                A,
                match mapping {
                    Mapping::Shifted => local + 901,
                    Mapping::Irregular => 25071,
                    Mapping::Interleaved => 31504,
                    _ => local,
                }
            ))
        );
        assert!(
            observed_socket
                == wire
                    .lock()
                    .unwrap()
                    .routes
                    .contains_key(&(local, observer()))
        );
        // RPC is stopped before the first byte of application data.
        for (from, to, data) in [
            (&client, &server, b"request"),
            (&server, &client, b"replied"),
        ] {
            let mut buffer = [0; 64];
            from.session().send(data).await.unwrap();
            let n = timeout(Duration::from_secs(1), to.session().recv(&mut buffer))
                .await
                .unwrap()
                .unwrap();
            assert_eq!(&buffer[..n], data);
        }
        // The fixture accepts the session only after both payloads arrived.
        trace.stage = "linked";
    } else {
        assert!(
            result.is_none(),
            "wrong prediction must not report a direct route"
        );
        assert!(incoming.try_recv().is_err());
    }
    service.stop().await;
    let state = wire.lock().unwrap();
    assert_eq!(usize::from(trace.tx), state.handshake[0]);
    assert_eq!(state.probes, 3);
    assert_eq!(state.listeners, listener_count);
    assert_eq!(
        state.sockets.len(),
        listener_count + if observed_socket { 3 } else { 4 },
        "three controls and at most one fresh client socket"
    );
    if drop_first_pair {
        assert_eq!(state.dropped, [1, 1]);
        assert_eq!(state.handshake, [2, 2]);
        assert_eq!(
            state.received,
            [1, 1],
            "both retries must reach live sockets"
        );
    }
    if let Some(port) = expected {
        assert_eq!(state.targets[0], Some(SocketAddr::from((B, port))));
        if !drop_first_pair {
            assert_eq!(state.handshake[0], 1, "no retry after an immediate reply");
        }
    } else {
        assert_eq!(state.delivered, 0);
        assert_eq!(
            state.sent,
            [2, 2],
            "unmatched attempt must keep its fixed message budget"
        );
    }
    trace.try_alternate_next()
}

#[tokio::test]
async fn restricted_wifi_retries_with_interleaved_host_egress() {
    let run = |alternate, expected| {
        exercise_round(
            ListenerPool::PortRestricted,
            0,
            Some(B),
            Mapping::Interleaved,
            false,
            expected,
            alternate,
        )
    };
    let retry = run(false, None).await;
    assert!(retry);
    assert!(!run(retry, Some(BASE)).await);
}

#[tokio::test]
async fn multiple_exits_do_not_force_the_same_wrong_step_every_round() {
    let run = |alternate, expected| {
        exercise_round(
            ListenerPool::NearbyExits,
            0,
            Some(B),
            Mapping::Irregular,
            false,
            expected,
            alternate,
        )
    };
    let retry = run(false, None).await;
    assert!(retry);
    assert!(!run(retry, Some(BASE + 3)).await);
}

#[tokio::test]
async fn two_failed_rounds_cannot_expand_the_retry_budget() {
    let run = |alternate| {
        exercise_round(
            ListenerPool::PortRestricted,
            0,
            Some(B),
            Mapping::Remapped,
            false,
            None,
            alternate,
        )
    };
    let retry = run(false).await;
    assert!(retry);
    assert!(!run(retry).await);
}

#[tokio::test]
async fn preview_first_mapping_roundtrip() {
    exercise(1, Some(B), Mapping::Preserved).await;
}

#[tokio::test]
async fn preview_unmatched_mapping_stays_bounded() {
    exercise(1000, Some(B), Mapping::Preserved).await;
}

#[tokio::test]
async fn peer_observation_must_be_available_and_match() {
    exercise(1, None, Mapping::Preserved).await;
    exercise(1, Some(A), Mapping::Preserved).await;
}

#[tokio::test]
async fn mobile_same_socket_and_separate_udp_egress() {
    exercise(1, Some(B), Mapping::Irregular).await;
    exercise(4, Some(B), Mapping::Irregular).await;
}

#[tokio::test]
async fn mobile_remapped_socket_stays_bounded() {
    exercise(1, Some(B), Mapping::Remapped).await;
}

#[tokio::test]
async fn stable_offset_uses_fresh_socket() {
    exercise(1, Some(B), Mapping::Shifted).await;
}

#[tokio::test]
async fn symmetric_pair_reuses_observed_sockets() {
    exercise_pair(
        ListenerPool::Irregular,
        0,
        Some(B),
        Mapping::Irregular,
        false,
        Some(28332),
    )
    .await;
}

#[tokio::test]
async fn symmetric_pair_uses_live_listener_when_pool_is_full() {
    exercise_pair(
        ListenerPool::Full,
        0,
        Some(B),
        Mapping::Irregular,
        false,
        Some(30161),
    )
    .await;
}

#[tokio::test]
async fn symmetric_pair_remapped_listener_cannot_claim_direct() {
    exercise_pair(
        ListenerPool::Irregular,
        71,
        Some(B),
        Mapping::Irregular,
        false,
        None,
    )
    .await;
}

#[tokio::test]
async fn port_restricted_peer_accepts_the_selected_host_path() {
    exercise_pair(
        ListenerPool::PortRestricted,
        0,
        Some(B),
        Mapping::Preserved,
        false,
        Some(BASE),
    )
    .await;
}

#[tokio::test]
async fn port_restricted_peer_does_not_mask_a_remapped_client() {
    exercise_pair(
        ListenerPool::PortRestricted,
        0,
        Some(B),
        Mapping::Remapped,
        false,
        None,
    )
    .await;
}

#[tokio::test]
async fn verified_second_udp_egress_works_even_when_legacy_address_is_wrong() {
    exercise_pair(
        ListenerPool::MultipleExits,
        0,
        Some(B),
        Mapping::Irregular,
        false,
        Some(28332),
    )
    .await;
}

#[tokio::test]
async fn switching_between_two_known_exits_never_extrapolates_a_stride() {
    exercise_pair(
        ListenerPool::BothKnown,
        0,
        Some(B),
        Mapping::Irregular,
        false,
        Some(28332),
    )
    .await;
}

#[tokio::test]
async fn only_first_exit_known_cannot_authorize_the_current_listener() {
    exercise_pair(
        ListenerPool::OnlyFirstKnown,
        0,
        Some(SECOND_EXIT),
        Mapping::Irregular,
        false,
        None,
    )
    .await;
}

#[tokio::test]
async fn unconfirmed_udp_egress_cannot_be_contacted() {
    exercise_pair(
        ListenerPool::UnconfirmedExit,
        0,
        Some(SECOND_EXIT),
        Mapping::Irregular,
        false,
        None,
    )
    .await;
}

#[tokio::test]
async fn symmetric_different_first_exit_must_not_invalidate_verified_listener() {
    // The first listener uses a different egress. The selected listener
    // matches the independent peer observation and can exchange datagrams.
    exercise_pair(
        ListenerPool::SplitExit,
        0,
        Some(B),
        Mapping::Irregular,
        false,
        Some(28332),
    )
    .await;
}

#[tokio::test]
async fn symmetric_pair_retries_same_target_after_bidirectional_loss() {
    exercise_pair(
        ListenerPool::Irregular,
        0,
        Some(B),
        Mapping::Irregular,
        true,
        Some(28332),
    )
    .await;
}

#[tokio::test]
async fn symmetric_pair_preserves_consistent_step() {
    exercise_pair(
        ListenerPool::Sequential,
        3,
        Some(B),
        Mapping::Irregular,
        false,
        Some(BASE + 6),
    )
    .await;
}
