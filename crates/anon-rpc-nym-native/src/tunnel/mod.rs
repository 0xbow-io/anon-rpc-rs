mod exits;
mod names;
mod socket;
mod streams;

use std::future::poll_fn;
use std::net::{IpAddr, SocketAddr};
use std::pin::Pin;
use std::sync::Arc;
use std::task::{Context, Poll};

use anon_rpc_nym::exit::Addresses;
use anon_rpc_nym::kind::Kind;
use anon_rpc_nym::mix::{Cover, Sends};
use anon_rpc_nym::rng::Drbg;
use anon_rpc_nym::route::Topology;
use anon_rpc_nym::tunnel::{self as core, Event as CoreEvent, Now, Tunnel};
use channel::{mpsc, oneshot};
use poll_loop::{BoxFuture, ByteStream, Net, NetError};
use tcpip::Stack;
use tls_stream::TlsConfig;

use crate::bounds::{
    BOOT_MS_MAX, COMMANDS_PER_PASS_MAX, GATEWAY_PROOF_MS, GATEWAY_PROOF_SENT, MAILBOX_MAX, MTU,
    PACKET_BYTES_MAX, PACKETS_PER_PASS_MAX, PASSES_MAX, PROBE_ACKS, READ_BYTES, STREAMS_MAX,
};
use crate::dial::{Dialing, Door};
use crate::failure::Failure;
use crate::stream::{FromStream, NymStream};
pub(crate) use names::Found;
use names::Probe;

pub(crate) enum Command {
    Connect {
        remote: SocketAddr,
        reply: oneshot::Sender<Result<NymStream, Failure>>,
    },
    Resolve {
        host: String,
        reply: Option<oneshot::Sender<Found>>,
    },
    Topology(Arc<Topology>),
}

pub(crate) enum Status {
    Progress(&'static str),
    Ready,
    Rebooting,
    Busy,
    Idle,
    ExitFailed([u8; 32]),
    Ended(Failure),
}

pub(crate) struct Parts {
    pub(crate) net: Arc<dyn Net>,
    pub(crate) tls: Arc<TlsConfig>,
    pub(crate) topology: Arc<Topology>,
    pub(crate) gateway: [u8; 32],
    pub(crate) aged: bool,
    pub(crate) cover: Cover,
    pub(crate) avoid: Vec<[u8; 32]>,
    pub(crate) probe: String,
    pub(crate) commands: mpsc::Receiver<Command>,
    pub(crate) status: mpsc::Sender<Status>,
    pub(crate) stopped: oneshot::Receiver<()>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Phase {
    Booting { deadline_ms: u64 },
    Ready,
}

pub(crate) struct Actor {
    net: Arc<dyn Net>,
    tls: Arc<TlsConfig>,
    topology: Arc<Topology>,
    gateway: [u8; 32],
    rng: Drbg,
    core: Tunnel,
    commands: mpsc::Receiver<Command>,
    from_streams: mpsc::Receiver<FromStream>,
    to_self: mpsc::Sender<FromStream>,
    status: mpsc::Sender<Status>,
    stopped: oneshot::Receiver<()>,
    dialing: Option<Dialing>,
    door: Option<Door>,
    redials: u32,
    linked: bool,
    linked_ms: Option<u64>,
    acks_at_link: u64,
    socket: Option<Box<dyn ByteStream>>,
    stack: Option<Stack>,
    streams: streams::Streams,
    exits: exits::Exits,
    names: names::Names,
    probe: String,
    busy: bool,
    phase: Phase,
    timer: Option<(u64, BoxFuture<Result<(), NetError>>)>,
    ended: Option<Failure>,
    read_buf: Box<[u8]>,
}

impl Actor {
    pub(crate) fn new(parts: Parts) -> Result<Actor, Failure> {
        let mut seed = [0u8; 32];
        parts.net.fill_entropy(&mut seed).map_err(Failure::Net)?;
        let mut rng = Drbg::new(&seed);
        let (to_self, from_streams) = mpsc::channel(MAILBOX_MAX);
        let config = core::Config {
            topology: Arc::clone(&parts.topology),
            aged: parts.aged,
            gateway: parts.gateway,
            cover: parts.cover,
            seed: rng.array(),
        };
        let started = now(&*parts.net);
        let mut actor = Actor {
            core: Tunnel::new(config, started),
            rng,
            topology: parts.topology,
            gateway: parts.gateway,
            commands: parts.commands,
            from_streams,
            to_self,
            status: parts.status,
            stopped: parts.stopped,
            dialing: None,
            door: None,
            redials: 0,
            linked: false,
            linked_ms: None,
            acks_at_link: 0,
            socket: None,
            stack: None,
            streams: streams::Streams::default(),
            exits: exits::Exits::avoiding(parts.avoid),
            names: names::Names::default(),
            probe: parts.probe,
            busy: false,
            phase: Phase::Booting {
                deadline_ms: parts.net.now_ms().saturating_add(BOOT_MS_MAX),
            },
            timer: None,
            ended: None,
            read_buf: vec![0; READ_BYTES].into_boxed_slice(),
            net: parts.net,
            tls: parts.tls,
        };
        actor.dial();
        Ok(actor)
    }

    pub(crate) async fn run(mut self) {
        let failure = poll_fn(|cx| self.poll_turn(cx)).await;
        let _dit = ecc_field::dit::Guard::set();
        self.streams.end_all(failure.kind());
        self.report(Status::Ended(failure));
        drop(self);
    }

    fn report(&self, status: Status) {
        let _ = self.status.try_send(&mut Some(status));
    }

    fn end(&mut self, failure: Failure) {
        self.ended.get_or_insert(failure);
    }

    fn poll_turn(&mut self, cx: &mut Context<'_>) -> Poll<Failure> {
        let _dit = ecc_field::dit::Guard::set();
        for _ in 0..PASSES_MAX {
            let progressed = self.pass(cx);
            if let Some(failure) = self.ended.take() {
                return Poll::Ready(failure);
            }
            if !progressed {
                return Poll::Pending;
            }
        }
        cx.waker().wake_by_ref();
        Poll::Pending
    }

    fn pass(&mut self, cx: &mut Context<'_>) -> bool {
        let mut progressed = self.poll_commands(cx);
        progressed |= self.poll_dialing(cx);
        progressed |= self.poll_socket_read(cx);
        progressed |= self.take_core_events();
        progressed |= self.poll_streams(cx);
        progressed |= self.poll_names();
        self.report_busy();
        self.move_packets();
        self.core.tick(now(&*self.net));
        progressed |= self.poll_socket_write(cx);
        self.check_boot();
        progressed | self.poll_timer(cx)
    }

    fn poll_commands(&mut self, cx: &mut Context<'_>) -> bool {
        let stopped = Pin::new(&mut self.stopped).poll(cx).is_ready();
        if stopped && !sim_canary!("closed-client-lingers") {
            self.end(Failure::Closed);
            return true;
        }
        let mut progressed = false;
        for _ in 0..COMMANDS_PER_PASS_MAX {
            match self.commands.poll_recv(cx) {
                Poll::Pending => break,
                Poll::Ready(None) => {
                    self.end(Failure::Closed);
                    return true;
                }
                Poll::Ready(Some(Command::Connect { remote, reply })) => {
                    let _ = reply.send(self.open_stream(remote));
                }
                Poll::Ready(Some(Command::Resolve { host, reply })) => {
                    let now_ms = self.net.now_ms();
                    self.names.ask(&host, reply, &mut self.rng, now_ms);
                }
                Poll::Ready(Some(Command::Topology(topology))) => self.set_topology(topology),
            }
            progressed = true;
        }
        progressed
    }

    fn report_busy(&mut self) {
        let busy = self.streams.is_serving() || self.names.is_serving();
        if busy != self.busy {
            self.busy = busy;
            self.report(if busy { Status::Busy } else { Status::Idle });
        }
    }

    fn set_topology(&mut self, topology: Arc<Topology>) {
        if topology.gateway(&self.gateway).is_err() {
            let detail = "the gateway left the active set";
            return self.end(Failure::nym(Kind::GatewayUnavailable, detail));
        }
        self.core.set_topology(Arc::clone(&topology));
        self.topology = topology;
    }

    fn take_core_events(&mut self) -> bool {
        let mut progressed = false;
        for _ in 0..core::EVENTS_MAX {
            let Some(event) = self.core.poll_event() else {
                break;
            };
            progressed = true;
            match event {
                CoreEvent::LinkOpen => {
                    if sim_canary!("redials-forgotten-at-once") {
                        self.redials = 0;
                    }
                    self.acks_at_link = self.acks();
                    self.linked = true;
                    self.linked_ms = Some(self.net.now_ms());
                    self.report(Status::Progress("gateway"));
                    if self.stack.is_none() {
                        self.next_exit();
                    }
                }
                CoreEvent::LinkLost(kind) => self.lost_link(kind),
                CoreEvent::Connected(addresses) => self.exit_opened(addresses),
                CoreEvent::ExitLost(kind) => self.exit_failed(kind),
                CoreEvent::PolicyRefused(remote) => {
                    self.streams.refuse(remote);
                    if self.names.refuse(remote) {
                        self.exit_failed(Kind::ExitRefused);
                    }
                }
            }
        }
        progressed
    }

    fn exit_opened(&mut self, addresses: Addresses) {
        self.report(Status::Progress("exit"));
        let nanos = now(&*self.net).nanos;
        let addresses = tcpip::Addresses {
            ipv4: addresses.v4,
            ipv6: addresses.v6,
            mtu: addresses.mtu.min(MTU),
        };
        let config = tcpip::Config {
            streams_max: STREAMS_MAX,
            keepalive_idle_ms: None,
            ..tcpip::Config::new()
        };
        self.stack = Stack::new(config, addresses, &self.rng.array(), nanos).ok();
        if let Err(kind) = self.open_probe() {
            self.exit_failed(kind);
        }
    }

    fn acks(&self) -> u64 {
        let counters = self.core.counters();
        counters.cover_acks + counters.acks
    }

    fn gateway_loses(&self, now_ms: u64) -> bool {
        let waited_ms = self
            .linked_ms
            .map_or(0, |since| now_ms.saturating_sub(since));
        waited_ms >= GATEWAY_PROOF_MS
            && self.core.counters().cover_sent >= GATEWAY_PROOF_SENT
            && self.acks() < PROBE_ACKS
            && !sim_canary!("lossy-gateway-kept")
    }

    fn check_boot(&mut self) {
        let Phase::Booting { deadline_ms } = self.phase else {
            return;
        };
        let (now_ms, acks) = (self.net.now_ms(), self.core.counters().cover_acks);
        let trip_ms = self.core.round_trip() / NANOS_PER_MS;
        if self.gateway_loses(now_ms) {
            let detail = "the gateway delivers almost nothing";
            return self.end(Failure::nym(Kind::GatewayUnavailable, detail));
        }
        match self.names.poll_probe(now_ms, acks, trip_ms) {
            Probe::Waiting => {}
            Probe::Answered => {
                self.phase = Phase::Ready;
                return self.report(Status::Ready);
            }
            Probe::Failed => self.exit_failed(Kind::ExitUnavailable),
        }
        if deadline_ms <= now_ms {
            let detail = "no exit forwarded a packet before the boot deadline";
            self.end(Failure::nym(Kind::ExitUnavailable, detail));
        }
    }

    fn move_packets(&mut self) {
        let Some(stack) = &mut self.stack else {
            return;
        };
        let now = now(&*self.net);
        // Bound: the table holds at most four finished pings.
        while !sim_canary!("finished-pings-kept") && stack.poll_echo().is_some() {}
        if self.core.take_probe(now) {
            let _ = stack.ping(PINGED, now.nanos);
        }
        let mut packet = [0u8; PACKET_BYTES_MAX];
        for _ in 0..PACKETS_PER_PASS_MAX {
            if !self.core.wants_packet() {
                return;
            }
            let Some(len) = stack.poll_transmit(&mut packet, now.nanos) else {
                return;
            };
            let sent = packet.get(..len).is_some_and(|packet| {
                let sends = if tcpip::is_bare_ack(packet) {
                    Sends::Once
                } else {
                    Sends::Twice
                };
                self.core.send_packet(packet, sends, now)
            });
            if !sent {
                return;
            }
        }
    }

    fn poll_timer(&mut self, cx: &mut Context<'_>) -> bool {
        let stack = self.stack.as_ref().filter(|_| self.core.wants_packet());
        let stack = stack.map_or(u64::MAX, Stack::next_deadline);
        let boot = match self.phase {
            Phase::Booting { deadline_ms } => deadline_ms,
            Phase::Ready => u64::MAX,
        };
        let boot = boot.min(self.names.deadline_ms(self.net.now_ms()));
        let inner = self.core.next_deadline().min(stack);
        let due = boot.min(inner.div_ceil(NANOS_PER_MS));
        if due == u64::MAX {
            self.timer = None;
            return false;
        }
        let timer = match &mut self.timer {
            Some((at, timer)) if *at == due => timer,
            slot => {
                let timer = self.net.sleep_until_ms(due);
                &mut slot.insert((due, timer)).1
            }
        };
        match timer.as_mut().poll(cx) {
            Poll::Pending => false,
            Poll::Ready(fired) => {
                self.timer = None;
                if let Err(error) = fired {
                    self.end(Failure::Net(error));
                }
                true
            }
        }
    }
}

const NANOS_PER_MS: u64 = 1_000_000;
const PINGED: IpAddr = names::RESOLVERS[0];

fn now(net: &dyn Net) -> Now {
    Now {
        nanos: net.now_ms().saturating_mul(NANOS_PER_MS),
        unix_seconds: net.unix_time_s(),
    }
}
