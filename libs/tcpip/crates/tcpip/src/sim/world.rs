use core::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};
use std::format;
use std::string::String;
use std::vec::Vec;

use super::check::{Key, Observer};
use super::path::{Path, Side, Tag};
use super::peer::{
    FLAG_PEER_CLOSES, PEER_FLIGHT_BYTES_MAX, Peer, PeerConfig, Service, content, serve_request,
};
use crate::{
    Accepted, Addresses, Config, EchoOutcome, Refused, Stack, StreamId, StreamState,
    UDP_QUEUE_DATAGRAMS_MAX,
};

pub const WORLD_MS_MAX: u64 = 45 * 60 * 1000;
pub const STEPS_MAX: u64 = 4_000_000;
pub const PLANS_MAX: usize = 4;
pub const NANOS: u64 = 1_000_000;
pub const PORT_SERVE: u16 = 80;
pub const PORT_ECHO: u16 = 7;
pub const PORT_UDP: u16 = 53;
pub const KEEPALIVE_DEAD_MS: u64 = 30_000 + 6 * 10_000 + 10_000;

pub fn mix(mut value: u64) -> u64 {
    value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    value ^ (value >> 31)
}

#[derive(Debug, Clone)]
pub struct Draw {
    state: u64,
}

impl Draw {
    pub fn new(seed: u64) -> Draw {
        Draw {
            state: mix(seed ^ 0x7463_7069_7073_696d),
        }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        mix(self.state)
    }

    pub fn below(&mut self, bound: u64) -> u64 {
        self.next_u64() % bound.max(1)
    }

    pub fn chance(&mut self, per_mille: u64) -> bool {
        self.below(1000) < per_mille
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Fault {
    None,
    Blackout,
    IdleBlackout,
    PeerReset,
    AddressChange,
}

#[derive(Debug, Clone)]
pub struct Plan {
    pub port: u16,
    pub upload: usize,
    pub response: usize,
    pub peer_closes: bool,
    pub start_ms: u64,
    pub slow_reader: bool,
    pub keep_open: bool,
    pub seed: u32,
}

#[derive(Debug, Clone)]
pub struct Scenario {
    pub v6: bool,
    pub mtu: u16,
    pub path_mtu: u16,
    pub rtt_ms: u64,
    pub jitter_ms: u64,
    pub loss_per_mille: u64,
    pub dup_per_mille: u64,
    pub corrupt_per_mille: u64,
    pub fault: Fault,
    pub fault_at_ms: u64,
    pub peer_pause: Option<(u64, u64)>,
    pub drop_window_update: bool,
    pub drop_final_ack: bool,
    pub inject: bool,
    pub isn_near_wrap: bool,
    pub sack: bool,
    pub window_shift: Option<u8>,
    pub peer_window: u32,
    pub tiny_ports: bool,
    pub pings: u64,
    pub datagrams: u64,
    pub udp_lazy: bool,
    pub pace_ms: u64,
    pub plans: Vec<Plan>,
}

impl Scenario {
    pub fn steady(&self) -> bool {
        self.jitter_ms == 0
            && self.dup_per_mille == 0
            && self.path_mtu == self.mtu
            && self.fault == Fault::None
            && !self.inject
    }

    pub fn calm(&self) -> bool {
        self.steady()
            && self.loss_per_mille == 0
            && self.corrupt_per_mille == 0
            && self.peer_pause.is_none()
            && self.plans.iter().all(|plan| !plan.slow_reader)
    }
}

fn draw_plan(draw: &mut Draw, start_ms: u64, large: bool) -> Plan {
    let echo = draw.chance(300);
    let upload = if large {
        8_000 + draw.below(60_000) as usize
    } else {
        draw.below(3_000) as usize
    };
    Plan {
        port: if echo { PORT_ECHO } else { PORT_SERVE },
        upload,
        response: if echo {
            0
        } else {
            draw.below(if large { 200_000 } else { 20_000 }) as usize
        },
        peer_closes: !echo && draw.chance(500),
        start_ms,
        slow_reader: draw.chance(200),
        keep_open: false,
        seed: draw.next_u64() as u32,
    }
}

fn draw_plans(draw: &mut Draw, fault: Fault) -> (Vec<Plan>, bool) {
    let large = draw.chance(600);
    let count = 1 + draw.below(3) as usize;
    let tiny_ports = fault == Fault::None && draw.chance(120);
    let mut plans: Vec<Plan> = (0..count)
        .map(|index| {
            let start = index as u64 * draw.below(4_000);
            draw_plan(draw, start, large)
        })
        .collect();
    if tiny_ports {
        plans = (0..3)
            .map(|index| Plan {
                peer_closes: false,
                port: PORT_SERVE,
                keep_open: false,
                ..draw_plan(draw, index * 20_000, false)
            })
            .collect();
    }
    if (fault == Fault::IdleBlackout || (fault == Fault::None && draw.chance(80)))
        && let Some(plan) = plans.first_mut()
    {
        plan.keep_open = true;
        plan.peer_closes = false;
        plan.port = PORT_SERVE;
    }
    (plans, tiny_ports)
}

fn draw_pause(draw: &mut Draw, quiet: bool, plans: &mut [Plan]) -> Option<(u64, u64)> {
    let peer_pause = (!quiet && draw.chance(150)).then(|| {
        let start = 1_000 + draw.below(10_000);
        (start, start + 5_000 + draw.below(40_000))
    });
    if quiet {
        for plan in plans.iter_mut() {
            plan.slow_reader = false;
        }
    }
    peer_pause
}

fn draw_fault(draw: &mut Draw) -> Fault {
    match draw.below(10) {
        0 => Fault::Blackout,
        1 => Fault::IdleBlackout,
        2 => Fault::PeerReset,
        3 => Fault::AddressChange,
        _ => Fault::None,
    }
}

pub fn scenario(seed: u64) -> Scenario {
    let mut draw = Draw::new(seed);
    let v6 = draw.chance(400);
    let mtu = if draw.chance(500) {
        1280
    } else {
        1280 + draw.below(221) as u16
    };
    let steady = draw.chance(300);
    let rtt_ms = 500 + draw.below(2_500);
    let fault = draw_fault(&mut draw);
    let (plans, tiny_ports) = draw_plans(&mut draw, fault);
    let mut plans = plans;
    let path_mtu = if mtu > 1280 && draw.chance(250) {
        1280 + draw.below(u64::from(mtu - 1280)) as u16
    } else {
        mtu
    };
    let quiet = steady && fault == Fault::None && draw.chance(400);
    let udp_lazy = draw.chance(150);
    let peer_pause = draw_pause(&mut draw, quiet, &mut plans);
    let loss_per_mille = if quiet { 0 } else { draw.below(50) };
    let corrupt_per_mille = if quiet { 0 } else { draw.below(10) };
    let jitter_ms = if steady {
        0
    } else {
        draw.below(rtt_ms / 2 + 1)
    };
    let dup_per_mille = if steady { 0 } else { draw.below(20) };
    Scenario {
        v6,
        mtu,
        path_mtu,
        rtt_ms,
        jitter_ms,
        loss_per_mille,
        dup_per_mille,
        corrupt_per_mille,
        fault,
        fault_at_ms: 2_000 + draw.below(30_000),
        peer_pause,
        drop_window_update: peer_pause.is_some() && draw.chance(700),
        drop_final_ack: draw.chance(300),
        inject: !steady && draw.chance(300),
        isn_near_wrap: draw.chance(250),
        sack: draw.chance(800),
        window_shift: if draw.chance(800) {
            Some(draw.below(8) as u8)
        } else {
            None
        },
        peer_window: if peer_pause.is_some() {
            8 * 1024
        } else {
            64 * 1024
        },
        tiny_ports,
        pings: draw.below(3),
        datagrams: if udp_lazy {
            UDP_QUEUE_DATAGRAMS_MAX as u64 + 4
        } else {
            draw.below(3)
        },
        udp_lazy,
        pace_ms: 1 + draw.below(20),
        plans,
    }
}

#[derive(Debug)]
struct App {
    plan: Plan,
    id: Option<StreamId>,
    key: Option<Key>,
    request: Vec<u8>,
    expected: Vec<u8>,
    sent: usize,
    got: Vec<u8>,
    finished: bool,
    done: Option<StreamState>,
    next_try_ms: u64,
    last_read_ms: u64,
    complete_ms: Option<u64>,
    started_ms: Option<u64>,
}

impl App {
    fn new(plan: Plan) -> App {
        let upload: Vec<u8> = (0..plan.upload)
            .map(|index| content(plan.seed ^ 0x5555, index))
            .collect();
        let (request, expected) = if plan.port == PORT_ECHO {
            (upload.clone(), upload)
        } else {
            let flags = if plan.peer_closes {
                FLAG_PEER_CLOSES
            } else {
                0
            };
            let header = serve_request(plan.response as u32, plan.upload as u32, plan.seed, flags);
            let mut request = header.to_vec();
            request.extend_from_slice(&upload);
            (
                request,
                (0..plan.response)
                    .map(|index| content(plan.seed, index))
                    .collect(),
            )
        };
        App {
            next_try_ms: plan.start_ms,
            plan,
            id: None,
            key: None,
            request,
            expected,
            sent: 0,
            got: Vec::new(),
            finished: false,
            done: None,
            last_read_ms: 0,
            complete_ms: None,
            started_ms: None,
        }
    }

    fn transferred(&self) -> bool {
        self.sent == self.request.len() && self.got.len() == self.expected.len()
    }

    fn wants_finish(&self) -> bool {
        self.plan.port == PORT_ECHO || !(self.plan.peer_closes || self.plan.keep_open)
    }
}

pub struct World {
    pub scenario: Scenario,
    draw: Draw,
    now_ms: u64,
    client: Stack,
    peer: Peer,
    path: Path,
    observer: Observer,
    apps: Vec<App>,
    peer_address: IpAddr,
    client_address: IpAddr,
    router_address: IpAddr,
    udp: Option<crate::UdpId>,
    udp_sent: Vec<Vec<u8>>,
    udp_held: usize,
    udp_refused_full: u64,
    pings_sent: u64,
    genuine_replies: u64,
    reply_outcomes: u64,
    window_drop_pending: bool,
    final_ack_dropped: Vec<Key>,
    idle_blackout_ms: Option<u64>,
    paused: bool,
    trace: bool,
    departures: [u64; 2],
    resets_delivered: Vec<Key>,
    failures: Vec<String>,
}

fn peer_config(scenario: &Scenario) -> PeerConfig {
    PeerConfig {
        ipv4: Ipv4Addr::new(198, 51, 100, 7),
        ipv6: Ipv6Addr::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 7),
        mss: 1460,
        window_bytes: scenario.peer_window,
        window_shift: scenario.window_shift,
        sack: scenario.sack,
        rto_ms: 2 * (scenario.rtt_ms + scenario.jitter_ms) + 1_000,
        flight_bytes: PEER_FLIGHT_BYTES_MAX,
        isn_near_wrap: scenario.isn_near_wrap,
        udp_echo_port: Some(PORT_UDP),
        answers_ping: true,
    }
}

fn addresses(scenario: &Scenario, moved: bool) -> Addresses {
    let last = if moved { 3 } else { 2 };
    Addresses {
        ipv4: Ipv4Addr::new(100, 64, 0, last),
        ipv6: Ipv6Addr::new(0xfd00, 0, 0, 0, 0, 0, 0, u16::from(last)),
        mtu: scenario.mtu,
    }
}

impl World {
    pub fn new(seed: u64) -> Result<World, String> {
        let scenario = scenario(seed);
        let mut draw = Draw::new(seed ^ 0xabcd);
        let mut config = Config::new();
        if scenario.tiny_ports {
            config.port_first = 50_000;
            config.port_count = 2;
        }
        let mut seed_bytes = [0u8; 32];
        for chunk in seed_bytes.chunks_mut(8) {
            chunk.copy_from_slice(&draw.next_u64().to_le_bytes());
        }
        let client = Stack::new(config, addresses(&scenario, false), &seed_bytes, 0)
            .map_err(|error| format!("config: {error:?}"))?;
        let peer_config = peer_config(&scenario);
        let mut peer = Peer::new(peer_config, draw.next_u64());
        peer.listen(PORT_SERVE, Service::Serve);
        peer.listen(PORT_ECHO, Service::Echo);
        let (peer_address, router_address) = if scenario.v6 {
            (
                IpAddr::V6(peer_config.ipv6),
                IpAddr::V6(Ipv6Addr::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 0xfe)),
            )
        } else {
            (
                IpAddr::V4(peer_config.ipv4),
                IpAddr::V4(Ipv4Addr::new(198, 51, 100, 254)),
            )
        };
        let client_addresses = addresses(&scenario, false);
        let client_address = if scenario.v6 {
            IpAddr::V6(client_addresses.ipv6)
        } else {
            IpAddr::V4(client_addresses.ipv4)
        };
        let mut observer = Observer::default();
        if scenario.steady() {
            observer.steady_rtt_ms = Some(scenario.rtt_ms);
        }
        let apps = scenario.plans.iter().cloned().map(App::new).collect();
        Ok(World {
            scenario,
            draw,
            now_ms: 0,
            client,
            peer,
            path: Path::default(),
            observer,
            apps,
            peer_address,
            client_address,
            router_address,
            udp: None,
            udp_sent: Vec::new(),
            udp_held: 0,
            udp_refused_full: 0,
            pings_sent: 0,
            genuine_replies: 0,
            reply_outcomes: 0,
            window_drop_pending: false,
            final_ack_dropped: Vec::new(),
            idle_blackout_ms: None,
            paused: false,
            trace: std::env::var_os("SIM_TRACE").is_some(),
            resets_delivered: Vec::new(),
            departures: [0, 0],
            failures: Vec::new(),
        })
    }

    fn fail(&mut self, failure: String) {
        if self.failures.len() < 8 {
            self.failures.push(failure);
        }
    }

    fn blackout(&self) -> bool {
        match self.scenario.fault {
            Fault::Blackout => self.now_ms >= self.scenario.fault_at_ms,
            Fault::IdleBlackout => self.idle_blackout_ms.is_some_and(|at| self.now_ms >= at),
            _ => false,
        }
    }
}

impl World {
    fn app_step(&mut self, index: usize) {
        let now = self.now_ms;
        let remote = SocketAddr::new(
            self.peer_address,
            self.apps.get(index).map_or(0, |app| app.plan.port),
        );
        let Some(app) = self.apps.get_mut(index) else {
            return;
        };
        if app.done.is_some() {
            return;
        }
        let Some(id) = app.id else {
            if now >= app.next_try_ms {
                match self.client.connect(remote, now * NANOS) {
                    Ok(id) => {
                        app.id = Some(id);
                        app.started_ms = Some(now);
                        app.key = self.client.local_port(id).ok().map(|local_port| Key {
                            local_port,
                            remote_port: remote.port(),
                        });
                    }
                    Err(crate::ConnectError::PortsExhausted) => app.next_try_ms = now + 5_000,
                    Err(error) => self.failures.push(format!("connect failed: {error:?}")),
                }
            }
            return;
        };
        let failure = drive_app(&mut self.client, app, id, now);
        if let Some(failure) = failure {
            self.failures.push(failure);
        }
        if let (Some(_), Some(key)) = (app.done, app.key) {
            self.observer.end_flow(key);
        }
        let drained = app.id.and_then(|id| self.client.send_capacity(id).ok())
            == Some(self.client.config().send_buffer_bytes as usize);
        if index == 0
            && self.scenario.fault == Fault::IdleBlackout
            && app.transferred()
            && drained
            && self.idle_blackout_ms.is_none()
        {
            self.idle_blackout_ms = Some(now + 1_000);
        }
    }
}

fn terminal(state: StreamState) -> bool {
    !matches!(
        state,
        StreamState::Connecting | StreamState::Open | StreamState::PeerClosed
    )
}

fn drive_app(client: &mut Stack, app: &mut App, id: StreamId, now: u64) -> Option<String> {
    let state = client.stream_state(id).ok()?;
    if app.sent < app.request.len() && !terminal(state) {
        let rest = app.request.get(app.sent..).unwrap_or(&[]);
        app.sent += client.send(id, rest).unwrap_or(0);
    }
    if app.sent == app.request.len() && !app.finished && app.wants_finish() && !terminal(state) {
        app.finished = client.finish(id).is_ok();
    }
    let may_read = !app.plan.slow_reader || now >= app.last_read_ms + 500;
    if may_read {
        let data = client.recv(id).unwrap_or(&[]);
        let take = if app.plan.slow_reader {
            data.len().min(1024)
        } else {
            data.len()
        };
        app.got.extend_from_slice(data.get(..take).unwrap_or(&[]));
        if take > 0 {
            app.last_read_ms = now;
            let _ = client.consume(id, take);
        }
    }
    if app.got.len() > app.expected.len()
        || app.expected.get(..app.got.len()) != Some(app.got.as_slice())
    {
        app.done = Some(state);
        return Some(format!(
            "stream to port {} delivered {} bytes that differ from what the peer sent",
            app.plan.port,
            app.got.len()
        ));
    }
    if app.transferred() && app.complete_ms.is_none() {
        app.complete_ms = Some(now);
    }
    let unread = client.recv(id).is_ok_and(|data| !data.is_empty());
    if state == StreamState::PeerClosed
        && app.got.len() == app.expected.len()
        && !app.finished
        && !app.plan.keep_open
    {
        app.finished = client.finish(id).is_ok();
    }
    if app.plan.keep_open
        && app.complete_ms.is_some_and(|at| now >= at + 180_000)
        && !terminal(state)
    {
        app.done = Some(state);
        let _ = client.close(id);
        return None;
    }
    if terminal(state) && !unread {
        app.done = Some(state);
        let _ = client.close(id);
    }
    None
}

impl World {
    fn delay(&mut self) -> u64 {
        let jitter = if self.scenario.jitter_ms == 0 {
            0
        } else {
            self.draw.below(self.scenario.jitter_ms + 1)
        };
        self.scenario.rtt_ms / 2 + jitter
    }

    fn depart(&mut self, to: Side) -> u64 {
        let index = usize::from(to == Side::Peer);
        let Some(last) = self.departures.get_mut(index) else {
            return self.now_ms;
        };
        let at = self.now_ms.max(*last + self.scenario.pace_ms);
        *last = at;
        at
    }

    fn drain_client(&mut self) {
        let mut buffer = std::vec![0u8; usize::from(self.scenario.mtu)];
        let now = self.now_ms;
        // Bound: each pass sends one packet; the stack sends a bounded burst per call.
        for _ in 0..4096 {
            let Some(length) = self.client.poll_transmit(&mut buffer, now * NANOS) else {
                return;
            };
            let packet = buffer.get(..length).unwrap_or(&[]).to_vec();
            self.client_to_path(packet);
        }
        self.fail(String::from("the client sent 4096 packets at one instant"));
    }

    fn client_to_path(&mut self, packet: Vec<u8>) {
        let now = self.now_ms;
        if packet.len() > usize::from(self.scenario.path_mtu) {
            self.observer.on_client_send(&packet, now, true);
            if !self.blackout() {
                let quote = super::inject::too_big(
                    self.router_address,
                    self.client_address,
                    self.scenario.path_mtu,
                    &packet,
                );
                let at = now + self.scenario.rtt_ms / 4;
                if self.draw.chance(300) {
                    let bit = self.draw.next_u64();
                    if let Some(corrupted) = super::inject::corrupt_message(&quote, bit) {
                        self.path.push(at, Side::Client, Tag::Corrupted, corrupted);
                    }
                }
                self.path.push(at, Side::Client, Tag::Genuine, quote);
            }
            return;
        }
        let final_ack = self.scenario.drop_final_ack && self.final_ack(&packet);
        let lost = self.blackout() || final_ack || self.draw.chance(self.scenario.loss_per_mille);
        if self.trace {
            std::eprintln!(
                "{now} client> {} lost={lost}",
                super::inject::describe(&packet)
            );
        }
        self.observer.on_client_send(&packet, now, lost);
        if lost {
            return;
        }
        let departed = self.depart(Side::Peer);
        if self.draw.chance(self.scenario.dup_per_mille) {
            let at = departed + self.delay();
            self.path.push(at, Side::Peer, Tag::Genuine, packet.clone());
        }
        let at = departed + self.delay();
        self.path.push(at, Side::Peer, Tag::Genuine, packet);
    }

    fn final_ack(&mut self, packet: &[u8]) -> bool {
        let Some((key, ack, pure)) = super::inject::tcp_summary(packet) else {
            return false;
        };
        if !pure || self.final_ack_dropped.contains(&key) {
            return false;
        }
        let Some(flow) = self.observer.flows.get(&key) else {
            return false;
        };
        let fin_acked = flow.rcv_nxt() == Some(ack);
        let peer_fin = flow.peer_fin_reached();
        if fin_acked && peer_fin {
            self.final_ack_dropped.push(key);
            return true;
        }
        false
    }

    fn drain_peer(&mut self) {
        let mut buffer = std::vec![0u8; 9000];
        let now = self.now_ms;
        for _ in 0..4096 {
            let Some(length) = self.peer.poll_transmit(&mut buffer, now * NANOS) else {
                return;
            };
            let packet = buffer.get(..length).unwrap_or(&[]).to_vec();
            self.peer_to_path(packet);
        }
        self.fail(String::from(
            "the model peer sent 4096 packets at one instant",
        ));
    }

    fn peer_to_path(&mut self, packet: Vec<u8>) {
        if self.window_drop_pending
            && super::inject::tcp_summary(&packet).is_some_and(|(_, _, pure)| pure)
        {
            self.window_drop_pending = false;
            return;
        }
        if self.trace {
            std::eprintln!("{} peer> {}", self.now_ms, super::inject::describe(&packet));
        }
        if self.blackout() || self.draw.chance(self.scenario.loss_per_mille) {
            return;
        }
        let departed = self.depart(Side::Client);
        if self.draw.chance(self.scenario.dup_per_mille) {
            let at = departed + self.delay();
            self.path
                .push(at, Side::Client, Tag::Genuine, packet.clone());
        }
        let at = departed + self.delay();
        if self.draw.chance(self.scenario.corrupt_per_mille) {
            let bit = self.draw.next_u64();
            if let Some(corrupted) = super::inject::corrupt(&packet, bit) {
                self.path.push(at, Side::Client, Tag::Corrupted, corrupted);
                return;
            }
        }
        self.path.push(at, Side::Client, Tag::Genuine, packet);
    }

    fn deliver(&mut self) {
        // Bound: each pass removes one packet from the bounded path queue.
        while let Some(flight) = self.path.pop_due(self.now_ms) {
            match flight.to {
                Side::Peer => {
                    if self.trace {
                        std::eprintln!(
                            "{} >peer {}",
                            self.now_ms,
                            super::inject::describe(&flight.bytes)
                        );
                    }
                    self.peer.receive(&flight.bytes, self.now_ms * NANOS);
                }
                Side::Client => self.deliver_client(&flight.bytes, flight.tag),
            }
        }
    }

    fn deliver_client(&mut self, bytes: &[u8], tag: Tag) {
        let exact_reset = super::inject::reset_key(bytes)
            .filter(|(key, seq)| {
                self.observer
                    .flows
                    .get(key)
                    .and_then(super::check::Flow::rcv_nxt)
                    == Some(*seq)
            })
            .map(|(key, _)| key);
        if tag == Tag::Injected && exact_reset.is_some() {
            return;
        }
        let dropped = self.client.stats().segments_dropped;
        let result = self.client.receive(bytes, self.now_ms * NANOS);
        let kept = self.client.stats().segments_dropped == dropped;
        self.note_udp(result);
        if self.trace {
            std::eprintln!(
                "{} >client {} {tag:?} {result:?}",
                self.now_ms,
                super::inject::describe(bytes)
            );
            for id in self.apps.iter().filter_map(|app| app.id) {
                std::eprintln!("    {:?}", self.client.sender_summary(id));
            }
        }
        match tag {
            Tag::Corrupted if result.is_ok() => {
                self.fail(format!("a corrupted packet was accepted: {result:?}"));
            }
            Tag::Injected if result.is_ok() => self.fail(format!(
                "an injected packet was accepted: {:02x?}",
                bytes.get(..48)
            )),
            Tag::Genuine => {
                if super::inject::is_echo_reply(bytes) {
                    self.genuine_replies += 1;
                }
                if kept {
                    self.observer.on_peer_delivered(bytes, self.now_ms);
                }
                if let Some(key) = exact_reset
                    && self.now_ms >= self.scenario.fault_at_ms
                    && !self.resets_delivered.contains(&key)
                {
                    self.resets_delivered.push(key);
                }
            }
            _ => {}
        }
    }
}

const UDP_DRAIN_MS: u64 = 12_000;

impl World {
    fn datagram_ms(&self, step: u64) -> u64 {
        if self.scenario.udp_lazy {
            900 + step * 200
        } else {
            900 + step * 3_000
        }
    }

    fn note_udp(&mut self, result: Result<Accepted, Refused>) {
        match result {
            Ok(Accepted::Udp) => {
                self.udp_held += 1;
                if self.udp_held > UDP_QUEUE_DATAGRAMS_MAX {
                    self.fail(format!(
                        "a UDP socket holds {} datagrams, past its bound of {UDP_QUEUE_DATAGRAMS_MAX}",
                        self.udp_held
                    ));
                }
            }
            Err(Refused::QueueFull) => {
                self.udp_refused_full += 1;
                if self.udp_held != UDP_QUEUE_DATAGRAMS_MAX {
                    self.fail(format!(
                        "a datagram was refused as a full queue while {} were held",
                        self.udp_held
                    ));
                }
            }
            _ => {}
        }
    }

    fn scripted(&mut self, previous_ms: u64) {
        let now = self.now_ms;
        let crossed = |at: u64| previous_ms < at && at <= now;
        if crossed(self.scenario.fault_at_ms) {
            match self.scenario.fault {
                Fault::PeerReset => self.peer.reset_all(),
                Fault::AddressChange => {
                    let moved = addresses(&self.scenario, true);
                    let _ = self.client.set_addresses(moved, now * NANOS);
                    let keys: Vec<Key> = self.observer.flows.keys().copied().collect();
                    for key in keys {
                        self.observer.end_flow(key);
                    }
                    self.client_address = if self.scenario.v6 {
                        IpAddr::V6(moved.ipv6)
                    } else {
                        IpAddr::V4(moved.ipv4)
                    };
                    for app in &mut self.apps {
                        if app.id.is_some() && app.done.is_none() {
                            app.plan.keep_open = false;
                        }
                    }
                }
                _ => {}
            }
        }
        if let Some((start, end)) = self.scenario.peer_pause {
            if crossed(start) {
                self.peer.set_reading(false);
                self.paused = true;
            }
            if crossed(end) {
                self.peer.set_reading(true);
                self.paused = false;
                self.window_drop_pending = self.scenario.drop_window_update;
            }
        }
        for step in 0..self.scenario.pings {
            if crossed(1_500 + step * 7_000)
                && self.client.ping(self.peer_address, now * NANOS).is_ok()
            {
                self.pings_sent += 1;
            }
        }
        self.scripted_udp(&crossed);
    }

    fn scripted_udp(&mut self, crossed: &dyn Fn(u64) -> bool) {
        if self.scenario.datagrams == 0 {
            return;
        }
        if crossed(500) {
            self.udp = self.client.udp_bind().ok();
        }
        for step in 0..self.scenario.datagrams {
            if crossed(self.datagram_ms(step))
                && let Some(id) = self.udp
            {
                let payload: Vec<u8> = (0..(40 + step as usize * 30))
                    .map(|index| content(step as u32 ^ 0x77, index))
                    .collect();
                let remote = SocketAddr::new(self.peer_address, PORT_UDP);
                if self.client.udp_send(id, remote, &payload).is_ok() {
                    self.udp_sent.push(payload);
                }
            }
        }
    }

    fn collect(&mut self) {
        // Bound: each pass takes one finished echo, at most `ECHOS_MAX`.
        while let Some((_, outcome)) = self.client.poll_echo() {
            if matches!(outcome, EchoOutcome::Reply { .. }) {
                self.reply_outcomes += 1;
            }
        }
        if self.reply_outcomes > self.genuine_replies {
            self.fail(format!(
                "{} echo replies were reported but only {} genuine ones arrived",
                self.reply_outcomes, self.genuine_replies
            ));
            self.reply_outcomes = self.genuine_replies;
        }
        let Some(id) = self.udp else { return };
        if self.scenario.udp_lazy && self.now_ms < UDP_DRAIN_MS {
            return;
        }
        let mut buffer = [0u8; 2048];
        // Bound: each pass takes one datagram, at most `UDP_QUEUE_DATAGRAMS_MAX`.
        while let Ok(Some((length, from))) = self.client.udp_recv(id, &mut buffer) {
            let got = buffer.get(..length).unwrap_or(&[]);
            self.udp_held = self.udp_held.saturating_sub(1);
            if from.ip() != self.peer_address
                || !self.udp_sent.iter().any(|sent| sent.as_slice() == got)
            {
                self.fail(format!(
                    "a datagram of {length} bytes from {from} matches nothing sent"
                ));
            }
        }
        if self.udp_held != 0 {
            self.fail(format!(
                "the UDP socket gave back {} fewer datagrams than it accepted",
                self.udp_held
            ));
            self.udp_held = 0;
        }
    }

    fn inject(&mut self) {
        if !self.scenario.inject || !self.draw.chance(30) {
            return;
        }
        let targets: Vec<(Key, Seq, Seq)> = self
            .observer
            .flows
            .iter()
            .filter(|(_, flow)| !flow.ended)
            .filter_map(|(key, flow)| Some((*key, flow.rcv_nxt()?, flow.client_snd_max?)))
            .collect();
        if targets.is_empty() {
            return;
        }
        let pick = self.draw.below(targets.len() as u64) as usize;
        let Some(&(key, rcv_nxt, client_snd_max)) = targets.get(pick) else {
            return;
        };
        let target = super::inject::Target {
            peer: self.peer_address,
            client: self.client_address,
            router: self.router_address,
            key,
            rcv_nxt,
            client_snd_max,
        };
        let kind = self.draw.next_u64();
        let random = self.draw.next_u64();
        if let Some(packet) = super::inject::forge(&target, kind, random) {
            let at = self.now_ms + 1 + self.draw.below(200);
            self.path.push(at, Side::Client, Tag::Injected, packet);
        }
    }
}

use crate::seq::Seq;

impl World {
    fn script_times(&self) -> Vec<u64> {
        let mut times = std::vec![self.scenario.fault_at_ms, 500];
        if let Some((start, end)) = self.scenario.peer_pause {
            times.extend([start, end]);
        }
        times.extend((0..self.scenario.pings).map(|step| 1_500 + step * 7_000));
        times.extend((0..self.scenario.datagrams).map(|step| self.datagram_ms(step)));
        if self.scenario.udp_lazy {
            times.push(UDP_DRAIN_MS);
        }
        times
    }

    fn next_wake(&self) -> u64 {
        let now = self.now_ms;
        let mut wake = WORLD_MS_MAX;
        let mut consider = |at: u64| {
            if at > now {
                wake = wake.min(at);
            }
        };
        consider(self.path.next_at().unwrap_or(u64::MAX));
        consider(self.client.next_deadline() / NANOS);
        consider(self.peer.next_deadline() / NANOS);
        for at in self.script_times() {
            consider(at);
        }
        for app in self.apps.iter().filter(|app| app.done.is_none()) {
            consider(app.next_try_ms);
            if app.plan.slow_reader {
                consider(now + 500);
            }
            if let Some(at) = app.complete_ms {
                consider(at + 180_000);
            }
        }
        if let Some(at) = self.idle_blackout_ms {
            consider(at);
        }
        if self.scenario.inject {
            consider(now + 100);
        }
        wake.max(now + 1)
    }

    fn settled(&self, quiet_since: Option<u64>) -> bool {
        let apps_done = self.apps.iter().all(|app| app.done.is_some());
        let peers_done = self
            .peer
            .connections()
            .iter()
            .all(super::peer::PeerConn::closed);
        apps_done && (peers_done || quiet_since.is_some_and(|at| self.now_ms > at + 300_000))
    }

    pub fn run(&mut self) -> Result<u64, String> {
        let mut quiet_since = None;
        let mut steps = 0u64;
        // Bound: `steps` counts up to `STEPS_MAX` and time up to `WORLD_MS_MAX`.
        while self.now_ms < WORLD_MS_MAX && steps < STEPS_MAX {
            steps += 1;
            self.deliver();
            for index in 0..self.apps.len() {
                self.app_step(index);
            }
            self.collect();
            self.inject();
            self.drain_client();
            self.drain_peer();
            self.observer.check(self.now_ms);
            self.check_idle_blackout();
            if !self.failures.is_empty() || !self.observer.failures().is_empty() {
                break;
            }
            if quiet_since.is_none() && self.apps.iter().all(|app| app.done.is_some()) {
                quiet_since = Some(self.now_ms);
            }
            if self.settled(quiet_since) {
                break;
            }
            let mut changed = false;
            // Bound: each pass takes one queued stream, at most `streams_max`.
            while self.client.poll_changed().is_some() {
                changed = true;
            }
            let previous = self.now_ms;
            self.now_ms = if changed {
                self.now_ms + 1
            } else {
                self.next_wake()
            };
            self.scripted(previous);
        }
        self.verdict()
    }

    fn check_idle_blackout(&mut self) {
        let Some(at) = self.idle_blackout_ms else {
            return;
        };
        let live = self.apps.first().is_some_and(|app| app.done.is_none());
        if live && self.now_ms > at + KEEPALIVE_DEAD_MS {
            self.fail(format!(
                "an idle stream on a dead path still stands {} ms after the path died",
                self.now_ms - at
            ));
        }
    }
}

impl World {
    fn verdict(&mut self) -> Result<u64, String> {
        let mut failures: Vec<String> = self.failures.clone();
        failures.extend(self.observer.failures().iter().cloned());
        failures.extend(self.peer.violations().iter().take(4).cloned());
        for app in &self.apps {
            if let Some(failure) = self.judge_app(app) {
                failures.push(failure);
            }
        }
        if self.scenario.calm() {
            let bound = self.observer.peer_data_segments / 3 + 4 * self.apps.len() as u64 + 6;
            if self.observer.pure_acks > bound {
                failures.push(format!(
                    "{} pure ACKs for {} data segments, more than {bound}",
                    self.observer.pure_acks, self.observer.peer_data_segments
                ));
            }
        }
        if failures.is_empty() {
            Ok(self.digest())
        } else {
            Err(format!("{:?}: {}", self.scenario, failures.join("; ")))
        }
    }

    fn judge_app(&self, app: &App) -> Option<String> {
        let port = app.plan.port;
        let Some(state) = app.done else {
            let state = app.id.map(|id| {
                (
                    self.client.stream_state(id),
                    self.client.tcp_state(id),
                    self.client.sender_summary(id),
                )
            });
            return Some(format!(
                "stream to port {port} made no end by {} ms (sent {}/{}, got {}/{}, state {state:?})",
                self.now_ms,
                app.sent,
                app.request.len(),
                app.got.len(),
                app.expected.len()
            ));
        };
        let fault = self.scenario.fault;
        let fault_at = self.scenario.fault_at_ms;
        let live_at_fault = app.started_ms.is_some_and(|at| at <= fault_at);
        match state {
            StreamState::Closed => {
                if !app.transferred() {
                    return Some(format!(
                        "stream to port {port} closed after {}/{} bytes",
                        app.got.len(),
                        app.expected.len()
                    ));
                }
                self.judge_peer_side(app)
            }
            StreamState::Open | StreamState::PeerClosed
                if app.plan.keep_open && app.transferred() =>
            {
                None
            }
            StreamState::TimedOut { .. }
                if matches!(fault, Fault::Blackout | Fault::IdleBlackout) =>
            {
                None
            }
            StreamState::Reset if fault == Fault::PeerReset => None,
            StreamState::Refused if fault == Fault::PeerReset && live_at_fault => None,
            StreamState::TimedOut { .. }
                if fault == Fault::PeerReset
                    && app
                        .key
                        .is_some_and(|key| !self.resets_delivered.contains(&key)) =>
            {
                None
            }
            StreamState::AddressChanged if fault == Fault::AddressChange && live_at_fault => None,
            other => Some(format!(
                "stream to port {port} ended {other:?} under {fault:?} (got {}/{})",
                app.got.len(),
                app.expected.len()
            )),
        }
    }

    fn judge_peer_side(&self, app: &App) -> Option<String> {
        let key = app.key?;
        let conn = self
            .peer
            .connections()
            .iter()
            .rev()
            .filter(|conn| {
                conn.tuple.remote_port == key.local_port && conn.tuple.local_port == key.remote_port
            })
            .find(|conn| conn.received == app.request)
            .or_else(|| {
                self.peer
                    .connections()
                    .iter()
                    .rev()
                    .find(|conn| conn.tuple.remote_port == key.local_port)
            })?;
        if conn.received != app.request {
            return Some(format!(
                "the peer received {} bytes, not the {} sent",
                conn.received.len(),
                app.request.len()
            ));
        }
        let orphaned =
            self.scenario.fault == Fault::AddressChange && conn.tuple.remote != self.client_address;
        if !conn.closed() && !self.blackout() && !orphaned {
            return Some(format!(
                "the peer's side of port {} never closed (fin acked {})",
                key.local_port, conn.fin_acked
            ));
        }
        None
    }

    fn digest(&self) -> u64 {
        let stats = self.client.stats();
        let mut digest = mix(self.now_ms);
        for value in [
            stats.packets_sent,
            stats.pure_acks_sent,
            stats.retransmissions,
            stats.packets_refused,
            stats.segments_dropped,
        ] {
            digest = mix(digest ^ value);
        }
        for app in &self.apps {
            digest = mix(digest ^ app.got.len() as u64 ^ (app.complete_ms.unwrap_or(0) << 20));
        }
        digest
    }
}

pub fn judge(seed: u64) -> Result<u64, String> {
    World::new(seed)
        .and_then(|mut world| world.run())
        .map_err(|failure| format!("seed {seed}: {failure}"))
}
