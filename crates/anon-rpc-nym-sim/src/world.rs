use std::collections::BTreeMap;
use std::net::{IpAddr, Ipv4Addr, SocketAddr};

use anon_rpc_nym::exit::Addresses;
use anon_rpc_nym::kind::Kind;
use anon_rpc_nym::link::Address;
use anon_rpc_nym::mix::{Counters, Cover, Sends};
use anon_rpc_nym::rng::Drbg;
use anon_rpc_nym::tunnel::{Config, Event, Now, Tunnel};
use tcpip::sim::peer::{content, serve_request};
use tcpip::{Stack, StreamId, StreamState};

use crate::exit::{Exit, Manner};
use crate::gateway::{Gateway, Heard};
use crate::mixnet::{EXITS, Faults, HOP_MS, MS, Mixnet};

pub use crate::mixnet::SECOND;

const SOCKET_BYTES: u64 = 128 * 1024;
pub const DEEP_SOCKET_BYTES: u64 = 1024 * 1024;
const UNIX_START: u64 = 1_767_200_000;
const TURNS_AT_ONE_INSTANT_MAX: u32 = 2_000;
pub const GATEWAY_WIRE: u64 = 30 * MS;
const SERVER: SocketAddr = SocketAddr::new(IpAddr::V4(Ipv4Addr::new(192, 0, 2, 9)), 443);

#[derive(Clone, Debug)]
pub struct Plan {
    pub cover: Cover,
    pub loss_per_mille: u64,
    pub duplicate_per_mille: u64,
    pub jitter_ms: u64,
    pub hop_ms: u64,
    pub acks_end_at: u64,
    pub patient_server: bool,
    pub uplink_bytes_per_second: u64,
    pub socket_bytes: u64,
    pub exits: [Manner; EXITS],
    pub impostor: bool,
    pub stall_at: Option<u64>,
    pub hang_up_at: Option<u64>,
    pub rotate_at: Option<u64>,
    pub retire_at: Option<u64>,
    pub sleep_at: Option<(u64, u64)>,
    pub pause_at: Option<(u64, u64)>,
    pub aged_until: Option<u64>,
    pub idle: u64,
    pub fetches: Vec<(u32, u32)>,
    pub limit: u64,
}

impl Default for Plan {
    fn default() -> Self {
        Self {
            cover: Cover::Full,
            loss_per_mille: 0,
            duplicate_per_mille: 0,
            jitter_ms: 20,
            hop_ms: HOP_MS,
            acks_end_at: u64::MAX,
            patient_server: false,
            uplink_bytes_per_second: 1_250_000,
            socket_bytes: SOCKET_BYTES,
            exits: [Manner::Honest; EXITS],
            impostor: false,
            stall_at: None,
            hang_up_at: None,
            rotate_at: None,
            retire_at: None,
            sleep_at: None,
            pause_at: None,
            aged_until: None,
            idle: 0,
            fetches: vec![(4_000, 700), (30_000, 300)],
            limit: 120 * SECOND,
        }
    }
}

#[derive(Debug)]
pub struct Outcome {
    pub failure: Option<String>,
    pub ended: Option<Kind>,
    pub finished: usize,
    pub at: u64,
    pub linked_at: Option<u64>,
    pub packet_at: Option<u64>,
    pub ready_at: Option<u64>,
    pub counters: Counters,
    pub link_losses: Vec<(u64, Kind)>,
    pub exits_tried: u32,
    pub blocks_least: usize,
    pub blocks_most: usize,
    pub pending_most: usize,
    pub blocks_after_retiring: usize,
    pub packets_made: u64,
    pub packets_delivered: u64,
    pub wakes: u64,
    pub digest: u64,
}

enum Flight {
    ToGateway { epoch: u32, bytes: Vec<u8> },
    ToClient { epoch: u32, bytes: Vec<u8> },
}

enum Script {
    Booting,
    Opening,
    Running(StreamId, Fetch),
    Idle(u64),
    Done,
}

struct Fetch {
    at: usize,
    to_send: Vec<u8>,
    got: usize,
}

struct World {
    plan: Plan,
    now: u64,
    rng: Drbg,
    mixnet: Mixnet,
    gateway: Gateway,
    flights: BTreeMap<(u64, u64), Flight>,
    order: u64,
    epoch: u32,
    uplink_free: u64,
    in_socket: u64,
    client: Tunnel,
    stack: Option<Stack>,
    script: Script,
    next_fetch: usize,
    exit: usize,
    out: Outcome,
}

pub fn run(seed: u64, plan: Plan, armed: Option<&'static str>) -> Outcome {
    anon_rpc_nym::sim::arm(armed);
    let outcome = World::new(seed, plan).run();
    anon_rpc_nym::sim::arm(None);
    outcome
}

impl World {
    fn new(seed: u64, plan: Plan) -> Self {
        let mut key = [0u8; 32];
        key[..8].copy_from_slice(&seed.to_le_bytes());
        let mut rng = Drbg::new(&key);
        let faults = Faults {
            loss_per_mille: plan.loss_per_mille,
            duplicate_per_mille: plan.duplicate_per_mille,
            jitter_ms: plan.jitter_ms,
            hop_ms: plan.hop_ms,
            acks_end_at: plan.acks_end_at,
            patient_server: plan.patient_server,
        };
        let mixnet = Mixnet::new(&mut rng, SERVER, plan.exits, faults);
        let mut gateway = Gateway::new(&mixnet.gateway_seeds[0], &mut rng);
        gateway.impostor = plan.impostor;
        let config = Config {
            topology: mixnet.topology.clone(),
            aged: plan.aged_until.is_some(),
            gateway: gateway.identity,
            cover: plan.cover,
            seed: rng.array(),
        };
        let client = Tunnel::new(config, clock(0));
        Self {
            plan,
            now: 0,
            rng,
            mixnet,
            gateway,
            flights: BTreeMap::new(),
            order: 0,
            epoch: 0,
            uplink_free: 0,
            in_socket: 0,
            client,
            stack: None,
            script: Script::Booting,
            next_fetch: 0,
            exit: 0,
            out: Outcome {
                failure: None,
                ended: None,
                finished: 0,
                at: 0,
                linked_at: None,
                packet_at: None,
                ready_at: None,
                counters: Counters::default(),
                link_losses: Vec::new(),
                exits_tried: 0,
                blocks_least: usize::MAX,
                blocks_most: 0,
                pending_most: 0,
                blocks_after_retiring: 0,
                packets_made: 0,
                packets_delivered: 0,
                wakes: 0,
                digest: 0xcbf2_9ce4_8422_2325,
            },
        }
    }

    fn fly(&mut self, at: u64, flight: Flight) {
        self.order += 1;
        self.flights.insert((at, self.order), flight);
    }

    fn open_link(&mut self) {
        self.epoch += 1;
        self.in_socket = 0;
        self.uplink_free = self.now;
        self.gateway.hang_up();
        let address = Address {
            host: "gateway.example",
            port: 9001,
            tls: true,
            identity: self.gateway.identity,
        };
        if let Err(kind) = self.client.open_link(&address, clock(self.now)) {
            self.out.ended = Some(kind);
        }
    }

    fn run(mut self) -> Outcome {
        self.open_link();
        let mut turns = 0;
        loop {
            self.step_client();
            self.out.pending_most = self.out.pending_most.max(self.client.unacknowledged());
            self.deliver_home();
            if self.out.failure.is_some() || self.out.ended.is_some() {
                break;
            }
            if matches!(self.script, Script::Done) {
                break;
            }
            let next = self.next_at();
            self.out.wakes += 1;
            if next > self.now {
                turns = 0;
                self.now = next;
            } else {
                turns += 1;
                if turns > TURNS_AT_ONE_INSTANT_MAX {
                    self.fail("the client spins: it is due again at the instant it just served");
                }
            }
            if self.now > self.plan.limit {
                self.fail("the script did not finish within the limit");
            }
            self.apply_plan();
            self.deliver();
            self.deliver_home();
        }
        self.out.at = self.now;
        self.out.counters = self.client.counters();
        let mut violations = self.mixnet.exits.iter().flat_map(Exit::violations);
        if let Some(violation) = violations.next() {
            self.fail(&violation);
        }
        self.out.blocks_most = self
            .mixnet
            .exits
            .iter()
            .map(|exit| exit.blocks_most)
            .max()
            .unwrap_or(0);
        self.out.packets_made = self.mixnet.exits.iter().map(|exit| exit.packets_made).sum();
        self.out.blocks_least = self
            .mixnet
            .exits
            .iter()
            .map(|exit| exit.blocks_least)
            .min()
            .unwrap_or(0);
        self.out
    }

    fn fail(&mut self, reason: &str) {
        self.out.failure.get_or_insert(reason.to_owned());
    }

    fn next_at(&self) -> u64 {
        let mut next = self.client.next_deadline();
        if let Some(stack) = &self.stack
            && self.client.wants_packet()
        {
            next = next.min(stack.next_deadline());
        }
        if let Some(((at, _), _)) = self.flights.first_key_value() {
            next = next.min(*at);
        }
        next = next.min(self.mixnet.next_at());
        if let Script::Idle(until) = self.script {
            next = next.min(until);
        }
        let plan = &self.plan;
        let marks = [
            plan.stall_at,
            plan.hang_up_at,
            plan.rotate_at,
            plan.retire_at,
            plan.aged_until,
        ];
        let marks = marks.into_iter().flatten().filter(|at| *at > self.now);
        next.min(marks.min().unwrap_or(u64::MAX)).max(self.now)
    }

    fn apply_plan(&mut self) {
        if let Some((at, len)) = self.plan.sleep_at
            && at <= self.now
        {
            self.plan.sleep_at = None;
            self.now += len;
        }
        if self.plan.hang_up_at.is_some_and(|at| at <= self.now) {
            self.plan.hang_up_at = None;
            self.epoch += 1;
            self.client.drop_link(Kind::GatewayUnavailable);
        }
        if self.plan.rotate_at.is_some_and(|at| at <= self.now) {
            self.plan.rotate_at = None;
            let next = self.mixnet.rotate();
            self.client.set_topology(next);
        }
        if self.plan.aged_until.is_some_and(|at| at <= self.now) {
            self.plan.aged_until = None;
            self.client.set_topology(self.mixnet.topology.clone());
        }
        if self.plan.retire_at.is_some_and(|at| at <= self.now) {
            self.plan.retire_at = None;
            self.mixnet.retire();
            self.out.blocks_after_retiring = self.mixnet.exits[self.exit].drop_stale();
        }
    }

    fn past_pause(&self, at: u64) -> u64 {
        match self.plan.pause_at {
            Some((from, len)) if (from..from + len).contains(&at) => from + len,
            _ => at,
        }
    }

    fn stalled(&self) -> bool {
        self.epoch == 1 && self.plan.stall_at.is_some_and(|at| at <= self.now)
    }

    fn deliver(&mut self) {
        while let Some(entry) = self.flights.first_entry() {
            if entry.key().0 > self.now {
                break;
            }
            match entry.remove() {
                Flight::ToGateway { epoch, bytes } if epoch == self.epoch => {
                    if self.stalled() {
                        continue;
                    }
                    self.in_socket -= bytes.len() as u64;
                    for Heard::Packet(packet) in self.gateway.receive(&bytes) {
                        self.out.packet_at.get_or_insert(self.now);
                        self.mixnet.accept(&packet, self.now);
                    }
                    self.flush_gateway();
                }
                Flight::ToClient { epoch, bytes } if epoch == self.epoch => self.hear(&bytes),
                _ => {}
            }
        }
    }

    fn deliver_home(&mut self) {
        for delivery in self.mixnet.advance(self.now) {
            let home = delivery.gateway == 0 && self.gateway.client == Some(delivery.client);
            if home && !self.stalled() {
                self.gateway.push(&delivery.payload);
            }
        }
        self.flush_gateway();
    }

    fn flush_gateway(&mut self) {
        let bytes = std::mem::take(&mut self.gateway.output);
        if !bytes.is_empty() {
            let epoch = self.epoch;
            let at = self.past_pause(self.now) + GATEWAY_WIRE;
            self.fly(at, Flight::ToClient { epoch, bytes });
        }
    }

    fn hear(&mut self, bytes: &[u8]) {
        for byte in bytes.iter().step_by(97) {
            self.out.digest = (self.out.digest ^ u64::from(*byte)).wrapping_mul(0x0100_0000_01b3);
        }
        let stack = &mut self.stack;
        let now = self.now;
        let delivered = &mut self.out.packets_delivered;
        let received = self.client.receive(bytes, clock(now), |packet| {
            *delivered += 1;
            if let Some(stack) = stack {
                let _ = stack.receive(packet, now);
            }
        });
        let _ = received;
    }

    fn step_client(&mut self) {
        while let Some(event) = self.client.poll_event() {
            self.on_event(event);
        }
        self.step_script();
        if let Some(stack) = &mut self.stack {
            while stack.poll_echo().is_some() {}
            if self.client.take_probe(clock(self.now)) {
                let _ = stack.ping(SERVER.ip(), self.now);
            }
            let mut packet = [0u8; 1500];
            while self.client.wants_packet() {
                let Some(len) = stack.poll_transmit(&mut packet, self.now) else {
                    break;
                };
                let packet = &packet[..len];
                let sends = if tcpip::is_bare_ack(packet) {
                    Sends::Once
                } else {
                    Sends::Twice
                };
                assert!(self.client.send_packet(packet, sends, clock(self.now)));
            }
        }
        self.client.tick(clock(self.now));
        self.write_socket();
        let silent = self.mixnet.exits[self.exit].heard_data_at;
        let live = matches!(self.script, Script::Running(..) | Script::Idle(_));
        if live && !self.stalled() && self.now.saturating_sub(silent) > 60 * SECOND {
            self.fail("the exit heard no packet for 60 s and drops the client");
        }
    }

    fn write_socket(&mut self) {
        let room = self.plan.socket_bytes.saturating_sub(self.in_socket);
        let output = self.client.output();
        let len = output
            .len()
            .min(usize::try_from(room).unwrap_or(usize::MAX));
        if len == 0 {
            return;
        }
        let bytes = output[..len].to_vec();
        self.client.wrote(len);
        self.in_socket += len as u64;
        let start = self.uplink_free.max(self.now);
        let took = len as u64 * SECOND / self.plan.uplink_bytes_per_second;
        self.uplink_free = self.past_pause(start + took);
        let epoch = self.epoch;
        self.fly(
            self.uplink_free + GATEWAY_WIRE,
            Flight::ToGateway { epoch, bytes },
        );
    }

    fn on_event(&mut self, event: Event) {
        match event {
            Event::LinkOpen if self.stack.is_none() => {
                self.out.linked_at.get_or_insert(self.now);
                self.try_exit();
            }
            Event::LinkOpen => {}
            Event::LinkLost(kind) => {
                self.out.link_losses.push((self.now, kind));
                if kind == Kind::GatewayUnavailable {
                    self.open_link();
                } else {
                    self.out.ended = Some(kind);
                }
            }
            Event::Connected(addresses) => self.connected(addresses),
            Event::ExitLost(_) => {
                self.exit += 1;
                self.try_exit();
            }
            Event::PolicyRefused(_) => self.fail("nothing was refused by policy"),
        }
    }

    fn try_exit(&mut self) {
        let Some(exit) = self.mixnet.topology.exits.get(self.exit).copied() else {
            self.exit = 0;
            self.out.ended = Some(Kind::ExitUnavailable);
            return;
        };
        self.out.exits_tried += 1;
        if let Err(kind) = self.client.connect_exit(&exit, clock(self.now)) {
            self.out.ended = Some(kind);
        }
    }

    fn connected(&mut self, addresses: Addresses) {
        let given = tcpip::Addresses {
            ipv4: addresses.v4,
            ipv6: addresses.v6,
            mtu: addresses.mtu,
        };
        let config = tcpip::Config {
            keepalive_idle_ms: None,
            ..tcpip::Config::new()
        };
        let stack = Stack::new(config, given, &self.rng.array(), self.now);
        self.stack = Some(stack.expect("the exit's addresses are usable"));
        self.out.ready_at.get_or_insert(self.now);
        self.script = Script::Opening;
    }

    fn step_script(&mut self) {
        let Some(stack) = &mut self.stack else {
            return;
        };
        match &mut self.script {
            Script::Booting | Script::Done => {}
            Script::Idle(until) if *until > self.now => {}
            Script::Idle(_) | Script::Opening => {
                let Some(&(down, up)) = self.plan.fetches.get(self.next_fetch) else {
                    self.script = Script::Done;
                    return;
                };
                let seed = u32::try_from(self.next_fetch).expect("a few fetches");
                let mut to_send = serve_request(down, up, seed, 0).to_vec();
                to_send.extend((0..up as usize).map(|index| content(seed, index)));
                let id = stack.connect(SERVER, self.now).expect("a free stream");
                let fetch = Fetch {
                    at: 0,
                    to_send,
                    got: 0,
                };
                self.script = Script::Running(id, fetch);
                self.step_script();
            }
            Script::Running(id, fetch) => {
                let id = *id;
                let sent = stack.send(id, &fetch.to_send[fetch.at..]).unwrap_or(0);
                fetch.at += sent;
                let seed = u32::try_from(self.next_fetch).expect("a few fetches");
                let bytes = stack.recv(id).unwrap_or_default().to_vec();
                let wrong = bytes
                    .iter()
                    .enumerate()
                    .any(|(index, byte)| *byte != content(seed, fetch.got + index));
                let _ = stack.consume(id, bytes.len());
                fetch.got += bytes.len();
                let (down, _) = self.plan.fetches[self.next_fetch];
                let state = stack.stream_state(id).unwrap_or(StreamState::Reset);
                if wrong {
                    self.fail("the app read bytes the server never sent");
                } else if fetch.got >= down as usize {
                    let _ = stack.close(id);
                    self.next_fetch += 1;
                    self.out.finished += 1;
                    self.script = Script::Idle(self.now + self.plan.idle);
                } else if !matches!(state, StreamState::Connecting | StreamState::Open) {
                    self.fail(&format!("the stream ended early: {state:?}"));
                }
            }
        }
    }
}

fn clock(now: u64) -> Now {
    Now {
        nanos: now,
        unix_seconds: UNIX_START + now / SECOND,
    }
}
