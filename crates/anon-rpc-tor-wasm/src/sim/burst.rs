use std::boxed::Box;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::format;
use std::rc::Rc;
use std::string::{String, ToString};
use std::sync::Arc;
use std::vec::Vec;

use anon_rpc_tor::kind::Kind;
use anon_rpc_tor::rng::Drbg;
use http1::sim::fixed_gzip;
use tls_client::roots::Roots;

use super::{Digest, Draw, Verdict, drbg};
use crate::client::IDLE_AGE_MS;
use crate::coding::{DECODED_HELD_BYTES_MAX, READ_BATCH_BYTES};
use crate::driver::{Action, CallId};
use crate::http::{FetchError, Request, Scheme};
use crate::known::{KNOWN_CHAINS_MAX, KnownChains};
use crate::mux::PING_QUIET_MS;
use crate::provider;
use crate::route::{LINKS_MAX, Order, RELEASE_PIECE_BYTES, Router, UNREAD_BYTES_MAX, WAITERS_MAX};

pub const BURST_KEYS_MAX: u64 = 3;
pub const BURST_ORIGINS_MAX: u64 = 7;
pub const BURST_CALLS_MAX: u64 = 71;
pub const WARM_CALLS_MAX: u64 = 8;
pub const PIECE_BYTES_MAX: u64 = 4_096;
pub const IMPOSTOR_ONE_IN: u64 = 16;
pub const BURST_STEPS_MAX: usize = 1 << 20;
pub const BASE_PORT: u16 = 8_443;
pub const IDLE_WIRE_BYTES_MAX: u64 = 5_120;
pub const IDLE_WIRE_TLS12_BYTES_MAX: u64 = 8_192;
pub const IDLE_SHARED_BYTES_MAX: u64 = 16_384;
pub const STEP_MS_MAX: u64 = 40;
pub const LOSE_ONE_IN: u64 = 2;
pub const LATE_CALLS: usize = 2;
pub const WIDE_ONE_IN: u64 = 16;
pub const ABANDON_ONE_IN: u64 = 4;
pub const SLOW_ONE_IN: u64 = 4;
pub const SLOW_READ_BYTES_MIN: u64 = 8_192;
pub const SLOW_READ_BYTES_MAX: u64 = 16_384;
pub const SLOW_READ_EVERY_MS_MIN: u64 = 1_000;
pub const SLOW_READ_EVERY_MS_MAX: u64 = 2_000;
pub const LARGE_ANSWER_BYTES: usize = 1_536 * 1_024;
pub const LARGE_MAGIC: [u8; 4] = *b"LRGE";
pub const HUGE_ANSWER_BYTES: usize = 6 << 20;
pub const HUGE_MAGIC: [u8; 4] = *b"HUGE";
pub const FAST_ONE_IN: u64 = 2;
pub const LATE_CELLS: u64 = 9_000;
pub const TOR_WINDOW_BYTES: u64 = 500 * 498;
pub const LATE_BYTES: u64 = LATE_CELLS * 498;
pub const RECORD_BYTES_MAX: u64 = 16_384;
pub const HTTP1_UNREAD_BYTES_MAX: u64 =
    UNREAD_BYTES_MAX + RELEASE_PIECE_BYTES as u64 + 2 * RECORD_BYTES_MAX + PIECE_BYTES_MAX;
pub const H2_UNREAD_BYTES_MAX: u64 = http2::STREAM_WINDOW_BYTES_MAX as u64;
pub const CODED_MAGIC: [u8; 4] = *b"GZIP";
pub const CODED_LARGE_MAGIC: [u8; 4] = *b"LRGZ";
pub const CODED_RESET_MAGIC: [u8; 4] = *b"GZRS";
pub const CODED_EDGE_BYTES: usize = 64 * 1_024;
pub const CODED_TAIL_BYTES: usize = 1_536 * 1_024;
pub const CODED_ONE_IN: u64 = 4;
pub const GZIP_LARGE_ONE_IN: u64 = 2;
pub const GZIP_RESET_ONE_IN: u64 = 2;
pub const GZIP_SLOW_ONE_IN: u64 = 2;
pub const MATCH_DISTANCE_MAX: usize = 32 * 1_024;
pub const SENT_CODED: &str = "x-sent-coded";
pub const STILL_MS_MAX: u64 = 40 * IDLE_AGE_MS;
pub const H2_ENCODED_HELD_BYTES_MAX: u64 = http2::STREAM_WINDOW_BYTES_MAX as u64;
pub const HTTP1_ENCODED_HELD_BYTES_MAX: u64 = HTTP1_UNREAD_BYTES_MAX - UNREAD_BYTES_MAX;
const TAG_BYTES: usize = 8;
const MAGIC_END: usize = TAG_BYTES + LARGE_MAGIC.len();
const MAGICS: [[u8; 4]; 5] = [
    LARGE_MAGIC,
    HUGE_MAGIC,
    CODED_MAGIC,
    CODED_LARGE_MAGIC,
    CODED_RESET_MAGIC,
];

fn magic(request_body: &[u8]) -> Option<[u8; 4]> {
    let at: [u8; 4] = request_body.get(TAG_BYTES..MAGIC_END)?.try_into().ok()?;
    MAGICS.contains(&at).then_some(at)
}

fn coded_magic(request_body: &[u8]) -> bool {
    magic(request_body).is_some_and(|at| at != LARGE_MAGIC && at != HUGE_MAGIC)
}

fn noise(request_body: &[u8], salt: u64, len: usize) -> Vec<u8> {
    let mut state = request_body.iter().fold(salt | 1, |state, byte| {
        (state ^ u64::from(*byte)).rotate_left(9) | 1
    });
    (0..len)
        .map(|_| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state.to_le_bytes()[0]
        })
        .collect()
}

pub fn answer_of(request_body: &[u8]) -> Vec<u8> {
    let repeated = || {
        request_body
            .iter()
            .copied()
            .cycle()
            .take(LARGE_ANSWER_BYTES)
    };
    match magic(request_body) {
        Some(LARGE_MAGIC) => repeated().collect(),
        Some(HUGE_MAGIC) => request_body
            .iter()
            .copied()
            .cycle()
            .take(HUGE_ANSWER_BYTES)
            .collect(),
        Some(CODED_LARGE_MAGIC | CODED_RESET_MAGIC) => {
            let mut answer = noise(request_body, 1, CODED_EDGE_BYTES);
            answer.extend(repeated());
            answer.extend(noise(request_body, 2, CODED_TAIL_BYTES));
            answer
        }
        _ => request_body.to_vec(),
    }
}

pub struct Reply {
    pub coded: bool,
    pub data: Vec<u8>,
    pub reset_at: Option<usize>,
}

pub fn reply_to(request_body: &[u8], gzip_asked: bool) -> Reply {
    let answer = answer_of(request_body);
    if !gzip_asked || !coded_magic(request_body) {
        return Reply {
            coded: false,
            data: answer,
            reset_at: None,
        };
    }
    let period = request_body.len().max(1);
    let distance = (MATCH_DISTANCE_MAX / period * period).max(1);
    let data = fixed_gzip(&answer, distance);
    let reset_at = (magic(request_body) == Some(CODED_RESET_MAGIC)).then_some(data.len() / 3);
    Reply {
        coded: true,
        data,
        reset_at,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Slow {
    pub call: usize,
    pub bytes: u64,
    pub every_ms: u64,
    pub fast: bool,
}

const SERVERS: [Server; 13] = [
    Server::Http2,
    Server::Http2,
    Server::Http2,
    Server::Http2,
    Server::Http2,
    Server::Http2,
    Server::Http1,
    Server::Http1,
    Server::Refuse,
    Server::GoAway,
    Server::Lose,
    Server::Mute,
    Server::Flood,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Server {
    Http2,
    Http1,
    Refuse,
    GoAway,
    Lose,
    Mute,
    Flood,
    UntilClose,
    UntilCut,
    LengthThenClose,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Negotiated {
    pub offered_h2: bool,
    pub chose_h2: bool,
    pub tls12: bool,
}

pub trait Peer {
    fn roots(&self) -> Vec<Vec<u8>>;
    fn host(&self) -> String;
    fn now_s(&self) -> u64;
    fn accept(&mut self, conn: u32, server: Server, impostor: bool);
    fn input(&mut self, conn: u32, bytes: &[u8]) -> Result<Vec<u8>, String>;
    fn negotiated(&self, conn: u32) -> Option<Negotiated>;
    fn received(&self, conn: u32) -> Vec<Vec<u8>>;
    fn processed(&self, conn: u32) -> Vec<Vec<u8>>;
    fn said_goodbye(&self, conn: u32) -> bool;
    fn close(&mut self, conn: u32);
    fn heap_bytes(&self) -> u64;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BurstCall {
    pub key: u64,
    pub origin: u16,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BurstPlan {
    pub calls: Vec<BurstCall>,
    pub warm: Vec<BurstCall>,
    pub again: Vec<BurstCall>,
    pub servers: Vec<Server>,
    pub impostors: bool,
    pub piece_bytes_max: u64,
    pub abandon: bool,
    pub slow: Option<Slow>,
    pub abandon_early: bool,
    pub gzip: GzipPlan,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct GzipPlan {
    pub seed: u64,
    pub slow: bool,
    pub large: Option<usize>,
    pub reset: Option<usize>,
}

impl GzipPlan {
    fn draw(seed: u64, calls: usize, slow: Option<Slow>) -> Self {
        let mut drbg = drbg(seed, b'g');
        let mut pick = |one_in: u64| {
            let index = usize::try_from(drbg.draw(calls as u64)).unwrap_or(0);
            let taken = slow.is_some_and(|slow| slow.call == index);
            (drbg.draw(one_in) == 0 && !taken).then_some(index)
        };
        let large = pick(GZIP_LARGE_ONE_IN);
        let reset = pick(GZIP_RESET_ONE_IN).filter(|index| Some(*index) != large);
        Self {
            seed: drbg.draw(u64::MAX),
            slow: slow.is_some() && drbg.draw(GZIP_SLOW_ONE_IN) == 0,
            large,
            reset,
        }
    }

    fn magic(&self, index: usize, slow: bool) -> Option<[u8; 4]> {
        let small = (self.seed ^ index as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 61;
        match (slow, self.large == Some(index), self.reset == Some(index)) {
            (true, _, _) if self.slow => Some(CODED_LARGE_MAGIC),
            (true, _, _) => Some(LARGE_MAGIC),
            (false, true, _) => Some(CODED_LARGE_MAGIC),
            (false, false, true) => Some(CODED_RESET_MAGIC),
            (false, false, false) => (small < 8 / CODED_ONE_IN).then_some(CODED_MAGIC),
        }
    }
}

impl BurstPlan {
    pub fn draw(seed: u64) -> Self {
        let mut drbg = drbg(seed, b'b');
        if drbg.draw(WIDE_ONE_IN) == 0 {
            return Self::wide(&mut drbg);
        }
        let keys = 1 + drbg.draw(BURST_KEYS_MAX);
        let origins = 1 + drbg.draw(BURST_ORIGINS_MAX);
        let servers = (0..origins)
            .map(|_| SERVERS[usize::try_from(drbg.draw(SERVERS.len() as u64)).unwrap_or(0)])
            .collect();
        let count = 1 + drbg.draw(BURST_CALLS_MAX);
        let calls = (0..count)
            .map(|_| draw_call(&mut drbg, keys, origins))
            .collect();
        let warm_count = drbg.draw(WARM_CALLS_MAX + 1);
        let warm: Vec<BurstCall> = (0..warm_count)
            .map(|_| draw_call(&mut drbg, keys, origins))
            .collect();
        Self {
            calls,
            again: warm.iter().chain(&warm).copied().collect(),
            warm,
            servers,
            impostors: drbg.draw(2) == 0,
            piece_bytes_max: 1 + drbg.draw(PIECE_BYTES_MAX),
            abandon: drbg.draw(ABANDON_ONE_IN) == 0,
            slow: None,
            abandon_early: false,
            gzip: GzipPlan::default(),
        }
        .with_slow(&mut drbg)
        .with_early(&mut drbg)
        .with_gzip(seed)
        .with_fast(seed)
    }

    fn with_fast(mut self, seed: u64) -> Self {
        let mut drbg = drbg(seed, b'f');
        if let Some(slow) = self.slow.as_mut() {
            slow.fast = drbg.draw(FAST_ONE_IN) == 0;
        }
        self
    }

    fn with_gzip(mut self, seed: u64) -> Self {
        self.gzip = GzipPlan::draw(seed, self.calls.len(), self.slow);
        self
    }

    fn wide(drbg: &mut Drbg) -> Self {
        let filled = u16::try_from(LINKS_MAX).unwrap_or(u16::MAX);
        let mut calls: Vec<BurstCall> = (0..filled)
            .map(|origin| BurstCall { key: 0, origin })
            .collect();
        let shared = u16::try_from(drbg.draw(u64::from(filled))).unwrap_or(0);
        let pair = BurstCall {
            key: 1,
            origin: shared,
        };
        calls.extend([pair, pair]);
        Self {
            calls,
            warm: Vec::new(),
            again: Vec::new(),
            servers: vec![Server::Http2; usize::from(filled)],
            impostors: false,
            piece_bytes_max: 1 + drbg.draw(PIECE_BYTES_MAX),
            abandon: false,
            slow: None,
            abandon_early: false,
            gzip: GzipPlan::default(),
        }
    }

    fn with_early(mut self, drbg: &mut Drbg) -> Self {
        self.abandon_early = self.abandon && drbg.draw(2) == 0;
        self
    }

    fn with_slow(mut self, drbg: &mut Drbg) -> Self {
        if drbg.draw(SLOW_ONE_IN) != 0 {
            return self;
        }
        self.abandon = false;
        self.piece_bytes_max = PIECE_BYTES_MAX;
        self.slow = Some(Slow {
            call: usize::try_from(drbg.draw(self.calls.len() as u64)).unwrap_or(0),
            bytes: SLOW_READ_BYTES_MIN + drbg.draw(SLOW_READ_BYTES_MAX - SLOW_READ_BYTES_MIN + 1),
            every_ms: SLOW_READ_EVERY_MS_MIN
                + drbg.draw(SLOW_READ_EVERY_MS_MAX - SLOW_READ_EVERY_MS_MIN + 1),
            fast: false,
        });
        self
    }

    fn server(&self, origin: u16) -> Server {
        self.servers
            .get(usize::from(origin))
            .copied()
            .unwrap_or(Server::Http2)
    }
}

fn draw_call(drbg: &mut Drbg, keys: u64, origins: u64) -> BurstCall {
    BurstCall {
        key: drbg.draw(keys),
        origin: u16::try_from(drbg.draw(origins)).unwrap_or(0),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Burst {
    pub verdict: Verdict,
    pub handshakes: u32,
    pub checks: u32,
    pub h2_handshakes: u32,
    pub idle_wires: u32,
    pub idle_wire_bytes: u64,
    pub idle_shared: u32,
    pub idle_shared_bytes: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Outcome {
    Pending,
    Cancelled,
    Answered { status: u16, body: Vec<u8> },
    Failed(FetchError),
}

struct Conn {
    key: u64,
    origin: u16,
    impostor: bool,
    down: VecDeque<u8>,
    heard_ms: u64,
    window_bytes: Option<u64>,
}

impl Conn {
    fn deliverable(&self) -> usize {
        let window = self
            .window_bytes
            .map_or(usize::MAX, |bytes| usize::try_from(bytes).unwrap_or(0));
        self.down.len().min(window)
    }
}

struct World<'p> {
    peer: &'p mut dyn Peer,
    plan: BurstPlan,
    drbg: Drbg,
    router: Router,
    known: Rc<KnownChains>,
    calls: Vec<BurstCall>,
    bodies: Vec<Vec<u8>>,
    outcomes: Vec<Outcome>,
    conns: BTreeMap<u32, Conn>,
    gone: BTreeMap<u32, Conn>,
    impostor_calls: BTreeSet<CallId>,
    first_wave_conns: u32,
    late: Vec<BurstCall>,
    quiet_at_late: Vec<(u32, BTreeSet<u32>)>,
    handshakes: u32,
    digest: Digest,
    reads: VecDeque<(CallId, u64)>,
    unreported: BTreeMap<usize, u64>,
    unread: BTreeMap<usize, u64>,
    unread_max: BTreeMap<usize, u64>,
    slow_next_ms: u64,
    late_at_ms: Option<u64>,
    finished_ms: BTreeMap<usize, u64>,
    heads: BTreeMap<usize, Coded>,
    encoded_held_max: BTreeMap<usize, u64>,
    moved_ms: u64,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Coded {
    sent: bool,
    kept: bool,
}

pub fn judge_burst(seed: u64, peer: &mut dyn Peer) -> Result<Burst, String> {
    judge_burst_plan(seed, &BurstPlan::draw(seed), peer)
}

pub fn judge_burst_plan(seed: u64, plan: &BurstPlan, peer: &mut dyn Peer) -> Result<Burst, String> {
    let mut world = World::new(seed, plan.clone(), peer)?;
    let judged = world.run().and_then(|()| world.judge_checks());
    let held = world.idle_bytes();
    world.close_open();
    let (checks, h2_handshakes) = judged.map_err(|why| format!("seed {seed} {plan:?}: {why}"))?;
    let (idle_wires, idle_wire_bytes, idle_shared, idle_shared_bytes) =
        held.map_err(|why| format!("seed {seed} {plan:?}: {why}"))?;
    Ok(Burst {
        verdict: Verdict::Pass {
            digest: world.digest.0,
        },
        handshakes: world.handshakes,
        checks,
        h2_handshakes,
        idle_wires,
        idle_wire_bytes,
        idle_shared,
        idle_shared_bytes,
    })
}

impl<'p> World<'p> {
    fn new(seed: u64, plan: BurstPlan, peer: &'p mut dyn Peer) -> Result<Self, String> {
        let mut roots = Roots::new();
        for der in peer.roots() {
            roots
                .add(der)
                .map_err(|error| format!("the peer's root was refused: {error:?}"))?;
        }
        let known = Rc::new(KnownChains::default());
        let router_ms = peer.now_s() * 1_000;
        let mut router = Router::new(&provider::SIM, Rc::clone(&known), router_ms);
        router.roots = Some(Arc::new(roots));
        Ok(Self {
            peer,
            plan,
            drbg: drbg(seed, b'B'),
            router,
            known,
            calls: Vec::new(),
            bodies: Vec::new(),
            outcomes: Vec::new(),
            conns: BTreeMap::new(),
            gone: BTreeMap::new(),
            impostor_calls: BTreeSet::new(),
            first_wave_conns: u32::MAX,
            late: Vec::new(),
            quiet_at_late: Vec::new(),
            handshakes: 0,
            digest: Digest(Digest::OFFSET),
            reads: VecDeque::new(),
            unreported: BTreeMap::new(),
            unread: BTreeMap::new(),
            unread_max: BTreeMap::new(),
            slow_next_ms: 0,
            late_at_ms: None,
            finished_ms: BTreeMap::new(),
            heads: BTreeMap::new(),
            encoded_held_max: BTreeMap::new(),
            moved_ms: router_ms,
        })
    }

    fn run(&mut self) -> Result<(), String> {
        let first = self.plan.calls.clone();
        self.late = first.iter().take(LATE_CALLS).copied().collect();
        self.wave(&first)?;
        self.late.clear();
        self.judge_calls(0)?;
        self.judge_quiet()?;
        self.judge_reads()?;
        self.first_wave_conns = self.first_wave_conns.min(self.accepted());
        let first_warm = self.calls.len();
        let warm = self.plan.warm.clone();
        self.wave(&warm)?;
        self.judge_calls(first_warm)?;
        self.judge_sharing()?;
        let mut out = Vec::new();
        self.router.now_ms += IDLE_AGE_MS;
        self.router.tick(&mut out);
        self.settle(out)?;
        let proven = self.proven_http1();
        self.router.joined.clear();
        let after_idle = self.calls.len();
        let again = self.plan.again.clone();
        self.wave(&again)?;
        self.judge_calls(after_idle)?;
        if let Some((key, port)) = self
            .router
            .joined
            .iter()
            .find(|place| proven.contains(place))
        {
            return Err(format!(
                "a call on key {key} to port {port} waited for a handshake where that origin chose HTTP/1.1"
            ));
        }
        self.judge_sharing()
    }

    fn accepted(&self) -> u32 {
        u32::try_from(self.conns.len() + self.gone.len()).unwrap_or(u32::MAX)
    }

    fn proven_http1(&self) -> BTreeSet<(u64, u16)> {
        self.conns
            .iter()
            .chain(&self.gone)
            .filter(|(id, _)| {
                self.peer
                    .negotiated(**id)
                    .is_some_and(|chosen| chosen.offered_h2 && !chosen.chose_h2)
            })
            .map(|(_, conn)| (conn.key, BASE_PORT + conn.origin))
            .collect()
    }

    fn wave(&mut self, calls: &[BurstCall]) -> Result<(), String> {
        let mut out = Vec::new();
        for call in calls {
            self.fetch(*call, &mut out);
        }
        self.settle(out)?;
        self.pump()
    }

    fn fetch(&mut self, call: BurstCall, out: &mut Vec<Action>) {
        let index = CallId::try_from(self.calls.len()).unwrap_or(CallId::MAX);
        let host = self.peer.host();
        let port = BASE_PORT + call.origin;
        let len = 8 + usize::try_from(self.drbg.draw(256)).unwrap_or(0);
        let mut body: Vec<u8> = (0..len)
            .map(|_| u8::try_from(self.drbg.draw(256)).unwrap_or(0))
            .collect();
        body[..4].copy_from_slice(&index.to_be_bytes());
        body[4..8].copy_from_slice(&u32::try_from(call.key).unwrap_or(0).to_be_bytes());
        let slow = self
            .plan
            .slow
            .is_some_and(|slow| slow.call == self.calls.len());
        if magic(&body).is_some() {
            body[TAG_BYTES] ^= 1;
        }
        let fast = slow && self.plan.slow.is_some_and(|slow| slow.fast);
        let magic = if fast {
            Some(HUGE_MAGIC)
        } else {
            self.plan.gzip.magic(self.calls.len(), slow)
        };
        if let Some(magic) = magic {
            body.resize(body.len().max(MAGIC_END), 0);
            body[TAG_BYTES..MAGIC_END].copy_from_slice(&magic);
        }
        let request = Request {
            method: "POST".to_string(),
            scheme: Scheme::Https,
            authority: format!("{host}:{port}"),
            host,
            port,
            target: "/".to_string(),
            headers: Vec::new(),
            body: body.clone(),
        };
        self.calls.push(call);
        self.bodies.push(body);
        self.outcomes.push(Outcome::Pending);
        self.router.fetch(index, Box::new(request), call.key, out);
    }
}

impl World<'_> {
    fn settle(&mut self, mut out: Vec<Action>) -> Result<(), String> {
        // Bound: each round applies the actions and orders of the last; a call opens at most TURNS_MAX + 1 streams.
        for _ in 0..BURST_STEPS_MAX {
            for action in core::mem::take(&mut out) {
                self.on_action(action)?;
            }
            if let Some((call, bytes)) = self.reads.pop_front() {
                self.read(call, bytes, &mut out);
                continue;
            }
            let Some(order) = self.router.take_order() else {
                return Ok(());
            };
            self.on_order(order, &mut out)?;
        }
        Err("the router never ran out of orders".to_string())
    }

    fn on_order(&mut self, order: Order, out: &mut Vec<Action>) -> Result<(), String> {
        match order {
            Order::Open {
                call,
                isolation,
                port,
                ..
            } => {
                let conn = self.accept(call, isolation, port);
                let stream = anon_rpc_tor::client::StreamId(conn);
                self.router.opened(call, stream, out);
                self.router.connected(stream);
            }
            Order::Start(call) => self.router.start(call, out),
            Order::Write(stream, bytes) => self.write(stream.0, &bytes, out)?,
            Order::Pace(stream) => {
                let late = if self.plan.slow.is_some_and(|slow| slow.fast) {
                    LATE_BYTES
                } else {
                    0
                };
                if let Some(conn) = self.conns.get_mut(&stream.0) {
                    conn.window_bytes = Some(TOR_WINDOW_BYTES + late);
                }
            }
            Order::Read(stream, bytes) => {
                if let Some(conn) = self.conns.get_mut(&stream.0) {
                    conn.window_bytes = conn.window_bytes.map(|window| window + bytes);
                }
            }
            Order::Release(stream) => {
                self.judge_goodbye(stream.0)?;
                if let Some(conn) = self.conns.remove(&stream.0) {
                    self.gone.insert(stream.0, conn);
                }
                self.peer.close(stream.0);
            }
        }
        Ok(())
    }

    fn accept(&mut self, call: CallId, key: u64, port: u16) -> u32 {
        let conn = u32::try_from(self.conns.len() + self.gone.len()).unwrap_or(u32::MAX);
        let origin = port - BASE_PORT;
        let impostor = self.plan.impostors && self.drbg.draw(IMPOSTOR_ONE_IN) == 0;
        if impostor {
            self.impostor_calls.insert(call);
        }
        self.handshakes += 1;
        self.peer.accept(conn, self.plan.server(origin), impostor);
        self.conns.insert(
            conn,
            Conn {
                key,
                origin,
                impostor,
                down: VecDeque::new(),
                heard_ms: self.router.now_ms,
                window_bytes: None,
            },
        );
        conn
    }

    fn write(&mut self, id: u32, bytes: &[u8], out: &mut Vec<Action>) -> Result<(), String> {
        if !self.conns.contains_key(&id) {
            return Ok(());
        }
        let answer = self.peer.input(id, bytes)?;
        let Some(conn) = self.conns.get_mut(&id) else {
            return Ok(());
        };
        conn.down.extend(answer);
        let lose = self.plan.server(conn.origin) == Server::Lose
            && !self.peer.processed(id).is_empty()
            && self.drbg.draw(LOSE_ONE_IN) == 0;
        if lose {
            self.digest.add(format!("lose {id}").as_bytes());
            if let Some(conn) = self.conns.remove(&id) {
                self.gone.insert(id, conn);
            }
            self.peer.close(id);
            let stream = anon_rpc_tor::client::StreamId(id);
            self.router
                .ended(stream, Some(Kind::RemoteNetworkFailed), out);
        }
        Ok(())
    }

    fn on_action(&mut self, action: Action) -> Result<(), String> {
        let moved = matches!(
            action,
            Action::Respond { .. }
                | Action::Body { .. }
                | Action::CallFailed { .. }
                | Action::Finish { .. }
        );
        if moved {
            self.moved_ms = self.router.now_ms;
        }
        let (call, next) = match action {
            Action::Respond {
                call,
                status,
                headers,
            } => {
                let has = |wanted: &str| headers.iter().any(|(name, _)| name == wanted);
                let coded = Coded {
                    sent: has(SENT_CODED),
                    kept: has("content-encoding") || has("content-length"),
                };
                self.heads
                    .insert(usize::try_from(call).unwrap_or(usize::MAX), coded);
                (
                    call,
                    Outcome::Answered {
                        status,
                        body: Vec::new(),
                    },
                )
            }
            Action::Body { call, bytes } => {
                let at = usize::try_from(call).unwrap_or(usize::MAX);
                if let Some(Outcome::Answered { body, .. }) = self.outcomes.get_mut(at) {
                    body.extend_from_slice(&bytes);
                }
                self.arrived(at, bytes.len() as u64);
                return Ok(());
            }
            Action::CallFailed { call, error, .. } => (call, Outcome::Failed(error)),
            Action::Finish { call } => {
                self.digest.add(format!("finish {call}").as_bytes());
                let at = usize::try_from(call).unwrap_or(usize::MAX);
                self.finished_ms.insert(at, self.router.now_ms);
                return Ok(());
            }
            _ => return Ok(()),
        };
        let at = usize::try_from(call).unwrap_or(usize::MAX);
        let slot = self.outcomes.get_mut(at).ok_or("an action for no call")?;
        if matches!(slot, Outcome::Failed(_) | Outcome::Cancelled) {
            return Err(format!(
                "call {call} acted on after it failed or was cancelled"
            ));
        }
        *slot = next;
        Ok(())
    }
}

impl World<'_> {
    fn pump(&mut self) -> Result<(), String> {
        // Bound: each step moves at least one octet the peer wrote, or fires a router wake that ends or pings a connection.
        for _ in 0..BURST_STEPS_MAX {
            let waiting: Vec<u32> = self
                .conns
                .iter()
                .filter(|(_, conn)| conn.deliverable() > 0)
                .map(|(id, _)| *id)
                .collect();
            let mut out = Vec::new();
            self.sample_held();
            if self.router.now_ms.saturating_sub(self.moved_ms) > STILL_MS_MAX {
                return Err(format!("no call moved for {STILL_MS_MAX} ms"));
            }
            if waiting.is_empty() {
                let router_ms = self.router.wake_ms();
                let Some(at_ms) = router_ms
                    .into_iter()
                    .chain(self.slow_due_ms())
                    .chain(self.late_at_ms)
                    .min()
                else {
                    return Ok(());
                };
                self.router.now_ms = self.router.now_ms.max(at_ms);
                self.digest.add(format!("wake {at_ms}").as_bytes());
                if router_ms == Some(at_ms) || self.late_at_ms == Some(at_ms) {
                    self.on_wake(&mut out)?;
                }
                self.read_slowly(&mut out);
                self.settle(out)?;
                continue;
            }
            let pick = usize::try_from(self.drbg.draw(waiting.len() as u64)).unwrap_or(0);
            let id = waiting[pick];
            let len = usize::try_from(1 + self.drbg.draw(self.plan.piece_bytes_max)).unwrap_or(1);
            self.router.now_ms += self.drbg.draw(1 + STEP_MS_MAX / waiting.len() as u64);
            let Some(conn) = self.conns.get_mut(&id) else {
                continue;
            };
            conn.heard_ms = self.router.now_ms;
            let take = len.min(conn.deliverable());
            conn.window_bytes = conn.window_bytes.map(|window| window - take as u64);
            let piece: Vec<u8> = conn.down.drain(..take).collect();
            self.digest.add(format!("{id} {take}").as_bytes());
            self.router
                .data(anon_rpc_tor::client::StreamId(id), &piece, &mut out);
            self.router.tick(&mut out);
            self.read_slowly(&mut out);
            self.settle(out)?;
        }
        Err(format!("the burst ran past {BURST_STEPS_MAX} steps"))
    }

    fn sample_held(&mut self) {
        for (index, body) in self.bodies.iter().enumerate() {
            if !coded_magic(body) {
                continue;
            }
            let call = CallId::try_from(index).unwrap_or(CallId::MAX);
            let held = self.router.held_encoded_bytes(call) as u64;
            let most = self.encoded_held_max.entry(index).or_default();
            *most = (*most).max(held);
        }
    }

    fn on_wake(&mut self, out: &mut Vec<Action>) -> Result<(), String> {
        if self.plan.abandon_early && !self.late.is_empty() && self.late_at_ms.is_none() {
            self.cancel_all(out);
            self.late_at_ms = Some(self.router.now_ms + IDLE_AGE_MS - 1);
            return Ok(());
        }
        if self
            .late_at_ms
            .is_some_and(|at_ms| at_ms > self.router.now_ms)
        {
            self.router.tick(out);
            return Ok(());
        }
        self.late_at_ms = None;
        if self.plan.abandon && !self.plan.abandon_early && !self.late.is_empty() {
            self.router.tick(out);
            self.settle(core::mem::take(out))?;
        }
        self.fetch_late(out);
        self.router.tick(out);
        Ok(())
    }

    fn arrived(&mut self, call: usize, len: u64) {
        let unread = self.unread.entry(call).or_default();
        *unread += len;
        let most = self.unread_max.entry(call).or_default();
        *most = (*most).max(*unread);
        if self.plan.slow.is_none_or(|slow| slow.call != call) {
            let batch = self.unreported.entry(call).or_default();
            *batch += len;
            if *batch >= READ_BATCH_BYTES {
                let id = CallId::try_from(call).unwrap_or(CallId::MAX);
                self.reads.push_back((id, core::mem::take(batch)));
            }
        }
    }

    fn read(&mut self, call: CallId, bytes: u64, out: &mut Vec<Action>) {
        let at = usize::try_from(call).unwrap_or(usize::MAX);
        if let Some(unread) = self.unread.get_mut(&at) {
            *unread = unread.saturating_sub(bytes);
        }
        self.router.read(call, bytes, out);
    }

    fn slow_due_ms(&self) -> Option<u64> {
        let slow = self.plan.slow?;
        let unread = self.unread.get(&slow.call).copied().unwrap_or(0);
        (unread > 0).then(|| self.slow_next_ms.max(self.router.now_ms))
    }

    fn read_slowly(&mut self, out: &mut Vec<Action>) {
        let (Some(slow), Some(due_ms)) = (self.plan.slow, self.slow_due_ms()) else {
            return;
        };
        if due_ms > self.router.now_ms {
            return;
        }
        let unread = self.unread.get(&slow.call).copied().unwrap_or(0);
        let bytes = slow.bytes.min(unread);
        self.digest
            .add(format!("read {} {bytes}", slow.call).as_bytes());
        self.slow_next_ms = self.router.now_ms + slow.every_ms;
        self.read(
            CallId::try_from(slow.call).unwrap_or(CallId::MAX),
            bytes,
            out,
        );
    }
}

impl World<'_> {
    fn judge_calls(&mut self, from: usize) -> Result<(), String> {
        for index in from..self.calls.len() {
            let call = self.calls[index];
            let id = CallId::try_from(index).unwrap_or(CallId::MAX);
            let server = self.plan.server(call.origin);
            let outcome = &self.outcomes[index];
            self.digest.add(format!("{index} {outcome:?}").as_bytes());
            if self.router.waits(id) {
                return Err(format!(
                    "call {index} {call:?} was left waiting for a handshake"
                ));
            }
            let request = &self.bodies[index];
            let coded_well = !coded_magic(request)
                || self
                    .heads
                    .get(&index)
                    .is_some_and(|coded| coded.sent && !coded.kept);
            let reset = magic(request) == Some(CODED_RESET_MAGIC) && self.chose_h2(index);
            let fine = match outcome {
                Outcome::Pending => server == Server::Mute && self.router.on_http1(id),
                Outcome::Cancelled => true,
                Outcome::Answered { status: 200, body } => {
                    !reset && coded_well && *body == answer_of(request)
                }
                Outcome::Answered { .. } => false,
                Outcome::Failed(FetchError::Reset(_)) if reset => true,
                Outcome::Failed(FetchError::Tls(_)) => self.impostor_calls.contains(&id),
                Outcome::Failed(error) => allowed(server, *error),
            };
            if !fine {
                return Err(format!(
                    "call {index} {call:?} to a {server:?} server ended with {outcome:?}"
                ));
            }
        }
        Ok(())
    }

    fn fetch_late(&mut self, out: &mut Vec<Action>) {
        let now_ms = self.router.now_ms;
        let quiet: BTreeSet<u32> = self
            .conns
            .iter()
            .filter(|(id, conn)| {
                now_ms.saturating_sub(conn.heard_ms) >= PING_QUIET_MS
                    && self
                        .peer
                        .negotiated(**id)
                        .is_some_and(|negotiated| negotiated.chose_h2)
            })
            .map(|(id, _)| *id)
            .collect();
        if !self.late.is_empty() {
            self.first_wave_conns = self.first_wave_conns.min(self.accepted());
        }
        if !self.late.is_empty() && self.plan.abandon {
            self.cancel_all(out);
        } else if !self.late.is_empty() {
            self.cancel_one(out);
        }
        for call in core::mem::take(&mut self.late) {
            let index = u32::try_from(self.calls.len()).unwrap_or(u32::MAX);
            self.quiet_at_late.push((index, quiet.clone()));
            self.fetch(call, out);
        }
    }

    fn chose_h2(&self, index: usize) -> bool {
        let tag = u32::try_from(index).unwrap_or(u32::MAX);
        self.conn_of(tag)
            .is_some_and(|id| self.peer.negotiated(id).is_some_and(|n| n.chose_h2))
    }

    fn judge_reads(&self) -> Result<(), String> {
        for (&call, &most) in &self.unread_max {
            let h2 = self.chose_h2(call);
            let decoded = self.heads.get(&call).is_some_and(|coded| coded.sent);
            let bound = match (decoded, h2) {
                (true, _) => DECODED_HELD_BYTES_MAX,
                (false, true) => H2_UNREAD_BYTES_MAX,
                (false, false) => HTTP1_UNREAD_BYTES_MAX,
            };
            if most > bound {
                return Err(format!(
                    "call {call} held {most} unread bytes, over {bound}"
                ));
            }
        }
        for (&call, &most) in &self.encoded_held_max {
            let bound = if self.chose_h2(call) {
                H2_ENCODED_HELD_BYTES_MAX
            } else {
                HTTP1_ENCODED_HELD_BYTES_MAX
            };
            if most > bound {
                return Err(format!(
                    "call {call} held {most} encoded bytes, over {bound}"
                ));
            }
        }
        let Some(slow) = self.plan.slow else {
            return Ok(());
        };
        let slow_tag = u32::try_from(slow.call).unwrap_or(u32::MAX);
        let (Some(conn), Some(&done_ms)) =
            (self.conn_of(slow_tag), self.finished_ms.get(&slow.call))
        else {
            return Ok(());
        };
        if !self.peer.negotiated(conn).is_some_and(|n| n.chose_h2) {
            return Ok(());
        }
        for body in self.peer.received(conn) {
            let Some(other) = tag(&body).filter(|other| *other != slow_tag) else {
                continue;
            };
            let other = usize::try_from(other).unwrap_or(usize::MAX);
            let later = self.finished_ms.get(&other).is_none_or(|at| *at > done_ms);
            let answered = matches!(self.outcomes.get(other), Some(Outcome::Answered { .. }));
            if later && answered {
                return Err(format!(
                    "call {other} on connection {conn} ended after the slow call {} it shared",
                    slow.call
                ));
            }
        }
        Ok(())
    }

    fn conn_of(&self, wanted: u32) -> Option<u32> {
        self.conns
            .keys()
            .chain(self.gone.keys())
            .copied()
            .find(|id| {
                self.peer
                    .received(*id)
                    .iter()
                    .any(|body| tag(body) == Some(wanted))
            })
    }

    fn judge_goodbye(&self, id: u32) -> Result<(), String> {
        let Some(conn) = self.conns.get(&id) else {
            return Ok(());
        };
        let honest = self.plan.server(conn.origin) == Server::Http2 && !conn.impostor;
        let chose_h2 = self
            .peer
            .negotiated(id)
            .is_some_and(|chosen| chosen.chose_h2);
        let settled = self.peer.received(id).iter().all(|body| {
            tag(body)
                .and_then(|index| self.outcomes.get(usize::try_from(index).ok()?))
                .is_some_and(|outcome| *outcome != Outcome::Pending)
        });
        if honest && chose_h2 && settled && !self.peer.said_goodbye(id) {
            return Err(format!(
                "connection {id} closed without GOAWAY and close_notify"
            ));
        }
        Ok(())
    }

    fn cancel_one(&mut self, out: &mut Vec<Action>) {
        let slow = self.plan.slow.map(|slow| slow.call);
        let pending: Vec<usize> = (0..self.outcomes.len())
            .filter(|index| self.outcomes[*index] == Outcome::Pending && slow != Some(*index))
            .collect();
        if pending.is_empty() {
            return;
        }
        let pick = usize::try_from(self.drbg.draw(pending.len() as u64)).unwrap_or(0);
        let index = pending[pick];
        self.outcomes[index] = Outcome::Cancelled;
        self.router
            .cancel(CallId::try_from(index).unwrap_or(CallId::MAX), out);
    }

    fn cancel_all(&mut self, out: &mut Vec<Action>) {
        for index in 0..self.outcomes.len() {
            if self.outcomes[index] == Outcome::Pending {
                self.outcomes[index] = Outcome::Cancelled;
                self.router
                    .cancel(CallId::try_from(index).unwrap_or(CallId::MAX), out);
            }
        }
    }

    fn judge_quiet(&self) -> Result<(), String> {
        for (index, quiet) in &self.quiet_at_late {
            for id in quiet {
                let rode = self
                    .peer
                    .received(*id)
                    .iter()
                    .any(|body| tag(body) == Some(*index));
                if rode {
                    return Err(format!(
                        "call {index} joined HTTP/2 connection {id}, quiet for {PING_QUIET_MS} ms"
                    ));
                }
            }
        }
        Ok(())
    }

    fn judge_sharing(&self) -> Result<(), String> {
        let mut processed: BTreeMap<u32, u32> = BTreeMap::new();
        let mut received: BTreeSet<u32> = BTreeSet::new();
        for (id, conn) in self.conns.iter().chain(&self.gone) {
            for body in self.peer.received(*id) {
                let index = tag(&body).ok_or("a request without its tag")?;
                received.insert(index);
                let call = self
                    .calls
                    .get(usize::try_from(index).unwrap_or(usize::MAX))
                    .ok_or("an unknown tag")?;
                if call.key != conn.key || call.origin != conn.origin {
                    return Err(format!(
                        "call {index} {call:?} rode connection {id} of key {} and origin {}",
                        conn.key, conn.origin
                    ));
                }
            }
            for body in self.peer.processed(*id) {
                let index = tag(&body).ok_or("a processed request without its tag")?;
                *processed.entry(index).or_default() += 1;
            }
        }
        if let Some((index, count)) = processed.iter().find(|(_, count)| **count > 1) {
            return Err(format!("the server processed call {index} {count} times"));
        }
        for (index, outcome) in self.outcomes.iter().enumerate() {
            let tag = u32::try_from(index).unwrap_or(u32::MAX);
            if let Outcome::Failed(error) = outcome
                && error.tor_kind().is_some()
                && received.contains(&tag)
            {
                return Err(format!(
                    "call {index} failed with {error:?}, which invites a resend, after the server read it"
                ));
            }
        }
        self.judge_first_wave()
    }

    fn judge_first_wave(&self) -> Result<(), String> {
        let wave = &self.plan.calls;
        let mut places: BTreeMap<(u64, u16), usize> = BTreeMap::new();
        for call in wave {
            *places.entry((call.key, call.origin)).or_default() += 1;
        }
        let first: Vec<(&u32, &Conn)> = self
            .conns
            .iter()
            .chain(&self.gone)
            .filter(|(id, _)| **id < self.first_wave_conns)
            .collect();
        for (&(key, origin), &count) in &places {
            let at_place: Vec<&(&u32, &Conn)> = first
                .iter()
                .filter(|(_, conn)| conn.key == key && conn.origin == origin)
                .collect();
            let chose_h2 = at_place.iter().any(|(id, _)| {
                self.peer
                    .negotiated(**id)
                    .is_some_and(|chosen| chosen.chose_h2)
            });
            if count == 1 && chose_h2 {
                return Err(format!(
                    "a lone call on key {key} to origin {origin} offered h2"
                ));
            }
            let honest = self.plan.server(origin) == Server::Http2
                && at_place.iter().all(|(_, conn)| !conn.impostor);
            let allowed = 1 + count.saturating_sub(1 + WAITERS_MAX);
            if honest && count > 1 && at_place.len() > allowed {
                return Err(format!(
                    "{count} calls on key {key} to origin {origin} opened {} connections",
                    at_place.len()
                ));
            }
        }
        Ok(())
    }

    fn judge_checks(&mut self) -> Result<(u32, u32), String> {
        let host = self.peer.host();
        let mut counts: BTreeMap<(u64, u16), u32> = BTreeMap::new();
        for conn in self.conns.values().chain(self.gone.values()) {
            counts.insert((conn.key, BASE_PORT + conn.origin), 0);
        }
        let checked = self.known.take_checked();
        let total = u32::try_from(checked.len()).unwrap_or(u32::MAX);
        for (key, name, port) in checked {
            let count = counts
                .get_mut(&(key, port))
                .filter(|_| name == host)
                .ok_or_else(|| {
                    format!("a check for {name}:{port} on key {key}, which no connection made")
                })?;
            *count += 1;
        }
        let evicts = counts.len() > KNOWN_CHAINS_MAX;
        let wrong = |count: u32| count == 0 || (count > 1 && !evicts);
        if let Some(((key, port), count)) = counts.iter().find(|(_, count)| wrong(**count)) {
            return Err(format!(
                "key {key} and port {port} checked the chain {count} times"
            ));
        }
        if total > self.handshakes {
            return Err(format!(
                "{total} chain checks for {} handshakes",
                self.handshakes
            ));
        }
        let h2 = self
            .conns
            .keys()
            .chain(self.gone.keys())
            .filter(|id| {
                self.peer
                    .negotiated(**id)
                    .is_some_and(|chosen| chosen.chose_h2)
            })
            .count();
        Ok((total, u32::try_from(h2).unwrap_or(u32::MAX)))
    }

    fn idle_bytes(&mut self) -> Result<(u32, u64, u32, u64), String> {
        let (wires, shared) = self.router.take_idle_wires();
        let ids: Vec<u32> = wires
            .iter()
            .map(|(stream, _)| stream.0)
            .chain(shared.iter().map(|(stream, _)| stream.0))
            .collect();
        let wire_bytes_max: u64 = wires
            .iter()
            .map(|(stream, _)| {
                let tls12 = self
                    .peer
                    .negotiated(stream.0)
                    .is_some_and(|chosen| chosen.tls12);
                if tls12 {
                    IDLE_WIRE_TLS12_BYTES_MAX
                } else {
                    IDLE_WIRE_BYTES_MAX
                }
            })
            .sum();
        let wire_count = u32::try_from(wires.len()).unwrap_or(u32::MAX);
        let shared_count = u32::try_from(shared.len()).unwrap_or(u32::MAX);
        let before = self.peer.heap_bytes();
        drop(wires);
        let between = self.peer.heap_bytes();
        drop(shared);
        let after = self.peer.heap_bytes();
        for id in ids {
            self.conns.remove(&id);
            self.peer.close(id);
        }
        let wire_bytes = before.saturating_sub(between);
        let shared_bytes = between.saturating_sub(after);
        if wire_count > 0 && wire_bytes > wire_bytes_max {
            return Err(format!(
                "{wire_count} idle connections held {wire_bytes} bytes, over {wire_bytes_max} in all"
            ));
        }
        if shared_count > 0 && shared_bytes > u64::from(shared_count) * IDLE_SHARED_BYTES_MAX {
            return Err(format!(
                "{shared_count} idle HTTP/2 connections held {shared_bytes} bytes, over {IDLE_SHARED_BYTES_MAX} each"
            ));
        }
        Ok((
            wire_count,
            wire_bytes.checked_div(u64::from(wire_count)).unwrap_or(0),
            shared_count,
            shared_bytes
                .checked_div(u64::from(shared_count))
                .unwrap_or(0),
        ))
    }

    fn close_open(&mut self) {
        let open: Vec<u32> = self.conns.keys().copied().collect();
        for id in open {
            if let Some(conn) = self.conns.remove(&id) {
                self.gone.insert(id, conn);
            }
            self.peer.close(id);
        }
    }
}

fn allowed(server: Server, error: FetchError) -> bool {
    let quiet = error.tor_kind().is_none();
    match server {
        Server::Http2
        | Server::Http1
        | Server::UntilClose
        | Server::UntilCut
        | Server::LengthThenClose => false,
        Server::Refuse | Server::GoAway => matches!(error, FetchError::Reset(_)),
        Server::Lose => quiet && error.code() == "network-error",
        Server::Mute => error == FetchError::Silent,
        Server::Flood => matches!(error, FetchError::Http2(_)),
    }
}

fn tag(body: &[u8]) -> Option<u32> {
    body.first_chunk::<4>()
        .map(|bytes| u32::from_be_bytes(*bytes))
}
