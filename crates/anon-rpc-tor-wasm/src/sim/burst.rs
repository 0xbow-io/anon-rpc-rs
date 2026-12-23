use std::collections::{BTreeMap, VecDeque};
use std::format;
use std::rc::Rc;
use std::string::{String, ToString};
use std::sync::Arc;
use std::vec::Vec;

use anon_rpc_tor::rng::Drbg;
use tls_client::roots::Roots;

use super::{Digest, Draw, Verdict, drbg};
use crate::client::IDLE_MAX;
use crate::http::{Exchange, FetchError, Request, Scheme, Step, Wire};
use crate::known::KnownChains;
use crate::provider;

pub const BURST_KEYS_MAX: u64 = 3;
pub const BURST_ORIGINS_MAX: u64 = 7;
pub const BURST_CALLS_MAX: u64 = 71;
pub const WARM_CALLS_MAX: u64 = 8;
pub const PIECE_BYTES_MAX: u64 = 4_096;
pub const IMPOSTOR_ONE_IN: u64 = 16;
pub const BURST_STEPS_MAX: usize = 1 << 20;
pub const BASE_PORT: u16 = 8_443;
pub const IDLE_WIRE_BYTES_MAX: u64 = 5_120;

pub trait Peer {
    fn roots(&self) -> Vec<Vec<u8>>;
    fn host(&self) -> String;
    fn now_s(&self) -> u64;
    fn accept(&mut self, conn: u32, impostor: bool);
    fn input(&mut self, conn: u32, bytes: &[u8]) -> Result<Vec<u8>, String>;
    fn close(&mut self, conn: u32);
    fn heap_bytes(&self) -> u64;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BurstCall {
    pub key: u64,
    pub origin: u16,
    pub impostor: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BurstPlan {
    pub calls: Vec<BurstCall>,
    pub warm: Vec<BurstCall>,
    pub piece_bytes_max: u64,
}

impl BurstPlan {
    pub fn draw(seed: u64) -> Self {
        let mut drbg = drbg(seed, b'b');
        let keys = 1 + drbg.draw(BURST_KEYS_MAX);
        let origins = 1 + drbg.draw(BURST_ORIGINS_MAX);
        let count = 1 + drbg.draw(BURST_CALLS_MAX);
        let calls = (0..count)
            .map(|_| draw_call(&mut drbg, keys, origins, true))
            .collect();
        let warm_count = drbg.draw(WARM_CALLS_MAX + 1);
        let warm = (0..warm_count)
            .map(|_| draw_call(&mut drbg, keys, origins, false))
            .collect();
        Self {
            calls,
            warm,
            piece_bytes_max: 1 + drbg.draw(PIECE_BYTES_MAX),
        }
    }
}

fn draw_call(drbg: &mut Drbg, keys: u64, origins: u64, impostors: bool) -> BurstCall {
    let key = drbg.draw(keys);
    let origin = u16::try_from(drbg.draw(origins)).unwrap_or(0);
    let impostor = impostors && drbg.draw(IMPOSTOR_ONE_IN) == 0;
    BurstCall {
        key,
        origin,
        impostor,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Burst {
    pub verdict: Verdict,
    pub handshakes: u32,
    pub checks: u32,
    pub idle_wires: u32,
    pub idle_wire_bytes: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Outcome {
    Pending,
    Answered { status: u16, body: Vec<u8> },
    Failed(FetchError),
}

struct Conn {
    call: usize,
    exchange: Option<Exchange>,
    down: VecDeque<u8>,
}

struct Idle {
    key: u64,
    origin: u16,
    conn: u32,
    wire: Wire,
}

struct World<'p> {
    peer: &'p mut dyn Peer,
    drbg: Drbg,
    roots: Arc<Roots>,
    known: Rc<KnownChains>,
    calls: Vec<BurstCall>,
    bodies: Vec<Vec<u8>>,
    outcomes: Vec<Outcome>,
    conns: BTreeMap<u32, Conn>,
    idle: Vec<Idle>,
    next_conn: u32,
    handshakes: u32,
    digest: Digest,
}

pub fn judge_burst(seed: u64, peer: &mut dyn Peer) -> Result<Burst, String> {
    judge_burst_plan(seed, &BurstPlan::draw(seed), peer)
}

pub fn judge_burst_plan(seed: u64, plan: &BurstPlan, peer: &mut dyn Peer) -> Result<Burst, String> {
    let mut world = World::new(seed, peer)?;
    let judged = world.run(plan).and_then(|()| world.judge_checks(plan));
    let held = world.idle_bytes();
    world.close_open();
    let checks = judged.map_err(|why| format!("seed {seed} {plan:?}: {why}"))?;
    let (idle_wires, idle_wire_bytes) =
        held.map_err(|why| format!("seed {seed} {plan:?}: {why}"))?;
    Ok(Burst {
        verdict: Verdict::Pass {
            digest: world.digest.0,
        },
        handshakes: world.handshakes,
        checks,
        idle_wires,
        idle_wire_bytes,
    })
}

impl<'p> World<'p> {
    fn new(seed: u64, peer: &'p mut dyn Peer) -> Result<Self, String> {
        let mut roots = Roots::new();
        for der in peer.roots() {
            roots
                .add(der)
                .map_err(|error| format!("the peer's root was refused: {error:?}"))?;
        }
        Ok(Self {
            peer,
            drbg: drbg(seed, b'B'),
            roots: Arc::new(roots),
            known: Rc::new(KnownChains::default()),
            calls: Vec::new(),
            bodies: Vec::new(),
            outcomes: Vec::new(),
            conns: BTreeMap::new(),
            idle: Vec::new(),
            next_conn: 0,
            handshakes: 0,
            digest: Digest(Digest::OFFSET),
        })
    }

    fn run(&mut self, plan: &BurstPlan) -> Result<(), String> {
        for call in &plan.calls {
            self.open(*call)?;
        }
        self.pump(plan.piece_bytes_max)?;
        self.judge_calls(0)?;
        let handshakes = self.handshakes;
        let first_warm = self.calls.len();
        for call in &plan.warm {
            self.open(*call)?;
        }
        self.pump(plan.piece_bytes_max)?;
        self.judge_calls(first_warm)?;
        let resumed = plan
            .warm
            .len()
            .saturating_sub(usize::try_from(self.handshakes - handshakes).unwrap_or(0));
        self.digest.add(format!("resumed {resumed}").as_bytes());
        Ok(())
    }
}

impl World<'_> {
    fn request(&mut self, call: BurstCall) -> Request {
        let host = self.peer.host();
        let port = BASE_PORT + call.origin;
        let len = usize::try_from(self.drbg.draw(256)).unwrap_or(0);
        let body: Vec<u8> = (0..len)
            .map(|_| u8::try_from(self.drbg.draw(256)).unwrap_or(0))
            .collect();
        Request {
            method: "POST".to_string(),
            scheme: Scheme::Https,
            authority: format!("{host}:{port}"),
            host,
            port,
            target: "/".to_string(),
            headers: Vec::new(),
            body,
        }
    }

    fn open(&mut self, call: BurstCall) -> Result<(), String> {
        let index = self.calls.len();
        let request = self.request(call);
        self.calls.push(call);
        self.bodies.push(request.body.clone());
        self.outcomes.push(Outcome::Pending);
        let reused = self
            .idle
            .iter()
            .position(|idle| idle.key == call.key && idle.origin == call.origin)
            .map(|at| self.idle.swap_remove(at));
        let (conn, exchange) = match reused {
            Some(idle) => (idle.conn, Exchange::resume(idle.wire, &request)),
            None => (self.accept(call), self.fresh(call, &request)),
        };
        let mut exchange = exchange.map_err(|error| format!("call {index} refused: {error:?}"))?;
        let mut steps = Vec::new();
        exchange.start(&mut steps);
        exchange.connected(0);
        self.conns.insert(
            conn,
            Conn {
                call: index,
                exchange: Some(exchange),
                down: VecDeque::new(),
            },
        );
        self.apply(conn, steps)
    }

    fn accept(&mut self, call: BurstCall) -> u32 {
        let conn = self.next_conn;
        self.next_conn += 1;
        self.handshakes += 1;
        self.peer.accept(conn, call.impostor);
        conn
    }

    fn fresh(&self, call: BurstCall, request: &Request) -> Result<Exchange, FetchError> {
        let memo = KnownChains::memo(&self.known, call.key, &request.host, request.port);
        let wall_s = self.peer.now_s();
        Exchange::new(request, &provider::SIM, Some((&self.roots, memo)), wall_s)
    }
}

impl World<'_> {
    fn pump(&mut self, piece_bytes_max: u64) -> Result<(), String> {
        // Bound: each step moves at least one octet the peer wrote, and the peer writes a bounded handshake and answer per call.
        for _ in 0..BURST_STEPS_MAX {
            let waiting: Vec<u32> = self
                .conns
                .iter()
                .filter(|(_, conn)| !conn.down.is_empty())
                .map(|(id, _)| *id)
                .collect();
            if waiting.is_empty() {
                return Ok(());
            }
            let pick = usize::try_from(self.drbg.draw(waiting.len() as u64)).unwrap_or(0);
            let conn = waiting[pick];
            let len = usize::try_from(1 + self.drbg.draw(piece_bytes_max)).unwrap_or(1);
            self.deliver(conn, len)?;
        }
        Err(format!("the burst ran past {BURST_STEPS_MAX} steps"))
    }

    fn deliver(&mut self, id: u32, len: usize) -> Result<(), String> {
        let Some(conn) = self.conns.get_mut(&id) else {
            return Ok(());
        };
        let take = len.min(conn.down.len());
        let piece: Vec<u8> = conn.down.drain(..take).collect();
        let mut steps = Vec::new();
        if let Some(exchange) = conn.exchange.as_mut() {
            exchange.receive(&piece, &mut steps);
        }
        self.digest.add(format!("{id} {take}").as_bytes());
        self.apply(id, steps)
    }

    fn apply(&mut self, id: u32, steps: Vec<Step>) -> Result<(), String> {
        for step in steps {
            let Some(conn) = self.conns.get_mut(&id) else {
                return Ok(());
            };
            let call = conn.call;
            match step {
                Step::Write(bytes) => {
                    let answer = self.peer.input(id, &bytes)?;
                    if let Some(conn) = self.conns.get_mut(&id) {
                        conn.down.extend(answer);
                    }
                }
                Step::Secured => {}
                Step::Head { status, .. } => {
                    self.outcomes[call] = Outcome::Answered {
                        status,
                        body: Vec::new(),
                    };
                }
                Step::Body(bytes) => {
                    if let Outcome::Answered { body, .. } = &mut self.outcomes[call] {
                        body.extend_from_slice(&bytes);
                    }
                }
                Step::Done => return self.finish(id),
                Step::Failed(error) => {
                    self.outcomes[call] = Outcome::Failed(error);
                    self.conns.remove(&id);
                    self.peer.close(id);
                    return Ok(());
                }
            }
        }
        Ok(())
    }

    fn finish(&mut self, id: u32) -> Result<(), String> {
        let conn = self
            .conns
            .remove(&id)
            .ok_or("a finished call had no connection")?;
        let call = self.calls[conn.call];
        let wire = conn.exchange.and_then(Exchange::into_idle);
        match wire {
            Some(wire) if self.idle.len() < IDLE_MAX => self.idle.push(Idle {
                key: call.key,
                origin: call.origin,
                conn: id,
                wire,
            }),
            _ => self.peer.close(id),
        }
        Ok(())
    }
}

impl World<'_> {
    fn judge_calls(&mut self, from: usize) -> Result<(), String> {
        for index in from..self.calls.len() {
            let call = self.calls[index];
            let outcome = &self.outcomes[index];
            self.digest.add(format!("{index} {outcome:?}").as_bytes());
            match outcome {
                Outcome::Failed(FetchError::Tls(_)) if call.impostor => {}
                Outcome::Answered { status: 200, body }
                    if !call.impostor && *body == self.bodies[index] => {}
                other => {
                    return Err(format!("call {index} {call:?} ended with {other:?}"));
                }
            }
        }
        Ok(())
    }

    fn judge_checks(&mut self, plan: &BurstPlan) -> Result<u32, String> {
        let host = self.peer.host();
        let mut counts: BTreeMap<(u64, u16), u32> = BTreeMap::new();
        for call in plan.calls.iter().chain(&plan.warm) {
            counts.insert((call.key, BASE_PORT + call.origin), 0);
        }
        let checked = self.known.take_checked();
        let total = u32::try_from(checked.len()).unwrap_or(u32::MAX);
        for (key, name, port) in checked {
            let count = counts
                .get_mut(&(key, port))
                .filter(|_| name == host)
                .ok_or_else(|| {
                    format!("a check for {name}:{port} on key {key}, which no call asked for")
                })?;
            *count += 1;
        }
        let evicts = counts.len() > crate::known::KNOWN_CHAINS_MAX;
        let wrong = |count: u32| count == 0 || (count > 1 && !evicts);
        if let Some(((key, port), count)) = counts.iter().find(|(_, count)| wrong(**count)) {
            return Err(format!(
                "key {key} and port {port} checked the chain {count} times in a burst"
            ));
        }
        if total > self.handshakes {
            return Err(format!(
                "{total} chain checks for {} handshakes",
                self.handshakes
            ));
        }
        Ok(total)
    }

    fn idle_bytes(&mut self) -> Result<(u32, u64), String> {
        let wires = core::mem::take(&mut self.idle);
        let count = u32::try_from(wires.len()).unwrap_or(u32::MAX);
        let ids: Vec<u32> = wires.iter().map(|idle| idle.conn).collect();
        let before = self.peer.heap_bytes();
        drop(wires);
        let after = self.peer.heap_bytes();
        for id in ids {
            self.peer.close(id);
        }
        let held = before.saturating_sub(after);
        if count > 0 && held > u64::from(count) * IDLE_WIRE_BYTES_MAX {
            return Err(format!(
                "{count} idle connections held {held} bytes, over {IDLE_WIRE_BYTES_MAX} each"
            ));
        }
        Ok((count, held.checked_div(u64::from(count)).unwrap_or(0)))
    }

    fn close_open(&mut self) {
        let open: Vec<u32> = self.conns.keys().copied().collect();
        self.conns.clear();
        for id in open {
            self.peer.close(id);
        }
    }
}
