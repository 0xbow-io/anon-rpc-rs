use std::collections::{BTreeMap, BTreeSet};
use std::format;
use std::string::{String, ToString};
use std::sync::Arc;
use std::vec::Vec;

use anon_rpc_tor::kind::Kind;
use anon_rpc_tor::rng::Drbg;
use tls_client::roots::Roots;

use super::{Digest, Draw, Verdict, drbg};
use crate::http::{Exchange, FetchError, HANDSHAKE_STALL_MS, Offer, Request, Scheme, Step};
use crate::provider;
use crate::wake::Wake;

pub const STALL_CALLS_MAX: u64 = 4;
pub const CLIENT_WAKES_MAX: u64 = 6;
pub const HORIZON_MS: u64 = 3 * HANDSHAKE_STALL_MS;
pub const STALL_EVENTS_MAX: usize = 512;

const LOST_KIND: Kind = Kind::CircuitCollapse;
const STALL_KIND: &str = "RemoteNetworkTimeout";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fate {
    Silent,
    Unanswered,
    Lost { after_ms: u64 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StallCall {
    pub start_ms: u64,
    pub connect_ms: u64,
    pub fate: Fate,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StallPlan {
    pub calls: Vec<StallCall>,
    pub client_wakes_ms: Vec<u64>,
}

impl StallPlan {
    pub fn draw(seed: u64) -> Self {
        let mut drbg = drbg(seed, b's');
        let count = 1 + drbg.draw(STALL_CALLS_MAX);
        let calls = (0..count).map(|_| draw_call(&mut drbg)).collect();
        let wakes = drbg.draw(CLIENT_WAKES_MAX + 1);
        let mut client_wakes_ms: Vec<u64> = (0..wakes).map(|_| 1 + drbg.draw(HORIZON_MS)).collect();
        client_wakes_ms.sort_unstable();
        client_wakes_ms.dedup();
        Self {
            calls,
            client_wakes_ms,
        }
    }
}

fn draw_call(drbg: &mut Drbg) -> StallCall {
    let start_ms = drbg.draw(HANDSHAKE_STALL_MS);
    let connect_ms = start_ms + drbg.draw(HANDSHAKE_STALL_MS / 3);
    let fate = match drbg.draw(3) {
        0 => Fate::Unanswered,
        1 => Fate::Lost {
            after_ms: drbg.draw(HANDSHAKE_STALL_MS),
        },
        _ => Fate::Silent,
    };
    StallCall {
        start_ms,
        connect_ms,
        fate,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Happening {
    Start(usize),
    Connect(usize),
    Lose(usize),
}

struct Client {
    pending_ms: Vec<u64>,
    told_ms: Option<u64>,
    served: Vec<(u64, u64)>,
}

impl Client {
    fn tick(&mut self, now_ms: u64, wake: &mut Wake) {
        let due = self.pending_ms.partition_point(|&at_ms| at_ms <= now_ms);
        for at_ms in self.pending_ms.drain(..due) {
            self.served.push((at_ms, now_ms));
        }
        if let Some(&next_ms) = self.pending_ms.first()
            && Some(next_ms) != self.told_ms
        {
            self.told_ms = Some(next_ms);
            wake.client(next_ms);
        }
    }
}

struct Run {
    exchanges: BTreeMap<usize, Exchange>,
    ended: BTreeMap<usize, (u64, FetchError)>,
    client: Client,
    wake: Wake,
    timer_ms: Option<u64>,
    ticked_ms: u64,
    digest: Digest,
}

pub fn judge_stall(seed: u64) -> Result<Verdict, String> {
    judge_stall_plan(seed, &StallPlan::draw(seed))
}

pub fn judge_stall_plan(seed: u64, plan: &StallPlan) -> Result<Verdict, String> {
    run(plan).map_err(|why| format!("stall seed {seed} {plan:?}: {why}"))
}

fn schedule(plan: &StallPlan) -> BTreeSet<(u64, Happening)> {
    let mut queue = BTreeSet::new();
    for (index, call) in plan.calls.iter().enumerate() {
        queue.insert((call.start_ms, Happening::Start(index)));
        if call.fate == Fate::Unanswered {
            continue;
        }
        queue.insert((call.connect_ms, Happening::Connect(index)));
        if let Fate::Lost { after_ms } = call.fate {
            queue.insert((call.connect_ms + after_ms, Happening::Lose(index)));
        }
    }
    queue
}

fn run(plan: &StallPlan) -> Result<Verdict, String> {
    let roots = crate::roots::load(crate::roots::ROOTS_FILE)
        .map_err(|error| format!("the roots are unreadable: {error:?}"))?
        .roots;
    let mut queue = schedule(plan);
    let mut run = Run {
        exchanges: BTreeMap::new(),
        ended: BTreeMap::new(),
        client: Client {
            pending_ms: plan.client_wakes_ms.clone(),
            told_ms: None,
            served: Vec::new(),
        },
        wake: Wake::default(),
        timer_ms: None,
        ticked_ms: 0,
        digest: Digest(Digest::OFFSET),
    };
    run.handle(0, None, &roots)?;
    for _ in 0..STALL_EVENTS_MAX {
        let next = queue.first().map(|&(at_ms, _)| at_ms);
        match (next, run.timer_ms) {
            (Some(at_ms), Some(timer_ms)) if timer_ms < at_ms => run.fire(timer_ms, &roots)?,
            (None, Some(timer_ms)) => run.fire(timer_ms, &roots)?,
            (Some(_), _) => {
                let (at_ms, happening) = queue.pop_first().ok_or("a queued event")?;
                run.handle(at_ms, Some(happening), &roots)?;
            }
            (None, None) => return run.check(plan),
        }
    }
    Err(format!("the run went past {STALL_EVENTS_MAX} events"))
}

impl Run {
    fn fire(&mut self, timer_ms: u64, roots: &Arc<Roots>) -> Result<(), String> {
        self.timer_ms = None;
        self.wake.fired();
        self.handle(timer_ms.max(self.ticked_ms), None, roots)
    }

    fn handle(
        &mut self,
        now_ms: u64,
        happening: Option<Happening>,
        roots: &Arc<Roots>,
    ) -> Result<(), String> {
        self.record(&format!("{now_ms} {happening:?}"));
        if now_ms > self.ticked_ms || happening.is_none() {
            self.ticked_ms = self.ticked_ms.max(now_ms);
            self.wake.ticked(self.ticked_ms);
            self.client.tick(self.ticked_ms, &mut self.wake);
        }
        let mut steps = Vec::new();
        let index = match happening {
            Some(Happening::Start(index)) => {
                let mut exchange = Exchange::new(
                    &request(),
                    &provider::SIM,
                    Some((
                        roots,
                        crate::known::KnownChains::unshared(0, "echo.test", 443),
                    )),
                    0,
                )
                .map_err(|error| format!("the exchange refused the request: {error:?}"))?;
                exchange.start(Offer::Http1, &mut steps);
                self.exchanges.insert(index, exchange);
                Some(index)
            }
            Some(Happening::Connect(index)) => self.on(index, |exchange, _| {
                exchange.connected(now_ms);
            }),
            Some(Happening::Lose(index)) => self.on(index, |exchange, steps| {
                exchange.closed(Some(LOST_KIND), steps);
            }),
            None => None,
        };
        if let Some(index) = index {
            self.take_steps(index, now_ms, &mut steps);
        }
        self.expire(now_ms);
        let stall_ms = self
            .exchanges
            .values()
            .filter_map(Exchange::stall_at_ms)
            .min();
        if let Some(at_ms) = self.wake.settle(stall_ms) {
            self.record(&format!("{now_ms} > wake at {at_ms}"));
            self.timer_ms = Some(at_ms);
        }
        Ok(())
    }

    fn on(
        &mut self,
        index: usize,
        act: impl FnOnce(&mut Exchange, &mut Vec<Step>),
    ) -> Option<usize> {
        let exchange = self.exchanges.get_mut(&index)?;
        let mut steps = Vec::new();
        act(exchange, &mut steps);
        let now_ms = self.ticked_ms;
        self.take_steps(index, now_ms, &mut steps);
        None
    }

    fn take_steps(&mut self, index: usize, now_ms: u64, steps: &mut Vec<Step>) {
        for step in steps.drain(..) {
            let line: String = format!("{now_ms} call {index} {step:?}")
                .chars()
                .take(160)
                .collect();
            self.record(&line);
            if let Step::Failed(error) = step {
                self.exchanges.remove(&index);
                self.ended.entry(index).or_insert((now_ms, error));
            }
        }
    }

    fn expire(&mut self, now_ms: u64) {
        let indexes: Vec<usize> = self.exchanges.keys().copied().collect();
        for index in indexes {
            let mut steps = Vec::new();
            if let Some(exchange) = self.exchanges.get_mut(&index) {
                exchange.expire(now_ms, &mut steps);
            }
            self.take_steps(index, now_ms, &mut steps);
        }
    }

    fn record(&mut self, line: &str) {
        if std::env::var_os("SIM_TRACE").is_some() {
            std::eprintln!("{line}");
        }
        self.digest.add(line.as_bytes());
    }
}

fn request() -> Request {
    Request {
        method: "POST".to_string(),
        scheme: Scheme::Https,
        host: "echo.test".to_string(),
        port: 443,
        authority: "echo.test".to_string(),
        target: "/".to_string(),
        headers: Vec::new(),
        body: b"{}".to_vec(),
    }
}

fn expected(call: &StallCall) -> Option<(u64, FetchError)> {
    let stall_ms = call.connect_ms + HANDSHAKE_STALL_MS;
    match call.fate {
        Fate::Unanswered => None,
        Fate::Lost { after_ms } if call.connect_ms + after_ms <= stall_ms => {
            Some((call.connect_ms + after_ms, FetchError::Lost(LOST_KIND)))
        }
        Fate::Silent | Fate::Lost { .. } => Some((stall_ms, FetchError::HandshakeTimeout)),
    }
}

impl Run {
    fn check(&self, plan: &StallPlan) -> Result<Verdict, String> {
        let error = FetchError::HandshakeTimeout;
        if error.code() != "timeout" || error.tor_kind() != Some(STALL_KIND) {
            return Err(format!(
                "a stalled handshake ends as {} with {:?}",
                error.code(),
                error.tor_kind()
            ));
        }
        for (index, call) in plan.calls.iter().enumerate() {
            let got = self.ended.get(&index).copied();
            let wanted = expected(call);
            if got != wanted {
                return Err(format!("call {index} ended {got:?}, expected {wanted:?}"));
            }
        }
        if let Some((at_ms, served_ms)) = self
            .client
            .served
            .iter()
            .find(|(at_ms, served_ms)| at_ms != served_ms)
        {
            return Err(format!(
                "the client asked to wake at {at_ms} and was woken at {served_ms}"
            ));
        }
        if !self.client.pending_ms.is_empty() {
            return Err(format!(
                "the client was never woken for {:?}",
                self.client.pending_ms
            ));
        }
        Ok(Verdict::Pass {
            digest: self.digest.0,
        })
    }
}
