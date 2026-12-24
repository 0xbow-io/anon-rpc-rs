#![expect(
    clippy::indexing_slicing,
    clippy::missing_panics_doc,
    clippy::expect_used,
    reason = "the simulator indexes its own fixtures and stops on a broken fixture"
)]

pub mod burst;
pub mod canary;
mod fixture;
pub mod http;
pub mod stall;

use std::boxed::Box;
use std::collections::{BTreeMap, BTreeSet};
use std::string::{String, ToString};
use std::vec::Vec;

use anon_rpc_tor::rng::{Drbg, SEED_LEN};
use anon_rpc_tor::sim::{Refused, refused_targets};

use crate::client::{CBT_KEY, GUARDS_KEY};
use crate::driver::{Action, CACHE_KEY, Driver, Event, Handed, Source, StorageError, StreamId};
use crate::gateway::Gateway;
use crate::http::{FetchError, Request, Scheme};
use crate::provider;

pub use fixture::Fixture;

trait Draw {
    fn draw(&mut self, bound: u64) -> u64;
}

impl Draw for Drbg {
    fn draw(&mut self, bound: u64) -> u64 {
        self.below(bound)
            .expect("a simulator draw stays within the DRBG's retries")
    }
}

pub const EVENTS_MAX: u32 = 20_000;
pub const GATEWAYS_SIM_MAX: u8 = 4;
pub const CHUNK_LEN_MAX: usize = 1 << 17;
pub const DELAY_MS_MAX: u64 = 400;
pub const LAGGARD_MS_MAX: u64 = 60_000;
pub const USABLE_EVENTS_MAX: u32 = 2_000;
pub const WAVE_CALLS: u32 = 420;

const _: () = assert!(GATEWAYS_SIM_MAX as usize <= crate::gateway::GATEWAYS_MAX);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    Healthy,
    Demo,
    Slow,
    Laggard,
    Refuse,
    Silent,
    Status,
    NoBootstrap,
    BadMetadata,
    Truncate,
    ResetMidway,
    NoLength,
    WrongLength,
    CorruptConsensus,
    CorruptMicrodesc,
    NoConnect,
}

const FAULTS: [Fault; 16] = [
    Fault::Healthy,
    Fault::Demo,
    Fault::Slow,
    Fault::Laggard,
    Fault::Refuse,
    Fault::Silent,
    Fault::Status,
    Fault::NoBootstrap,
    Fault::BadMetadata,
    Fault::Truncate,
    Fault::ResetMidway,
    Fault::NoLength,
    Fault::WrongLength,
    Fault::CorruptConsensus,
    Fault::CorruptMicrodesc,
    Fault::NoConnect,
];

impl Fault {
    fn serves(self) -> bool {
        matches!(self, Self::Healthy | Self::Demo | Self::Slow)
    }

    fn serves_usable(self) -> bool {
        self.serves() || self == Self::CorruptMicrodesc
    }

    fn passes_metadata(self) -> bool {
        !matches!(
            self,
            Self::Refuse
                | Self::Silent
                | Self::Status
                | Self::BadMetadata
                | Self::ResetMidway
                | Self::NoConnect
        )
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cache {
    Absent,
    Intact,
    Corrupt,
    ReadFails,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Plan {
    pub gateways: Vec<Fault>,
    pub cache: Cache,
    pub store_fails: bool,
    pub stale: bool,
    pub local: Option<(Refused, Scheme)>,
}

impl Plan {
    pub fn draw(seed: u64) -> Self {
        let mut drbg = drbg(seed, b'p');
        let count = 1 + drbg.draw(u64::from(GATEWAYS_SIM_MAX));
        let gateways = (0..count)
            .map(|_| FAULTS[usize::try_from(drbg.draw(FAULTS.len() as u64)).unwrap_or(0)])
            .collect();
        let cache = [
            Cache::Absent,
            Cache::Intact,
            Cache::Corrupt,
            Cache::ReadFails,
        ][usize::try_from(drbg.draw(4)).unwrap_or(0)];
        Self {
            gateways,
            cache,
            store_fails: drbg.draw(4) == 0,
            stale: drbg.draw(4) == 0,
            local: local(seed),
        }
    }
}

pub const LOCAL_ONE_IN: u64 = 2;

fn local(seed: u64) -> Option<(Refused, Scheme)> {
    let mut drbg = drbg(seed, b'l');
    if drbg.draw(LOCAL_ONE_IN) != 0 {
        return None;
    }
    let count = refused_targets().count() as u64;
    let refused = refused_targets().nth(usize::try_from(drbg.draw(count)).unwrap_or(0))?;
    let scheme = [Scheme::Http, Scheme::Https][usize::try_from(drbg.draw(2)).unwrap_or(0)];
    Some((refused, scheme))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Pass { digest: u64 },
    Inconclusive { digest: u64 },
}

fn drbg(seed: u64, label: u8) -> Drbg {
    let mut bytes = [0u8; SEED_LEN];
    bytes[..8].copy_from_slice(&seed.to_le_bytes());
    bytes[8] = label;
    Drbg::new(&bytes)
}

struct Digest(u64);

impl Digest {
    const OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
    const PRIME: u64 = 0x0100_0000_01b3;

    fn add(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.0 ^= u64::from(byte);
            self.0 = self.0.wrapping_mul(Self::PRIME);
        }
    }
}

struct Stream {
    gateway: u8,
    tunnel: bool,
    request: Vec<u8>,
}

const CALL_EARLY: u32 = 0;
const CALL_USABLE: u32 = 1;
const CALL_WAVE: u32 = 2;
const CALL_LOCAL: u32 = CALL_WAVE + WAVE_CALLS;

struct World<'f> {
    plan: Plan,
    fixture: &'f Fixture,
    drbg: Drbg,
    clock_ms: u64,
    seq: u64,
    queue: BTreeMap<(u64, u64), Event>,
    timer_ms: Option<u64>,
    streams: BTreeMap<StreamId, Stream>,
    storage: BTreeMap<String, Vec<u8>>,
    used: Vec<u8>,
    outcome: Option<&'static str>,
    usable_events: u32,
    handed: Vec<Handed>,
    asked_metadata: BTreeSet<u8>,
    calls: BTreeMap<u32, Option<FetchError>>,
    local_ms: (Option<u64>, Option<u64>),
    tunnels: u32,
    digest: Digest,
    trace: bool,
}

pub fn judge(seed: u64, fixture: &Fixture) -> Result<Verdict, String> {
    judge_plan(seed, &Plan::draw(seed), fixture)
}

pub fn judge_plan(seed: u64, plan: &Plan, fixture: &Fixture) -> Result<Verdict, String> {
    let mut world = World::new(seed, plan.clone(), fixture);
    let mut driver = world.driver(seed);
    world
        .run(&mut driver)
        .map_err(|why| format!("seed {seed} {plan:?}: {why}"))?;
    world
        .check(&driver)
        .map_err(|why| format!("seed {seed} {plan:?}: {why}"))
}

impl<'f> World<'f> {
    fn new(seed: u64, plan: Plan, fixture: &'f Fixture) -> Self {
        let mut drbg = drbg(seed, b'w');
        let offset_ms = drbg.draw(3_600_000);
        let base_s = if plan.stale {
            fixture.valid_until_s + 3_600
        } else {
            fixture.valid_after_s
        };
        let mut storage = BTreeMap::new();
        match plan.cache {
            Cache::Intact | Cache::ReadFails => {
                storage.insert(CACHE_KEY.to_string(), fixture.archive.clone());
            }
            Cache::Corrupt => {
                storage.insert(CACHE_KEY.to_string(), fixture.corrupt_consensus.clone());
            }
            Cache::Absent => {}
        }
        Self {
            plan,
            fixture,
            drbg,
            clock_ms: base_s * 1_000 + offset_ms,
            seq: 0,
            queue: BTreeMap::new(),
            timer_ms: None,
            streams: BTreeMap::new(),
            storage,
            used: Vec::new(),
            outcome: None,
            usable_events: 0,
            handed: Vec::new(),
            asked_metadata: BTreeSet::new(),
            calls: BTreeMap::new(),
            local_ms: (None, None),
            tunnels: 0,
            digest: Digest(Digest::OFFSET),
            trace: std::env::var_os("SIM_TRACE").is_some(),
        }
    }

    fn driver(&mut self, seed: u64) -> Driver {
        let addresses: Vec<String> = (0..self.plan.gateways.len())
            .map(|index| format!("192.0.2.{index}:443:uEiSimGateway{index}"))
            .collect();
        let addresses: Vec<&str> = addresses.iter().map(String::as_str).collect();
        let gateways = Gateway::list(&addresses).expect("simulated gateways parse");
        let mut seed_bytes = [0u8; SEED_LEN];
        seed_bytes[..8].copy_from_slice(&seed.to_le_bytes());
        let driver = Driver::new(gateways, &provider::SIM, &seed_bytes, self.clock_ms);
        let delay_ms = self.drbg.draw(LAGGARD_MS_MAX);
        self.schedule(delay_ms, fetch(CALL_EARLY));
        driver
    }

    fn schedule(&mut self, delay_ms: u64, event: Event) {
        self.seq += 1;
        self.queue
            .insert((self.clock_ms + delay_ms, self.seq), event);
    }

    fn delay(&mut self) -> u64 {
        self.drbg.draw(DELAY_MS_MAX)
    }

    fn run(&mut self, driver: &mut Driver) -> Result<(), String> {
        self.drain(driver)?;
        for _ in 0..EVENTS_MAX {
            if driver.is_done() || self.usable_events >= USABLE_EVENTS_MAX {
                return Ok(());
            }
            if self.outcome == Some("usable") {
                self.usable_events += 1;
            }
            let next = self.queue.first_key_value().map(|(&(at_ms, _), _)| at_ms);
            let event = match (next, self.timer_ms) {
                (Some(at_ms), Some(timer_ms)) if timer_ms < at_ms => self.fire_timer(timer_ms),
                (None, Some(timer_ms)) => self.fire_timer(timer_ms),
                (Some(_), _) => {
                    let ((at_ms, _), event) = self.queue.pop_first().expect("a queued event");
                    self.clock_ms = self.clock_ms.max(at_ms);
                    event
                }
                (None, None) if driver.handed().is_some() => return Ok(()),
                (None, None) => return Err("the driver waits on nothing".to_string()),
            };
            self.record(&format!("{} {event:?}", self.clock_ms));
            driver.handle(self.clock_ms, event);
            self.drain(driver)?;
        }
        if driver.handed().is_some() {
            return Ok(());
        }
        Err(format!("the driver ran past {EVENTS_MAX} events"))
    }

    fn fire_timer(&mut self, timer_ms: u64) -> Event {
        self.timer_ms = None;
        self.clock_ms = self.clock_ms.max(timer_ms);
        Event::Tick
    }

    fn record(&mut self, line: &str) {
        let line: String = line.chars().take(160).collect();
        if self.trace {
            std::eprintln!("{line}");
        }
        self.digest.add(line.as_bytes());
    }
}

impl World<'_> {
    fn drain(&mut self, driver: &mut Driver) -> Result<(), String> {
        if driver.is_usable() && self.outcome != Some("usable") {
            self.outcome = Some("usable");
            self.schedule(0, fetch(CALL_USABLE));
            // Bound: WAVE_CALLS calls, the app's first wave.
            for call in CALL_WAVE..CALL_WAVE + WAVE_CALLS {
                self.schedule(0, fetch(call));
            }
            if let Some((refused, scheme)) = self.plan.local {
                self.local_ms.0 = Some(self.clock_ms);
                self.schedule(0, fetch_to(CALL_LOCAL, refused.host, refused.port, scheme));
            }
        }
        if let Some(handed) = driver.handed()
            && self.handed.last() != Some(&handed)
        {
            self.check_handover(handed)?;
            self.handed.push(handed);
        }
        for _ in 0..crate::driver::ACTIONS_MAX {
            let Some(action) = driver.poll() else {
                return Ok(());
            };
            let line = match &action {
                Action::Write { stream, bytes } => format!("write {stream} {}", bytes.len()),
                Action::Store { key, bytes } => format!("store {key} {}", bytes.len()),
                other => format!("{other:?}"),
            };
            self.record(&format!("{} > {line}", self.clock_ms));
            self.act(action)?;
        }
        Err("the driver queued more than its bound".to_string())
    }

    fn act(&mut self, action: Action) -> Result<(), String> {
        match action {
            Action::Open {
                stream,
                gateway,
                tunnel,
            } => self.open(stream, gateway, tunnel)?,
            Action::Write { stream, bytes } => {
                let tunnel = self.streams.get_mut(&stream).is_some_and(|open| {
                    open.request.extend_from_slice(&bytes);
                    open.tunnel
                });
                if tunnel {
                    self.tunnel(stream)?;
                }
            }
            Action::CloseWrite { stream } => self.respond(stream)?,
            Action::Close { stream } => {
                self.streams.remove(&stream);
                self.queue
                    .retain(|_, event| event_stream(event) != Some(stream));
            }
            Action::Load { key } => self.load(key),
            Action::Store { key, bytes } => self.store(key, bytes)?,
            Action::WakeAt { at_ms } => self.timer_ms = Some(at_ms),
            Action::Log { span, text, .. }
                if span == "boot" && text.starts_with("restart-wait") =>
            {
                return Err(format!(
                    "the browser client waited to restart ({text}) instead of handing back to the driver"
                ));
            }
            Action::Log { .. } => {}
            Action::Ready => {
                return Err(String::from(
                    "the worker signalled ready with no guard channel open: the gateway refuses every CONNECT",
                ));
            }
            Action::Failed { code, .. } => self.outcome = Some(code),
            Action::Respond { call, .. } | Action::Body { call, .. } | Action::Finish { call } => {
                return Err(format!(
                    "call {call} was answered with no route to answer it"
                ));
            }
            Action::CallFailed { call, error, .. } => {
                if call == CALL_LOCAL {
                    self.local_ms.1 = Some(self.clock_ms);
                }
                if self.calls.insert(call, Some(error)).is_some() {
                    return Err(format!("call {call} failed twice"));
                }
                if self.outcome != Some("usable") && error != FetchError::Unavailable {
                    return Err(format!("call {call} failed before usable with {error:?}"));
                }
            }
        }
        Ok(())
    }

    fn open(&mut self, stream: StreamId, gateway: u16, tunnel: bool) -> Result<(), String> {
        let index = u8::try_from(gateway).map_err(|_| "gateway index out of range")?;
        let fault = *self
            .plan
            .gateways
            .get(usize::from(index))
            .ok_or("the driver opened a gateway it was not given")?;
        if !tunnel && self.streams.values().any(|open| !open.tunnel) {
            return Err("the driver opened a second gateway stream at once".to_string());
        }
        if tunnel && !(fault.passes_metadata() && self.asked_metadata.contains(&index)) {
            return Err(format!("a tunnel through a {fault:?} gateway"));
        }
        if !tunnel {
            self.used.push(index);
        }
        let delay_ms = self.delay();
        if fault == Fault::Refuse {
            self.schedule(delay_ms, Event::OpenFailed { stream });
            return Ok(());
        }
        self.streams.insert(
            stream,
            Stream {
                gateway: index,
                tunnel,
                request: Vec::new(),
            },
        );
        self.schedule(delay_ms, Event::Opened { stream });
        Ok(())
    }

    fn load(&mut self, key: &'static str) {
        let result = match self.plan.cache {
            Cache::ReadFails if key == CACHE_KEY => Err(StorageError),
            _ => Ok(self.storage.get(key).cloned()),
        };
        let delay_ms = self.delay();
        self.schedule(
            delay_ms,
            Event::Loaded {
                key: key.to_string(),
                result,
            },
        );
    }

    fn store(&mut self, key: &'static str, bytes: Vec<u8>) -> Result<(), String> {
        if key == GUARDS_KEY || key == CBT_KEY {
            self.storage.insert(key.to_string(), bytes);
            let delay_ms = self.delay();
            self.schedule(
                delay_ms,
                Event::Stored {
                    key: key.to_string(),
                    result: Ok(()),
                },
            );
            return Ok(());
        }
        if key != CACHE_KEY {
            return Err(format!("the driver stored under {key}"));
        }
        if bytes != self.fixture.archive {
            return Err("the driver stored an archive no honest gateway served".to_string());
        }
        if self.outcome != Some("usable") {
            return Err("the driver stored an archive before the client was usable".to_string());
        }
        let result = if self.plan.store_fails {
            Err(StorageError)
        } else {
            self.storage.insert(key.to_string(), bytes);
            Ok(())
        };
        let delay_ms = self.delay();
        self.schedule(
            delay_ms,
            Event::Stored {
                key: key.to_string(),
                result,
            },
        );
        Ok(())
    }
}

fn event_stream(event: &Event) -> Option<StreamId> {
    match event {
        Event::Opened { stream }
        | Event::OpenFailed { stream }
        | Event::Received { stream, .. }
        | Event::Ended { stream }
        | Event::Reset { stream } => Some(*stream),
        _ => None,
    }
}

impl World<'_> {
    fn tunnel(&mut self, stream: StreamId) -> Result<(), String> {
        let Some(open) = self.streams.get(&stream) else {
            return Ok(());
        };
        let request = String::from_utf8_lossy(&open.request).to_string();
        if let Some(end) = request.find("\r\n\r\n")
            && end + 4 < request.len()
        {
            return Err("bytes were written into a tunnel the gateway refused".to_string());
        }
        if !request.ends_with("\r\n\r\n") {
            return Ok(());
        }
        let target = request
            .strip_prefix("CONNECT ")
            .and_then(|rest| rest.split_once(" HTTP/1.1\r\nHost: "))
            .and_then(|(target, rest)| (rest == format!("{target}\r\n\r\n")).then_some(target))
            .ok_or_else(|| format!("a malformed CONNECT: {request:?}"))?;
        let address: std::net::SocketAddr = target
            .parse()
            .map_err(|_| format!("a CONNECT to {target}"))?;
        if !self.fixture.addresses.contains(&address) {
            return Err(format!(
                "a CONNECT to {address}, which is neither a relay nor a fallback"
            ));
        }
        self.tunnels += 1;
        let delay_ms = self.delay();
        let refusal = b"HTTP/1.1 502 Bad Gateway\r\ncontent-length: 0\r\n\r\n".to_vec();
        self.schedule(
            delay_ms,
            Event::Received {
                stream,
                bytes: refusal,
            },
        );
        self.schedule(delay_ms + 1, Event::Ended { stream });
        Ok(())
    }

    fn respond(&mut self, stream: StreamId) -> Result<(), String> {
        let Some(open) = self.streams.get(&stream) else {
            return Ok(());
        };
        let fault = self.plan.gateways[usize::from(open.gateway)];
        let request = String::from_utf8_lossy(&open.request).to_string();
        let expected_host = format!("Host: uEiSimGateway{}\r\n", open.gateway);
        if !request.contains(&expected_host) || !request.ends_with("\r\n\r\n") {
            return Err(format!("a malformed request: {request:?}"));
        }
        let response = if request.starts_with("GET /metadata.json HTTP/1.1\r\n") {
            self.asked_metadata.insert(open.gateway);
            self.fixture.metadata(fault)
        } else if request.starts_with("GET /bootstrap.zip.zst HTTP/1.1\r\n") {
            if !self.asked_metadata.contains(&open.gateway) {
                return Err("the archive was asked for before the metadata".to_string());
            }
            if self.plan.cache == Cache::Intact && !self.plan.stale {
                return Err(
                    "the archive was fetched while a live stored directory was held".to_string(),
                );
            }
            self.fixture.archive_response(fault)
        } else {
            return Err(format!("an unknown request: {request:?}"));
        };
        if fault == Fault::Silent {
            return Ok(());
        }
        self.deliver(stream, fault, &response);
        Ok(())
    }

    fn deliver(&mut self, stream: StreamId, fault: Fault, response: &[u8]) {
        let cut = match fault {
            Fault::ResetMidway => response.len() / 2,
            _ => response.len(),
        };
        let mut at_ms = 0;
        let mut sent = 0;
        let pace_ms = match fault {
            Fault::Slow => DELAY_MS_MAX * 4,
            Fault::Laggard => self.drbg.draw(LAGGARD_MS_MAX),
            _ => DELAY_MS_MAX,
        };
        for _ in 0..response.len() {
            if sent >= cut {
                break;
            }
            let len = 1 + usize::try_from(self.drbg.draw(CHUNK_LEN_MAX as u64)).unwrap_or(0);
            let end = (sent + len).min(cut);
            at_ms += self.drbg.draw(pace_ms);
            let bytes = response[sent..end].to_vec();
            self.schedule(at_ms, Event::Received { stream, bytes });
            sent = end;
        }
        let last = if fault == Fault::ResetMidway {
            Event::Reset { stream }
        } else {
            Event::Ended { stream }
        };
        self.schedule(at_ms + 1, last);
    }
}

fn fetch(call: u32) -> Event {
    fetch_to(call, "echo.test", 80, Scheme::Http)
}

fn fetch_to(call: u32, host: &str, port: u16, scheme: Scheme) -> Event {
    let request = Request {
        method: "POST".to_string(),
        scheme,
        host: host.to_string(),
        port,
        authority: host.to_string(),
        target: "/".to_string(),
        headers: Vec::new(),
        body: br#"{"jsonrpc":"2.0","id":1,"method":"eth_chainId","params":[]}"#.to_vec(),
    };
    Event::Fetch {
        call,
        request: Ok(Box::new(request)),
        isolation: None,
    }
}

impl World<'_> {
    fn check_local(&self) -> Result<(), String> {
        let Some((refused, scheme)) = self.plan.local else {
            return Ok(());
        };
        if self.outcome != Some("usable") {
            return Ok(());
        }
        let wanted = if refused.host.is_empty() || refused.port == 0 {
            FetchError::BadHost
        } else {
            FetchError::Tor(refused.kind)
        };
        let got = self.calls.get(&CALL_LOCAL).copied().flatten();
        let (asked_ms, failed_ms) = self.local_ms;
        if got != Some(wanted) || asked_ms != failed_ms {
            return Err(format!(
                "a {scheme:?} call to local target {:?} port {} gave {got:?} at {failed_ms:?}, not {wanted:?} at {asked_ms:?}",
                refused.host, refused.port
            ));
        }
        Ok(())
    }

    fn fault_of(&self, source: Source) -> Fault {
        let count = self.plan.gateways.len();
        let index = match source {
            Source::Cache { gateway } => usize::from(gateway),
            Source::Gateway { first, tried } => usize::from(first + tried) % count,
        };
        self.plan.gateways[index]
    }

    fn check_handover(&self, handed: Handed) -> Result<(), String> {
        let fault = self.fault_of(handed.source);
        if !fault.passes_metadata() {
            return Err(format!("a hand-over through a {fault:?} gateway"));
        }
        let cache_ok =
            matches!(self.plan.cache, Cache::Intact | Cache::Corrupt) && !self.plan.stale;
        match handed.source {
            Source::Cache { .. } if !cache_ok => Err(format!(
                "a {:?} stored directory was handed over (stale {})",
                self.plan.cache, self.plan.stale
            )),
            Source::Gateway { .. }
                if !(fault.serves()
                    || matches!(
                        fault,
                        Fault::Laggard | Fault::CorruptConsensus | Fault::CorruptMicrodesc
                    )) =>
            {
                Err(format!(
                    "a directory from a {fault:?} gateway was handed over"
                ))
            }
            Source::Cache { .. } | Source::Gateway { .. } => Ok(()),
        }
    }

    fn check_usable(&self, handed: Handed) -> Result<(), String> {
        let fault = self.fault_of(handed.source);
        let honest = match handed.source {
            Source::Cache { .. } => self.plan.cache == Cache::Intact,
            Source::Gateway { .. } => fault.serves_usable() || fault == Fault::Laggard,
        };
        if !honest {
            return Err(format!(
                "the client became usable on {:?} from a {fault:?} gateway",
                handed.source
            ));
        }
        let summary = handed.summary;
        let archive_len = u32::try_from(self.fixture.archive.len()).unwrap_or(u32::MAX);
        let valid_until_s = i64::try_from(self.fixture.valid_until_s).unwrap_or(i64::MAX);
        if summary.archive_len != archive_len || summary.valid_until_s != valid_until_s {
            return Err(format!(
                "handed {summary:?}, expected {archive_len} bytes until {valid_until_s}"
            ));
        }
        Ok(())
    }

    fn check(&self, driver: &Driver) -> Result<Verdict, String> {
        let cache_live = self.plan.cache == Cache::Intact && !self.plan.stale;
        let gateways = &self.plan.gateways;
        let laggard = gateways.contains(&Fault::Laggard);
        let any_metadata = gateways
            .iter()
            .any(|fault| fault.passes_metadata() && *fault != Fault::Laggard);
        let any_serves = gateways.iter().any(|fault| fault.serves_usable());
        let expect_usable = (cache_live && any_metadata) || any_serves;
        let digest = self.digest.0;
        if let Some(Some(error)) = self.calls.get(&CALL_USABLE)
            && matches!(error, FetchError::Unavailable)
        {
            return Err("a call after usable failed as unavailable".to_string());
        }
        self.check_local()?;
        if let Some((call, _)) = self
            .calls
            .iter()
            .find(|(_, error)| **error == Some(FetchError::Busy))
        {
            return Err(format!(
                "call {call} of a {WAVE_CALLS}-call wave was refused as busy"
            ));
        }
        match (self.outcome, driver.handed()) {
            (Some("usable"), Some(handed)) => self.check_usable(handed)?,
            (Some("usable"), None) => return Err("usable with nothing handed over".to_string()),
            _ if laggard => return Ok(Verdict::Inconclusive { digest }),
            (Some("network-error"), _) if !expect_usable => {}
            (outcome, handed) => {
                return Err(format!(
                    "outcome {outcome:?} after {handed:?}, expected usable {expect_usable}"
                ));
            }
        }
        if self.outcome == Some("usable") && !expect_usable && !laggard {
            return Err("usable where no gateway could serve".to_string());
        }
        if laggard {
            return Ok(Verdict::Inconclusive { digest });
        }
        Ok(Verdict::Pass { digest })
    }
}
