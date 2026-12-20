#![expect(
    clippy::indexing_slicing,
    clippy::missing_panics_doc,
    clippy::expect_used,
    reason = "the simulator indexes its own fixtures and stops on a broken fixture"
)]

pub mod canary;
mod fixture;

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::string::{String, ToString};
use std::vec::Vec;

use anon_rpc_tor::rng::{Drbg, SEED_LEN};

use crate::client::{CBT_KEY, GUARDS_KEY};
use crate::driver::{Action, CACHE_KEY, Driver, Event, StorageError, StreamId};
use crate::gateway::Gateway;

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
pub const READY_EVENTS_MAX: u32 = 2_000;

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
}

const FAULTS: [Fault; 15] = [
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
];

impl Fault {
    fn serves(self) -> bool {
        matches!(
            self,
            Self::Healthy | Self::Demo | Self::Slow | Self::CorruptMicrodesc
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
        }
    }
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
    request: Vec<u8>,
}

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
    ready_events: u32,
    handed: bool,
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
            ready_events: 0,
            handed: false,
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
        Driver::new(gateways, &seed_bytes, self.clock_ms)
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
            if driver.is_done() || self.ready_events >= READY_EVENTS_MAX {
                return Ok(());
            }
            if self.outcome == Some("ready") {
                self.ready_events += 1;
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
        self.handed = driver.handed().is_some();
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
            Action::Open { stream, gateway } => self.open(stream, gateway)?,
            Action::Write { stream, bytes } => {
                if let Some(open) = self.streams.get_mut(&stream) {
                    open.request.extend_from_slice(&bytes);
                }
                if self.handed {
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
            Action::Log { .. } => {}
            Action::Ready => self.outcome = Some("ready"),
            Action::Failed { code, .. } => self.outcome = Some(code),
        }
        Ok(())
    }

    fn open(&mut self, stream: StreamId, gateway: u16) -> Result<(), String> {
        let index = u8::try_from(gateway).map_err(|_| "gateway index out of range")?;
        let fault = *self
            .plan
            .gateways
            .get(usize::from(index))
            .ok_or("the driver opened a gateway it was not given")?;
        if !self.handed && !self.streams.is_empty() {
            return Err("the driver opened a second stream at once".to_string());
        }
        if !self.handed {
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
        if bytes != self.fixture.archive && bytes != self.fixture.corrupt_microdesc {
            return Err("the driver stored an archive no honest gateway served".to_string());
        }
        crate::bootstrap::verify_archive(bytes.clone(), self.clock_ms / 1_000)
            .map_err(|error| format!("the driver stored a directory that fails: {error:?}"))?;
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
            self.fixture.metadata(fault)
        } else if request.starts_with("GET /bootstrap.zip.zst HTTP/1.1\r\n") {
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

impl World<'_> {
    fn expected(&self) -> (Option<Fault>, bool) {
        let cache_live = self.plan.cache == Cache::Intact && !self.plan.stale;
        if cache_live {
            return (None, false);
        }
        let last = self
            .used
            .last()
            .map(|&index| self.plan.gateways[usize::from(index)]);
        (last, self.plan.gateways.contains(&Fault::Laggard))
    }

    fn check(&self, driver: &Driver) -> Result<Verdict, String> {
        let cache_live = self.plan.cache == Cache::Intact && !self.plan.stale;
        if cache_live && !self.used.is_empty() {
            return Err("a live stored directory was refetched".to_string());
        }
        if !cache_live && self.plan.cache == Cache::Intact && self.used.is_empty() {
            return Err("a stale stored directory was used".to_string());
        }
        let (served, laggard) = self.expected();
        let any_serves = self.plan.gateways.iter().any(|fault| fault.serves());
        let handed = driver.handed();
        let should_hand = cache_live || any_serves;
        match (handed, should_hand) {
            (Some(summary), true) => self.check_summary(summary, served)?,
            (None, false) if self.outcome == Some("network-error") => {}
            (Some(_), false) if laggard => {}
            (None, true | false) | (Some(_), false) => {
                return Err(format!("handed {handed:?}, outcome {:?}", self.outcome));
            }
        }
        let digest = self.digest.0;
        if handed.is_some() && self.outcome != Some("ready") {
            if served == Some(Fault::CorruptMicrodesc) {
                return Ok(Verdict::Inconclusive { digest });
            }
            return Err(format!("handed over, then {:?}", self.outcome));
        }
        if laggard && !cache_live {
            return Ok(Verdict::Inconclusive { digest });
        }
        Ok(Verdict::Pass { digest })
    }

    fn check_summary(
        &self,
        summary: crate::bootstrap::Summary,
        served: Option<Fault>,
    ) -> Result<(), String> {
        if served.is_none() && self.plan.cache != Cache::Intact {
            return Err("a stored directory that fails verification was used".to_string());
        }
        if !served.is_none_or(Fault::serves) && served != Some(Fault::Laggard) {
            return Err(format!("a directory from a {served:?} gateway was used"));
        }
        let microdescs = match served {
            Some(Fault::CorruptMicrodesc) => self.fixture.microdescs - 1,
            _ => self.fixture.microdescs,
        };
        if summary.relays != self.fixture.relays || summary.microdescs != microdescs {
            let mut why = String::new();
            let _ = write!(
                why,
                "handed {summary:?}, expected {microdescs} microdescriptors"
            );
            return Err(why);
        }
        Ok(())
    }
}
