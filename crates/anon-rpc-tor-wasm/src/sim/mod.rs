#![expect(
    clippy::indexing_slicing,
    clippy::missing_panics_doc,
    clippy::expect_used,
    reason = "the simulator indexes its own fixtures and stops on a broken fixture"
)]

pub mod boot;
pub mod burst;
pub mod canary;
pub mod cut;
mod fixture;
pub mod hold;
pub mod http;
pub mod keys;
pub mod stall;
mod store;

use std::boxed::Box;
use std::collections::{BTreeMap, BTreeSet};
use std::string::{String, ToString};
use std::vec::Vec;

use anon_rpc_tor::rng::{Drbg, SEED_LEN};
use anon_rpc_tor::sim::{Refused, refused_targets};

use anon_rpc_tor::client::{Key, Output};

use crate::client::{CBT_KEY, GUARDS_KEY};
use crate::dirstore::{self, CERTS_KEY, CONSENSUS_KEY, MD_KEYS, NO_SEGMENT, SEGMENT_HEADER_LEN};
use crate::dirwrite::FULL_KEY;
use crate::driver::{Action, CACHE_KEY, Driver, Event, Handed, Source, StorageError, StreamId};
use crate::gateway::Gateway;
use crate::http::{FetchError, Request, Scheme};
use crate::provider;

pub use fixture::Fixture;
use store::Store;
pub use store::{HOSTILES, Hostile};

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
pub const DEAD_ROUNDS: u64 = 2;
pub const DEAD_REPORT_SLACK_MS: u64 = 20_000;
pub const LAGGARD_MS_MAX: u64 = 60_000;
const LAG_MARGIN_MS: u64 = DELAY_MS_MAX * 8;
pub const USABLE_EVENTS_MAX: u32 = 2_000;
pub const WAVE_CALLS: u32 = 420;
pub const CLIENT_WRITES_MAX: u64 = 17;
pub const CLIENT_GAP_MS_MAX: u64 = 8_000;
pub const MD_RUN_MAX: u64 = 24;
pub const QUOTA_BYTES_MAX: u64 = 16 << 20;
pub const TOLERANCE_S: u64 = 3 * 86_400;
pub const QUOTA_BESIDE_SCALE: u64 = 1 << 20;
pub const HANG_AT_MAX: u64 = 12;

const READ_KEYS: [&str; 11] = [
    CONSENSUS_KEY,
    CERTS_KEY,
    MD_KEYS[0],
    MD_KEYS[1],
    MD_KEYS[2],
    MD_KEYS[3],
    MD_KEYS[4],
    MD_KEYS[5],
    MD_KEYS[6],
    MD_KEYS[7],
    CACHE_KEY,
];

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

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Route {
    Metadata,
    Archive,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cache {
    Absent,
    Intact,
    Corrupt,
    ReadFails,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Window {
    BeforeFresh,
    Refresh,
    Expired,
    PastTolerance,
}

const WINDOWS: [Window; 4] = [
    Window::BeforeFresh,
    Window::Refresh,
    Window::Expired,
    Window::PastTolerance,
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Next {
    pub window: Window,
    pub close_at: Option<u32>,
    pub lands: bool,
    pub tab_at: Option<u32>,
    pub hostile: Option<Hostile>,
    pub client_writes: u64,
    pub read_fails: Option<u8>,
    pub hang_at: Option<u32>,
    pub old_archive: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Plan {
    pub gateways: Vec<Fault>,
    pub cache: Cache,
    pub store_fails: bool,
    pub stale: bool,
    pub quota_bytes: Option<usize>,
    pub next: Option<Next>,
    pub removes_fail: bool,
    pub quota_beside: Option<u64>,
    pub local: Option<(Refused, Scheme)>,
    pub drops: Option<Drops>,
    pub quota_slack: Option<u64>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Loss {
    Refuse,
    Reset,
    Cut,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Drops {
    pub gateway: u8,
    pub metadata: bool,
    pub archive: bool,
    pub how: Loss,
}

pub const DROPS_ONE_IN: u64 = 3;

fn drops(seed: u64, gateways: &[Fault]) -> Option<Drops> {
    let mut drbg = drbg(seed, b'g');
    if drbg.draw(DROPS_ONE_IN) != 0 {
        return None;
    }
    let gateway = u8::try_from(drbg.draw(gateways.len() as u64)).ok()?;
    let routes = drbg.draw(3);
    let how = [Loss::Refuse, Loss::Reset, Loss::Cut][usize::try_from(drbg.draw(3)).unwrap_or(0)];
    let quick = gateways.iter().enumerate().all(|(index, fault)| {
        index == usize::from(gateway)
            || matches!(
                fault,
                Fault::Refuse
                    | Fault::Status
                    | Fault::BadMetadata
                    | Fault::NoBootstrap
                    | Fault::NoConnect
                    | Fault::ResetMidway
            )
    });
    let serving = matches!(
        gateways.get(usize::from(gateway)),
        Some(Fault::Healthy | Fault::Demo)
    );
    (serving && quick).then_some(Drops {
        gateway,
        metadata: routes != 1,
        archive: routes != 0,
        how,
    })
}

pub const QUOTA_SLACK_ONE_IN: u64 = 8;
pub const QUOTA_SLACK_MAX: u64 = 16 * 1024;

fn quota_slack(seed: u64) -> Option<u64> {
    let mut drbg = drbg(seed, b'q');
    (drbg.draw(QUOTA_SLACK_ONE_IN) == 0).then(|| drbg.draw(QUOTA_SLACK_MAX))
}

fn state_store(action: &Action) -> bool {
    matches!(action, Action::Store { key, .. } if *key == GUARDS_KEY || *key == CBT_KEY)
}

const EARLY_ONE_IN: u64 = 4;
const LATE_EARLY_ONE_IN: u64 = 16;
const EARLY_MS_MAX: u64 = 2_000;

fn early_ms(drbg: &mut Drbg) -> u64 {
    if drbg.draw(LATE_EARLY_ONE_IN) == 0 {
        1 + drbg.draw(EARLY_MS_MAX)
    } else {
        u64::from(drbg.draw(EARLY_ONE_IN) == 0)
    }
}

fn maybe(drbg: &mut Drbg, one_in: u64, bound: u64) -> Option<u64> {
    (drbg.draw(one_in) == 0).then(|| drbg.draw(bound))
}

impl Next {
    fn draw(drbg: &mut Drbg) -> Self {
        Self {
            window: WINDOWS[usize::try_from(drbg.draw(WINDOWS.len() as u64)).unwrap_or(0)],
            close_at: maybe(drbg, 4, 12).and_then(|at| u32::try_from(at).ok()),
            lands: drbg.draw(2) == 0,
            tab_at: maybe(drbg, 4, 8).and_then(|at| u32::try_from(at).ok()),
            hostile: (drbg.draw(4) == 0)
                .then(|| HOSTILES[usize::try_from(drbg.draw(HOSTILES.len() as u64)).unwrap_or(0)]),
            client_writes: drbg.draw(CLIENT_WRITES_MAX),
            read_fails: maybe(drbg, 4, READ_KEYS.len() as u64)
                .and_then(|index| u8::try_from(index).ok()),
            hang_at: maybe(drbg, 4, HANG_AT_MAX).and_then(|at| u32::try_from(at).ok()),
            old_archive: drbg.draw(8) == 0,
        }
    }
}

impl Plan {
    pub fn draw(seed: u64) -> Self {
        let mut drbg = drbg(seed, b'p');
        let count = 1 + drbg.draw(u64::from(GATEWAYS_SIM_MAX));
        let gateways: Vec<Fault> = (0..count)
            .map(|_| FAULTS[usize::try_from(drbg.draw(FAULTS.len() as u64)).unwrap_or(0)])
            .collect();
        let cache = [
            Cache::Absent,
            Cache::Intact,
            Cache::Corrupt,
            Cache::ReadFails,
        ][usize::try_from(drbg.draw(4)).unwrap_or(0)];
        let store_fails = drbg.draw(4) == 0;
        let stale = drbg.draw(4) == 0;
        let quota_bytes =
            maybe(&mut drbg, 4, QUOTA_BYTES_MAX).and_then(|bytes| usize::try_from(bytes).ok());
        let next = (drbg.draw(4) != 0).then(|| Next::draw(&mut drbg));
        let removes_fail = drbg.draw(4) == 0;
        let quota_beside = maybe(&mut drbg, 4, QUOTA_BESIDE_SCALE);
        let drops = drops(seed, &gateways);
        Self {
            gateways,
            cache,
            store_fails,
            stale,
            quota_bytes,
            next,
            removes_fail,
            quota_beside,
            local: local(seed),
            drops,
            quota_slack: quota_slack(seed),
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
const SECOND_PAGE: u64 = 0x5ec0_9d00;

enum Step {
    Event(Event),
    Client,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Held {
    Nothing,
    Good,
    Spoiled,
    Bad,
}

#[derive(Clone, Debug)]
struct Page {
    held: Held,
    window_ok: bool,
    legacy_at_start: bool,
    mark_fits: bool,
    documents_at_start: Option<store::Oracle>,
    documents_len: Option<usize>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ClientMd {
    Idle,
    Append(u64),
    Whole(u64),
}

#[derive(Clone, Copy, Debug, Default)]
struct Marks {
    closed: bool,
    client_fired: bool,
    consensus_landed: bool,
    archive: Archive,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum Archive {
    #[default]
    Untouched,
    Removed,
}

struct World<'f> {
    plan: Plan,
    fixture: &'f Fixture,
    drbg: Drbg,
    clock_ms: u64,
    seq: u64,
    queue: BTreeMap<(u64, u64), Step>,
    timer_ms: Option<u64>,
    early: Drbg,
    early_ms: u64,
    streams: BTreeMap<StreamId, Stream>,
    store: Store,
    used: Vec<u8>,
    outcome: Option<&'static str>,
    usable_events: u32,
    handed: Vec<Handed>,
    asked_metadata: BTreeSet<u8>,
    lag_in_time: BTreeSet<(u8, Route)>,
    lag_unsure: bool,
    calls: BTreeMap<u32, Option<FetchError>>,
    local_ms: (Option<u64>, Option<u64>),
    tunnels: u32,
    digest: Digest,
    trace: bool,
    page: Page,
    second: bool,
    writes_issued: u32,
    client_steps: u64,
    marks: Marks,
    client_len: Option<u64>,
    client_md: ClientMd,
    client_keys: BTreeSet<&'static str>,
    client_pending: BTreeSet<&'static str>,
    outstanding: BTreeSet<&'static str>,
    early_writes: Vec<&'static str>,
    dropped: BTreeSet<Route>,
    archive_asks: Vec<u8>,
    gateway_ms: (Option<u64>, Option<u64>),
    state_bytes_max: usize,
}

pub fn judge(seed: u64, fixture: &Fixture) -> Result<Verdict, String> {
    judge_plan(seed, &Plan::draw(seed), fixture)
}

pub fn judge_plan(seed: u64, plan: &Plan, fixture: &Fixture) -> Result<Verdict, String> {
    let fail = |why: String| format!("seed {seed} {plan:?}: {why}");
    let mut world = World::new(seed, plan.clone(), fixture);
    let mut driver = world.driver(seed);
    world.run(&mut driver).map_err(fail)?;
    let first = if world.marks.closed {
        None
    } else {
        Some(world.check(&driver).map_err(fail)?)
    };
    let Some(next) = plan.next.clone() else {
        return first.ok_or_else(|| fail(String::from("a page closed with no next page")));
    };
    let base_holds = world.base_holds(&driver);
    drop(driver);
    let mut world = world.next_page(&next, base_holds).map_err(fail)?;
    let mut driver = world.driver(seed ^ SECOND_PAGE);
    world.run(&mut driver).map_err(fail)?;
    let second = world
        .check(&driver)
        .map_err(|why| fail(format!("second page: {why}")))?;
    let inconclusive =
        |verdict: Option<Verdict>| matches!(verdict, Some(Verdict::Inconclusive { .. }));
    let digest = world.digest.0;
    if inconclusive(first) || inconclusive(Some(second)) {
        return Ok(Verdict::Inconclusive { digest });
    }
    Ok(Verdict::Pass { digest })
}

impl<'f> World<'f> {
    fn new(seed: u64, plan: Plan, fixture: &'f Fixture) -> Self {
        let early = drbg(seed, b'e');
        let mut drbg = drbg(seed, b'w');
        let offset_ms = drbg.draw(3_600_000);
        let base_s = if plan.stale {
            fixture.valid_until_s + 3_600
        } else {
            fixture.valid_after_s
        };
        let store = first_store(&plan, fixture);
        let held = match plan.cache {
            Cache::Intact => Held::Good,
            Cache::Corrupt => Held::Bad,
            Cache::Absent | Cache::ReadFails => Held::Nothing,
        };
        let page = Page {
            held,
            window_ok: true,
            legacy_at_start: store.holds_legacy(),
            mark_fits: true,
            documents_at_start: None,
            documents_len: None,
        };
        let client_steps = plan.next.as_ref().map_or(0, |next| next.client_writes);
        Self {
            plan,
            fixture,
            drbg,
            clock_ms: base_s * 1_000 + offset_ms,
            seq: 0,
            queue: BTreeMap::new(),
            timer_ms: None,
            early,
            early_ms: 0,
            streams: BTreeMap::new(),
            store,
            used: Vec::new(),
            outcome: None,
            usable_events: 0,
            handed: Vec::new(),
            asked_metadata: BTreeSet::new(),
            lag_in_time: BTreeSet::new(),
            lag_unsure: false,
            calls: BTreeMap::new(),
            local_ms: (None, None),
            tunnels: 0,
            digest: Digest(Digest::OFFSET),
            trace: std::env::var_os("SIM_TRACE").is_some(),
            page,
            second: false,
            writes_issued: 0,
            client_steps,
            marks: Marks::default(),
            client_len: None,
            client_md: ClientMd::Idle,
            client_keys: BTreeSet::new(),
            client_pending: BTreeSet::new(),
            outstanding: BTreeSet::new(),
            early_writes: Vec::new(),
            dropped: BTreeSet::new(),
            archive_asks: Vec::new(),
            gateway_ms: (None, None),
            state_bytes_max: 0,
        }
    }

    fn base_holds(&self, driver: &Driver) -> bool {
        let archive_live = self.page.held == Held::Good && !self.plan.stale;
        let from_gateway = driver.handed().is_some_and(|handed| {
            matches!(handed.source, Source::Gateway { .. }) && self.fault_of(handed.source).serves()
        });
        let fits = self
            .store
            .quota_bytes
            .is_none_or(|quota| quota >= self.fixture.archive.len() + self.state_bytes_max);
        let stored = !self.plan.store_fails && !self.plan.removes_fail && fits;
        let settled = !self.marks.closed && self.storage_settled();
        archive_live || (self.outcome == Some("usable") && from_gateway && stored && settled)
    }

    fn next_page(self, next: &Next, base_holds: bool) -> Result<Self, String> {
        let archive = self.store.values.get(CACHE_KEY) == Some(&self.fixture.archive);
        let complete = self.store.values.contains_key(CONSENSUS_KEY)
            && self.store.judge_documents(self.fixture) == Held::Good;
        if base_holds && !archive && !complete {
            return Err(String::from(
                "the next page found neither the archive nor a complete set where the base kept an archive",
            ));
        }
        let mark_fits = !self.marks.closed
            && self
                .store
                .quota_bytes
                .is_none_or(|quota| self.store.total_bytes() + 4 <= quota);
        let mut world = Self::new(0, self.plan.clone(), self.fixture);
        world.drbg = self.drbg;
        world.digest = self.digest;
        world.store = self.store;
        world.store.failed_replied.clear();
        world.store.attempted.clear();
        world.second = true;
        if let Some(hostile) = next.hostile {
            world.store.spoil(hostile, &mut world.drbg);
        }
        let fixture = self.fixture;
        let window_s = match next.window {
            Window::BeforeFresh => {
                fixture.valid_after_s
                    + world
                        .drbg
                        .draw(fixture.fresh_until_s - fixture.valid_after_s)
            }
            Window::Refresh => {
                fixture.fresh_until_s
                    + world
                        .drbg
                        .draw(fixture.valid_until_s - fixture.fresh_until_s)
            }
            Window::Expired => fixture.valid_until_s + world.drbg.draw(TOLERANCE_S),
            Window::PastTolerance => {
                fixture.valid_until_s + TOLERANCE_S + 1 + world.drbg.draw(86_400)
            }
        };
        world.clock_ms = (self.clock_ms + 1_000).max(window_s * 1_000);
        let now_s = world.clock_ms / 1_000;
        if !world.store.holds_legacy() {
            world.store.failed_beside[0] = false;
        }
        if next.old_archive && world.store.values.contains_key(CONSENSUS_KEY) {
            world
                .store
                .values
                .insert(CACHE_KEY.to_string(), fixture.archive.clone());
        }
        let window_ok = now_s <= fixture.valid_until_s + TOLERANCE_S;
        world.page = start_page(&world.store, next, fixture, window_ok);
        world.page.mark_fits = mark_fits;
        Ok(world)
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

    fn hang_up(&mut self, gateway: u16) {
        let held: Vec<StreamId> = self
            .streams
            .iter()
            .filter(|(_, open)| u16::from(open.gateway) == gateway)
            .map(|(&stream, _)| stream)
            .collect();
        for stream in held {
            self.schedule(0, Event::Reset { stream });
        }
    }

    fn schedule(&mut self, delay_ms: u64, event: Event) {
        self.schedule_step(delay_ms, Step::Event(event));
    }

    fn schedule_step(&mut self, delay_ms: u64, step: Step) {
        self.seq += 1;
        self.queue
            .insert((self.clock_ms + delay_ms, self.seq), step);
    }

    fn delay(&mut self) -> u64 {
        self.drbg.draw(DELAY_MS_MAX)
    }

    fn run(&mut self, driver: &mut Driver) -> Result<(), String> {
        self.drain(driver)?;
        for _ in 0..EVENTS_MAX {
            let writing = self.queue.values().any(|step| matches!(step, Step::Client));
            if self.marks.closed
                || driver.is_done()
                || (self.usable_events >= USABLE_EVENTS_MAX && !writing)
            {
                return Ok(());
            }
            if self.outcome == Some("usable") {
                self.usable_events += 1;
            }
            let next = self.queue.first_key_value().map(|(&(at_ms, _), _)| at_ms);
            let fire_ms = self
                .timer_ms
                .map(|timer_ms| timer_ms.saturating_sub(self.early_ms));
            let step = match (next, fire_ms) {
                (Some(at_ms), Some(timer_ms)) if timer_ms < at_ms => self.fire_timer(timer_ms),
                (None, Some(timer_ms)) => self.fire_timer(timer_ms),
                (Some(_), _) => {
                    let ((at_ms, _), step) = self.queue.pop_first().expect("a queued event");
                    self.clock_ms = self.clock_ms.max(at_ms);
                    step
                }
                (None, None) if driver.handed().is_some() => return Ok(()),
                (None, None) => return Err("the driver waits on nothing".to_string()),
            };
            match step {
                Step::Event(event) => {
                    self.record(&format!("{} {event:?}", self.clock_ms));
                    self.note_delivered(&event);
                    driver.handle(self.clock_ms, event);
                }
                Step::Client => self.client_write(driver),
            }
            self.drain(driver)?;
        }
        if driver.handed().is_some() {
            return Ok(());
        }
        Err(format!("the driver ran past {EVENTS_MAX} events"))
    }

    fn arm(&mut self, at_ms: u64) {
        self.timer_ms = Some(at_ms);
        self.early_ms = early_ms(&mut self.early);
    }

    fn fire_timer(&mut self, timer_ms: u64) -> Step {
        self.timer_ms = None;
        self.clock_ms = self.clock_ms.max(timer_ms);
        Step::Event(Event::Tick)
    }

    fn record(&mut self, line: &str) {
        let line: String = line.chars().take(160).collect();
        if self.trace {
            std::eprintln!("{line}");
        }
        self.digest.add(line.as_bytes());
    }

    fn note_delivered(&mut self, event: &Event) {
        if let Event::Stored { key, result } = event {
            self.outstanding.remove(key.as_str());
            if result.is_err() && dirstore::is_document_key(key) && self.store.holds_legacy() {
                self.store.failed_beside[usize::from(self.second)] = true;
            }
        }
        if let Event::Stored {
            key,
            result: Err(_),
        } = event
            && let Some(id) = self.store.attempted.get(key)
        {
            self.store.failed_replied.insert(*id);
        }
    }
}

impl World<'_> {
    fn drain(&mut self, driver: &mut Driver) -> Result<(), String> {
        if driver.left_service() {
            return Err(String::from("a usable page went out of service"));
        }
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
            self.check_handover(handed, driver)?;
            if self.handed.is_empty() {
                self.client_len = self.handed_md_len(driver);
                for _ in 0..self.client_steps {
                    let gap_ms = self.drbg.draw(CLIENT_GAP_MS_MAX);
                    self.schedule_step(gap_ms, Step::Client);
                }
            }
            self.handed.push(handed);
        }
        self.take_replies(driver);
        let asks = driver.take_sim_state_asks();
        let mut stores = 0;
        for _ in 0..crate::driver::ACTIONS_MAX {
            if self.marks.closed {
                // Bound: the driver queues at most ACTIONS_MAX actions, and each pass takes one.
                while let Some(action) = driver.poll() {
                    stores += usize::from(state_store(&action));
                }
            }
            let Some(action) = driver.poll() else {
                if stores < asks {
                    return Err(String::from(
                        "the client asked to store its guards or circuit times and the driver held the write back",
                    ));
                }
                return Ok(());
            };
            stores += usize::from(state_store(&action));
            let line = match &action {
                Action::Write { stream, bytes } => format!("write {stream} {}", bytes.len()),
                Action::Store { key, bytes } => format!("store {key} {}", bytes.len()),
                Action::StoreShared { key, head, body } => {
                    let head_len = head.as_ref().map_or(0, |head| head.len());
                    format!("store {key} {}", head_len + body.bytes().len())
                }
                other => format!("{other:?}"),
            };
            self.record(&format!("{} > {line}", self.clock_ms));
            self.act(action, driver.is_usable())?;
        }
        Err("the driver queued more than its bound".to_string())
    }

    fn handed_md_len(&self, driver: &Driver) -> Option<u64> {
        match driver.handed()?.source {
            Source::Gateway { .. } => Some(self.fixture.microdescs.len() as u64),
            Source::Cache { .. } => match &self.page.documents_at_start {
                Some(oracle) if !driver.stored_ids().is_empty() => Some(oracle.len_bytes as u64),
                _ => Some(self.fixture.microdescs.len() as u64),
            },
        }
    }

    fn take_replies(&mut self, driver: &mut Driver) {
        for (key, ok) in driver.take_sim_replies() {
            match key {
                Key::Consensus => self.client_pending.remove(CONSENSUS_KEY),
                Key::AuthCerts => self.client_pending.remove(CERTS_KEY),
                _ => false,
            };
            if key != Key::Microdescs {
                continue;
            }
            self.client_len = match (self.client_md, ok) {
                (ClientMd::Append(added), true) => self.client_len.map(|len| len + added),
                (ClientMd::Whole(len), true) => Some(len),
                (_, false) | (ClientMd::Idle, true) => None,
            };
            self.client_md = ClientMd::Idle;
        }
    }

    fn act(&mut self, action: Action, usable: bool) -> Result<(), String> {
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
                self.queue.retain(|_, step| match step {
                    Step::Event(event) => event_stream(event) != Some(stream),
                    Step::Client => true,
                });
            }
            Action::HangUp { gateway } => self.hang_up(gateway),
            Action::Load { key } => self.load(key),
            Action::Store { key, bytes } => self.store(key, bytes, usable)?,
            Action::StoreShared { key, head, body } => {
                let head = head.as_deref().map_or(&[][..], |head| &head[..]);
                self.store(key, [head, body.bytes()].concat(), usable)?;
            }
            Action::Remove { key } => self.remove(key)?,
            Action::WakeAt { at_ms } => self.arm(at_ms),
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
            Action::Failed { code, .. } => {
                self.outcome = Some(code);
                self.gateway_ms.1 = Some(self.clock_ms);
            }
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
        let first_open = !tunnel && !self.used.contains(&index);
        if !tunnel {
            self.used.push(index);
            self.gateway_ms.0.get_or_insert(self.clock_ms);
        }
        let delay_ms = self.delay();
        let refused = self.plan.drops.is_some_and(|drops| {
            drops.gateway == index && drops.metadata && drops.how == Loss::Refuse && first_open
        });
        if refused {
            self.dropped.insert(Route::Metadata);
        }
        if fault == Fault::Refuse || refused {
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
        let read_fails = self
            .plan
            .next
            .as_ref()
            .and_then(|next| next.read_fails)
            .and_then(|index| READ_KEYS.get(usize::from(index)))
            .is_some_and(|failing| *failing == key && self.second);
        let result = match self.plan.cache {
            _ if read_fails => Err(StorageError),
            Cache::ReadFails if key == CACHE_KEY && !self.second => Err(StorageError),
            _ => Ok(self.store.values.get(key).cloned()),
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
}

impl World<'_> {
    fn store(&mut self, key: &'static str, bytes: Vec<u8>, usable: bool) -> Result<(), String> {
        if key == GUARDS_KEY || key == CBT_KEY {
            self.store.values.insert(key.to_string(), bytes);
            if !self.second {
                let held = [GUARDS_KEY, CBT_KEY]
                    .iter()
                    .filter_map(|key| self.store.values.get(*key))
                    .map(Vec::len)
                    .sum::<usize>();
                self.state_bytes_max = self.state_bytes_max.max(held);
            }
            let delay_ms = self.delay();
            let key = key.to_string();
            self.schedule(
                delay_ms,
                Event::Stored {
                    key,
                    result: Ok(()),
                },
            );
            return Ok(());
        }
        if key == CACHE_KEY {
            return Err("the driver stored the old archive".to_string());
        }
        if key == FULL_KEY {
            let len = u32::try_from(self.fixture.archive.len()).unwrap_or(0);
            if bytes != len.to_le_bytes() && bytes != [0; 4] {
                return Err(format!("the driver marked an archive of {bytes:?}"));
            }
            return self.issue(key, Some(bytes));
        }
        if !dirstore::is_document_key(key) {
            return Err(format!("the driver stored under {key}"));
        }
        self.check_document(key, &bytes, usable)?;
        if !self.marks.client_fired && self.page.documents_at_start.is_some() {
            self.early_writes.push(key);
        }
        self.issue(key, Some(bytes))
    }

    fn remove(&mut self, key: &'static str) -> Result<(), String> {
        if key != CACHE_KEY && key != FULL_KEY {
            return Err(format!("the driver removed {key}"));
        }
        self.issue(key, None)
    }

    fn issue(&mut self, key: &'static str, bytes: Option<Vec<u8>>) -> Result<(), String> {
        if !self.outstanding.insert(key) {
            return Err(format!(
                "a second write to {key} went out before the first settled"
            ));
        }
        self.writes_issued += 1;
        let next = self.plan.next.clone().filter(|_| !self.second);
        if next.as_ref().and_then(|next| next.tab_at) == Some(self.writes_issued) {
            self.tab_write();
        }
        let closing = next.as_ref().and_then(|next| next.close_at) == Some(self.writes_issued);
        if closing && !next.as_ref().is_some_and(|next| next.lands) {
            self.marks.closed = true;
            return Ok(());
        }
        let hangs = self.second
            && self.plan.next.as_ref().and_then(|next| next.hang_at) == Some(self.writes_issued);
        if hangs {
            self.record(&format!("{} hang {key}", self.clock_ms));
            return Ok(());
        }
        let failing = self.plan.store_fails && !self.second;
        let ok = match bytes {
            None if self.plan.removes_fail && !self.second => false,
            None => {
                self.store.values.remove(key);
                if key == CACHE_KEY {
                    self.marks.archive = Archive::Removed;
                }
                true
            }
            Some(_) if failing => false,
            Some(bytes) => self.store.set(key, bytes),
        };
        if ok && key == CONSENSUS_KEY {
            self.marks.consensus_landed = true;
        }
        if closing {
            self.marks.closed = true;
            return Ok(());
        }
        let delay_ms = self.delay();
        let result = if ok { Ok(()) } else { Err(StorageError) };
        self.schedule(
            delay_ms,
            Event::Stored {
                key: key.to_string(),
                result,
            },
        );
        Ok(())
    }

    fn check_document(
        &mut self,
        key: &'static str,
        bytes: &[u8],
        usable: bool,
    ) -> Result<(), String> {
        let honest = match key {
            CONSENSUS_KEY => Some(&self.fixture.consensus),
            CERTS_KEY => Some(&self.fixture.certs),
            _ => None,
        };
        if let Some(honest) = honest {
            if bytes != honest.as_slice() {
                return Err(format!(
                    "the driver stored a {key} no honest gateway served"
                ));
            }
            return self.check_early(key, usable);
        }
        let index = dirstore::md_index(key).ok_or("an unknown key")?;
        let (id, prev, offset) =
            store::read_header(bytes).ok_or_else(|| format!("{key} has no segment header"))?;
        self.store.attempted.insert(key.to_string(), id);
        if index == 0 {
            self.check_first(key, bytes, usable)?;
        }
        if index == 0 && (prev != NO_SEGMENT || offset != 0) {
            return Err(format!("{key} follows a segment"));
        }
        let shared = MD_KEYS.iter().filter(|other| **other != key).any(|other| {
            self.store
                .values
                .get(*other)
                .and_then(|value| store::read_header(value))
                .is_some_and(|(held, _, _)| held == id)
        });
        if shared {
            return Err(format!("{key} reuses the id of another stored segment"));
        }
        if index > 0 && (prev == NO_SEGMENT || self.store.failed_replied.contains(&prev)) {
            return Err(format!(
                "{key} follows a segment whose write the driver was told had failed"
            ));
        }
        let overwrites = self
            .store
            .values
            .get(key)
            .and_then(|value| store::read_header(value))
            .is_some_and(|(held, _, _)| held == prev);
        if index > 0 && overwrites {
            return Err(format!("{key} overwrote the segment it follows"));
        }
        Ok(())
    }

    fn check_early(&self, key: &'static str, usable: bool) -> Result<(), String> {
        if !usable && !self.client_keys.contains(key) {
            return Err(format!(
                "the driver stored {key} before the client was usable"
            ));
        }
        Ok(())
    }

    fn check_first(&self, key: &'static str, bytes: &[u8], usable: bool) -> Result<(), String> {
        if contains(
            &bytes[SEGMENT_HEADER_LEN..],
            &self.fixture.changed_microdesc,
        ) {
            return Err(format!(
                "{key} holds a microdescriptor whose digest no relay lists"
            ));
        }
        let fold = self
            .page
            .documents_at_start
            .as_ref()
            .is_some_and(|oracle| oracle.ids.len() >= dirstore::FOLD_AT);
        if fold {
            return Ok(());
        }
        self.check_early(key, usable)
    }

    fn tab_write(&mut self) {
        let Some(oracle) = self.store.chain() else {
            return;
        };
        let Some(key) = MD_KEYS.get(oracle.ids.len()) else {
            return;
        };
        let body = self.md_run();
        let header = dirstore::Header {
            id: self.drbg.draw(u64::MAX) | 1,
            prev: *oracle.ids.last().expect("a chain has a first segment"),
            offset: oracle.len_bytes as u64,
        };
        self.record(&format!("{} tab {key} {}", self.clock_ms, body.len()));
        self.store.set(key, dirstore::segment(header, &body));
    }

    fn md_run(&mut self) -> Vec<u8> {
        let starts = &self.fixture.md_starts;
        let first = usize::try_from(self.drbg.draw(starts.len() as u64)).unwrap_or(0);
        let count = 1 + usize::try_from(self.drbg.draw(MD_RUN_MAX)).unwrap_or(0);
        let start = starts[first];
        let end = starts
            .get(first + count)
            .copied()
            .unwrap_or(self.fixture.microdescs.len());
        self.fixture.microdescs[start..end].to_vec()
    }

    fn client_write(&mut self, driver: &mut Driver) {
        self.marks.client_fired = true;
        let output = match self.drbg.draw(12) {
            10 => Output::Load {
                key: [Key::Consensus, Key::AuthCerts][usize::from(self.drbg.draw(2) == 1)],
            },
            11 => Output::Load {
                key: Key::Microdescs,
            },
            0 if !self.client_pending.insert(CONSENSUS_KEY) => return,
            1 if !self.client_pending.insert(CERTS_KEY) => return,
            0 => {
                self.client_keys.insert(CONSENSUS_KEY);
                Output::Store {
                    key: Key::Consensus,
                    bytes: self.fixture.consensus.clone(),
                }
            }
            1 => {
                self.client_keys.insert(CERTS_KEY);
                Output::Store {
                    key: Key::AuthCerts,
                    bytes: self.fixture.certs.clone(),
                }
            }
            _ if self.client_md != ClientMd::Idle => return,
            2 => {
                self.client_keys.insert(MD_KEYS[0]);
                self.client_md = ClientMd::Whole(self.fixture.microdescs.len() as u64);
                Output::Store {
                    key: Key::Microdescs,
                    bytes: self.fixture.microdescs.clone(),
                }
            }
            _ => {
                let Some(offset_bytes) = self.client_len else {
                    return;
                };
                let bytes = self.md_run();
                self.client_md = ClientMd::Append(bytes.len() as u64);
                Output::Append {
                    key: Key::Microdescs,
                    offset_bytes,
                    bytes,
                }
            }
        };
        let line = match &output {
            Output::Append {
                offset_bytes,
                bytes,
                ..
            } => format!("append {offset_bytes} {}", bytes.len()),
            Output::Store { key, bytes } => format!("client store {key:?} {}", bytes.len()),
            Output::Load { key } => format!("client load {key:?}"),
            _ => String::new(),
        };
        self.record(&format!("{} {line}", self.clock_ms));
        driver.sim_client_output(self.clock_ms, output);
    }
}

fn first_store(plan: &Plan, fixture: &Fixture) -> Store {
    let mut store = Store::new();
    match plan.cache {
        Cache::Intact | Cache::ReadFails => {
            store.set(CACHE_KEY, fixture.archive.clone());
        }
        Cache::Corrupt => {
            store.set(CACHE_KEY, fixture.corrupt_consensus.clone());
        }
        Cache::Absent => {}
    }
    store.quota_bytes = plan.quota_bytes;
    if let Some(beside) = plan.quota_beside {
        let documents = fixture.consensus.len()
            + fixture.certs.len()
            + fixture.microdescs.len()
            + SEGMENT_HEADER_LEN;
        let share = documents as u64 * beside / QUOTA_BESIDE_SCALE;
        store.quota_bytes = Some(fixture.archive.len() + usize::try_from(share).unwrap_or(0));
    }
    if let Some(slack) = plan.quota_slack {
        store.quota_bytes = Some(fixture.archive.len() + usize::try_from(slack).unwrap_or(0));
    }
    store
}

fn start_page(store: &Store, next: &Next, fixture: &Fixture, window_ok: bool) -> Page {
    let mut read = Store::new();
    read.values = store.values.clone();
    if let Some(failing) = next
        .read_fails
        .and_then(|index| READ_KEYS.get(usize::from(index)))
    {
        read.values.remove(*failing);
    }
    let has_documents = read.values.contains_key(CONSENSUS_KEY);
    let whole = has_documents
        && read
            .values
            .get(CERTS_KEY)
            .is_some_and(|certs| !certs.is_empty())
        && read.chain().is_some();
    let documents = whole.then(|| read.judge_documents(fixture));
    let archive = read
        .values
        .get(CACHE_KEY)
        .map(|legacy| *legacy == fixture.archive);
    let held = match (documents, archive) {
        (Some(Held::Good), _) | (None, Some(true)) => Held::Good,
        (Some(_), Some(true)) => Held::Spoiled,
        (Some(documents), _) => documents,
        (None, None) if has_documents => Held::Spoiled,
        (None, Some(false)) => Held::Bad,
        (None, None) => Held::Nothing,
    };
    let documents_at_start = has_documents.then(|| read.chain()).flatten();
    let held_len = |key: &str| read.values.get(key).map_or(0, Vec::len);
    let documents_len = documents_at_start
        .as_ref()
        .map(|oracle| held_len(CONSENSUS_KEY) + held_len(CERTS_KEY) + oracle.len_bytes);
    Page {
        held,
        window_ok,
        legacy_at_start: store.holds_legacy(),
        mark_fits: true,
        documents_at_start,
        documents_len,
    }
}

fn contains(haystack: &[u8], needle: &[u8]) -> bool {
    !needle.is_empty()
        && haystack
            .windows(needle.len())
            .any(|window| window == needle)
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

    fn live(&self) -> bool {
        self.page.held == Held::Good && self.page.window_ok
    }

    fn check_retries(&self) -> Result<(), String> {
        let count_of = |list: &[u8], index: usize| {
            list.iter()
                .filter(|&&used| usize::from(used) == index)
                .count()
        };
        let opens =
            |index: usize| count_of(&self.used, index) - count_of(&self.archive_asks, index);
        let probes = 2;
        let rounds_max = probes * crate::driver::GATEWAY_ROUNDS_MAX;
        for (index, fault) in self.plan.gateways.iter().enumerate() {
            let asked = opens(index);
            if asked > rounds_max {
                return Err(format!("gateway {index} was asked {asked} times"));
            }
            let transient = matches!(fault, Fault::Refuse | Fault::Silent | Fault::ResetMidway);
            if transient && asked < 2 {
                return Err(format!(
                    "gateway {index} failed in transit ({fault:?}) and was not asked again"
                ));
            }
            let bad = !transient && !fault.serves_usable() && *fault != Fault::Laggard;
            if bad && asked > probes {
                return Err(format!(
                    "gateway {index} served a bad answer ({fault:?}) and was asked {asked} times"
                ));
            }
        }
        self.check_dead_report()?;
        let attempt_ms = crate::driver::METADATA_TIMEOUT_MS + crate::driver::ARCHIVE_TIMEOUT_MS;
        let count = self.plan.gateways.len() as u64;
        let bound_ms =
            probes as u64 * (count * attempt_ms + crate::driver::GATEWAY_RETRY_MS_MAX + attempt_ms);
        if let (Some(first_ms), Some(failed_ms)) = self.gateway_ms
            && failed_ms - first_ms > bound_ms
        {
            return Err(format!(
                "the start failed {} ms after the first gateway open, past {bound_ms}",
                failed_ms - first_ms
            ));
        }
        Ok(())
    }

    fn check_dead_report(&self) -> Result<(), String> {
        let attempts_ms = self
            .plan
            .gateways
            .iter()
            .try_fold(0, |sum, fault| match fault {
                Fault::Refuse => Some(sum + DELAY_MS_MAX),
                Fault::Silent => Some(sum + crate::driver::METADATA_TIMEOUT_MS),
                _ => None,
            });
        let (Some(attempts_ms), (Some(first_ms), Some(failed_ms))) = (attempts_ms, self.gateway_ms)
        else {
            return Ok(());
        };
        let bound_ms = DEAD_ROUNDS * attempts_ms + DEAD_REPORT_SLACK_MS;
        if failed_ms - first_ms > bound_ms {
            return Err(format!(
                "a start whose gateways are all dead failed {} ms after the first open, past {bound_ms}",
                failed_ms - first_ms
            ));
        }
        Ok(())
    }

    fn may_use_store(&self) -> bool {
        matches!(self.page.held, Held::Good | Held::Spoiled) && self.page.window_ok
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
        let gateway = open.gateway;
        let (route, response) = if request.starts_with("GET /metadata.json HTTP/1.1\r\n") {
            self.asked_metadata.insert(open.gateway);
            (Route::Metadata, self.fixture.metadata(fault))
        } else if request.starts_with("GET /bootstrap.zip.zst HTTP/1.1\r\n") {
            if !self.asked_metadata.contains(&open.gateway) {
                return Err("the archive was asked for before the metadata".to_string());
            }
            if self.live() && self.handed.is_empty() {
                return Err(
                    "the archive was fetched while a live stored directory was held".to_string(),
                );
            }
            self.archive_asks.push(open.gateway);
            (Route::Archive, self.fixture.archive_response(fault))
        } else {
            return Err(format!("an unknown request: {request:?}"));
        };
        if fault == Fault::Silent {
            return Ok(());
        }
        let drop = self.plan.drops.filter(|drops| {
            drops.gateway == gateway
                && match route {
                    Route::Metadata => drops.metadata,
                    Route::Archive => drops.archive,
                }
                && !self.dropped.contains(&route)
        });
        if let Some(drops) = drop {
            self.dropped.insert(route);
            let last = if drops.how == Loss::Cut {
                Event::Ended { stream }
            } else {
                Event::Reset { stream }
            };
            self.deliver_cut(stream, fault, &response, response.len() / 2, last);
            return Ok(());
        }
        let end_ms = self.deliver(stream, fault, &response);
        if fault == Fault::Laggard {
            self.judge_lag(gateway, route, end_ms);
        }
        Ok(())
    }

    fn judge_lag(&mut self, gateway: u8, route: Route, end_ms: u64) {
        let timeout_ms = match route {
            Route::Metadata => crate::driver::METADATA_TIMEOUT_MS,
            Route::Archive => crate::driver::ARCHIVE_TIMEOUT_MS,
        };
        if end_ms + LAG_MARGIN_MS < timeout_ms {
            self.lag_in_time.insert((gateway, route));
        } else if end_ms < timeout_ms + LAG_MARGIN_MS {
            self.lag_unsure = true;
        }
    }

    fn deliver(&mut self, stream: StreamId, fault: Fault, response: &[u8]) -> u64 {
        let (cut, last) = match fault {
            Fault::ResetMidway => (response.len() / 2, Event::Reset { stream }),
            _ => (response.len(), Event::Ended { stream }),
        };
        self.deliver_cut(stream, fault, response, cut, last)
    }

    fn deliver_cut(
        &mut self,
        stream: StreamId,
        fault: Fault,
        response: &[u8],
        cut: usize,
        last: Event,
    ) -> u64 {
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
        self.schedule(at_ms + 1, last);
        at_ms + 1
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

    fn check_handover(&self, handed: Handed, driver: &Driver) -> Result<(), String> {
        let fault = self.fault_of(handed.source);
        if !fault.passes_metadata() {
            return Err(format!("a hand-over through a {fault:?} gateway"));
        }
        let cache_ok = self.page.held != Held::Nothing && self.page.window_ok;
        match handed.source {
            Source::Cache { .. } if !cache_ok => Err(format!(
                "a {:?} stored directory was handed over (in its window {})",
                self.page.held, self.page.window_ok
            )),
            Source::Cache { .. } => self.check_chain(driver),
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
            Source::Gateway { .. } => Ok(()),
        }
    }

    fn check_chain(&self, driver: &Driver) -> Result<(), String> {
        let expected = self
            .page
            .documents_at_start
            .as_ref()
            .map(|oracle| oracle.ids.as_slice())
            .unwrap_or_default();
        let handed = driver.stored_ids();
        if !handed.is_empty() && handed != expected {
            return Err(format!(
                "the driver assembled segments {handed:x?} where the stored chain is {expected:x?}"
            ));
        }
        Ok(())
    }

    fn check_usable(&self, handed: Handed, driver: &Driver) -> Result<(), String> {
        let on_documents = !driver.stored_ids().is_empty();
        let expected_len = match handed.source {
            Source::Cache { .. } if on_documents => self.page.documents_len,
            _ => Some(self.fixture.archive.len()),
        };
        if expected_len != usize::try_from(handed.summary.archive_len).ok() {
            return Err(format!(
                "handed {} bytes, expected {expected_len:?}",
                handed.summary.archive_len
            ));
        }
        let fault = self.fault_of(handed.source);
        let honest = match handed.source {
            Source::Cache { .. } => self.may_use_store(),
            Source::Gateway { .. } => fault.serves_usable() || fault == Fault::Laggard,
        };
        if !honest {
            return Err(format!(
                "the client became usable on {:?} from a {fault:?} gateway",
                handed.source
            ));
        }
        let valid_until_s = i64::try_from(self.fixture.valid_until_s).unwrap_or(i64::MAX);
        if handed.summary.valid_until_s != valid_until_s {
            return Err(format!(
                "handed {:?}, expected a directory valid until {valid_until_s}",
                handed.summary
            ));
        }
        Ok(())
    }

    fn storage_settled(&self) -> bool {
        !self.queue.values().any(|step| {
            matches!(
                step,
                Step::Client | Step::Event(Event::Stored { .. } | Event::Loaded { .. })
            )
        })
    }

    fn check_writes(&self, driver: &Driver) -> Result<(), String> {
        let on_documents = matches!(
            driver.handed().map(|handed| handed.source),
            Some(Source::Cache { .. })
        ) && !driver.stored_ids().is_empty();
        if on_documents {
            let fold = self
                .page
                .documents_at_start
                .as_ref()
                .is_some_and(|oracle| oracle.ids.len() >= dirstore::FOLD_AT);
            let allowed: &[&str] = if fold { &[MD_KEYS[0]] } else { &[] };
            if self.early_writes.as_slice() != allowed {
                return Err(format!(
                    "a page on stored documents wrote {:?} before anything new",
                    self.early_writes
                ));
            }
        }
        let archive_unread = self
            .plan
            .next
            .as_ref()
            .and_then(|next| next.read_fails)
            .and_then(|index| READ_KEYS.get(usize::from(index)))
            == Some(&CACHE_KEY);
        let learned =
            !self.plan.store_fails && !archive_unread && self.page.mark_fits && self.page.window_ok;
        if self.second && learned && self.store.failed_beside == [true, true] {
            return Err(String::from(
                "the documents failed beside the archive on both pages: a loop of failing writes",
            ));
        }
        let missing = driver.sim_missing();
        if let Some(key) = missing
            .iter()
            .find(|key| on_documents && matches!(key, Key::Consensus | Key::AuthCerts))
        {
            return Err(format!("the client was told the stored {key:?} is missing"));
        }
        if driver.sim_reload_asked() && self.storage_settled() {
            return Err(String::from(
                "the client's microdescriptor reload was never answered",
            ));
        }
        let removal_failed = self.plan.removes_fail && !self.second;
        let replaced =
            self.marks.consensus_landed || (on_documents && self.outcome == Some("usable"));
        if self.page.legacy_at_start
            && replaced
            && !removal_failed
            && !self.outstanding.contains(CACHE_KEY)
            && self.store.holds_legacy()
            && self.storage_settled()
        {
            return Err("the old archive was left beside the stored documents".to_string());
        }
        if self.marks.archive == Archive::Removed
            && !self.marks.closed
            && !self.outstanding.contains(FULL_KEY)
            && self.store.values.contains_key(FULL_KEY)
            && !self.store.holds_legacy()
            && self.storage_settled()
        {
            return Err(String::from(
                "the full mark outlived the archive it describes",
            ));
        }
        Ok(())
    }

    fn check(&self, driver: &Driver) -> Result<Verdict, String> {
        let live = self.live();
        let gateways = &self.plan.gateways;
        let laggard = self.lag_unsure;
        let lag = |route: Route| self.lag_in_time.iter().any(|&(_, lagged)| lagged == route);
        let lag_serves = self.lag_in_time.iter().any(|&(gateway, route)| {
            route == Route::Archive && self.lag_in_time.contains(&(gateway, Route::Metadata))
        });
        let any_metadata = lag(Route::Metadata)
            || gateways
                .iter()
                .any(|fault| fault.passes_metadata() && *fault != Fault::Laggard);
        let any_serves = (lag_serves || gateways.iter().any(|fault| fault.serves_usable()))
            && self.page.window_ok;
        let expect_usable = (live && any_metadata) || any_serves;
        let digest = self.digest.0;
        self.check_writes(driver)?;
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
            (Some("usable"), Some(handed)) => self.check_usable(handed, driver)?,
            (Some("usable"), None) => return Err("usable with nothing handed over".to_string()),
            _ if laggard => return Ok(Verdict::Inconclusive { digest }),
            (Some("network-error"), _) if !expect_usable => {}
            (outcome, handed) => {
                return Err(format!(
                    "outcome {outcome:?} after {handed:?}, expected usable {expect_usable}"
                ));
            }
        }
        if self.outcome == Some("network-error") {
            self.check_retries()?;
        }
        let on_store = matches!(
            driver.handed().map(|handed| handed.source),
            Some(Source::Cache { .. })
        ) && self.may_use_store();
        if self.outcome == Some("usable") && !expect_usable && !laggard && !on_store {
            return Err("usable where no gateway could serve".to_string());
        }
        if laggard {
            return Ok(Verdict::Inconclusive { digest });
        }
        Ok(Verdict::Pass { digest })
    }
}
