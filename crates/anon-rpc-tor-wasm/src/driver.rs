use alloc::boxed::Box;
use alloc::collections::VecDeque;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use anon_rpc_tor::rng::{Drbg, SEED_LEN};

use crate::bootstrap::{self, ARCHIVE_LEN_MAX, BootstrapError, Directory, Parts, Shared, Summary};
use crate::client::{Clock, Tor};
use crate::dirstore::{
    self, CERTS_KEY, CONSENSUS_KEY, MD_KEYS, Read, SEGMENT_HEADER_LEN, SEGMENTS_MAX,
};
use crate::dirwrite::{FULL_KEY, Kept, Legacy, Orphans};
use crate::gateway::{ExchangeError, Gateway, Reading, Response, Route};
use crate::http::{FetchError, Request};
use crate::metadata::{self, MetadataError};
use crate::provider::Provider;
use crate::pulse::Pulse;

pub const ACTIONS_MAX: usize = anon_rpc_tor::client::OUTPUTS_MAX + 64;
pub const METADATA_TIMEOUT_MS: u64 = 30_000;
pub const ARCHIVE_TIMEOUT_MS: u64 = 180_000;
pub const GATEWAY_RETRY_MS_MAX: u64 = 15_000;
pub const GATEWAY_ROUNDS_MAX: usize = 16;
pub const RETRY_DELAY_MS_MIN: u64 = 1_000;
const RETRY_DELAY_GROWTH: u64 = 3;
pub const CACHE_KEY: &str = "tor/bootstrap.zip";
pub const MS_PER_S: u64 = 1_000;
pub const HANDOVERS_MAX: usize = 1 + crate::gateway::GATEWAYS_MAX;

const STORE_LOADS_AT_START: usize =
    [CONSENSUS_KEY, CERTS_KEY, CACHE_KEY, FULL_KEY].len() + MD_KEYS.len();
pub const STORED_VALUE_LEN_MAX: usize = if ARCHIVE_LEN_MAX as usize > SEGMENT_VALUE_LEN_MAX {
    ARCHIVE_LEN_MAX as usize
} else {
    SEGMENT_VALUE_LEN_MAX
};
const SEGMENT_VALUE_LEN_MAX: usize = SEGMENT_HEADER_LEN + dirstore::MD_TEXT_LEN_MAX;
const SEGMENTS_LEN_MAX: usize = SEGMENTS_MAX * SEGMENT_HEADER_LEN + dirstore::MD_TEXT_LEN_MAX;
const STORE_ACTIONS_PER_EVENT_MAX: usize = crate::dirwrite::GROUPS + SEGMENTS_MAX;

const _: () = assert!(ACTIONS_MAX >= 8);
const _: () = assert!(
    ACTIONS_MAX - anon_rpc_tor::client::OUTPUTS_MAX
        >= STORE_LOADS_AT_START + STORE_ACTIONS_PER_EVENT_MAX
);
const _: () = assert!(METADATA_TIMEOUT_MS < ARCHIVE_TIMEOUT_MS);
const _: () = assert!(crate::gateway::GATEWAYS_MAX <= u32::BITS as usize);
const _: () = assert!(RETRY_DELAY_MS_MIN < GATEWAY_RETRY_MS_MAX);

pub type StreamId = u32;
pub type CallId = u32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Level {
    Debug,
    Info,
    Warn,
    Error,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StorageError;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Action {
    Open {
        stream: StreamId,
        gateway: u16,
        tunnel: bool,
    },
    Write {
        stream: StreamId,
        bytes: Vec<u8>,
    },
    CloseWrite {
        stream: StreamId,
    },
    Close {
        stream: StreamId,
    },
    HangUp {
        gateway: u16,
    },
    Load {
        key: &'static str,
    },
    Store {
        key: &'static str,
        bytes: Vec<u8>,
    },
    StoreShared {
        key: &'static str,
        head: Option<Box<[u8; SEGMENT_HEADER_LEN]>>,
        body: Shared,
    },
    Remove {
        key: &'static str,
    },
    WakeAt {
        at_ms: u64,
    },
    Log {
        level: Level,
        span: &'static str,
        text: String,
    },
    Ready,
    Failed {
        code: &'static str,
        text: String,
    },
    Respond {
        call: CallId,
        status: u16,
        headers: Vec<(String, Vec<u8>)>,
    },
    Body {
        call: CallId,
        bytes: Vec<u8>,
    },
    Finish {
        call: CallId,
    },
    CallFailed {
        call: CallId,
        error: FetchError,
        text: String,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Event {
    Tick,
    Opened {
        stream: StreamId,
    },
    OpenFailed {
        stream: StreamId,
    },
    Received {
        stream: StreamId,
        bytes: Vec<u8>,
    },
    Ended {
        stream: StreamId,
    },
    Reset {
        stream: StreamId,
    },
    Loaded {
        key: String,
        result: Result<Option<Vec<u8>>, StorageError>,
    },
    Stored {
        key: String,
        result: Result<(), StorageError>,
    },
    Fetch {
        call: CallId,
        request: Result<Box<Request>, FetchError>,
        isolation: Option<String>,
    },
    Cancel {
        call: CallId,
    },
    Read {
        call: CallId,
        bytes: u64,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Abandoned {
    Refused,
    Reset,
    Timeout,
    Exchange(ExchangeError),
    Metadata(MetadataError),
    NoBootstrap,
    NoConnect,
    NoArchiveLength,
    Directory(BootstrapError),
    Rejected,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Source {
    Cache { gateway: u16 },
    Gateway { first: u16, tried: u16 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Handed {
    pub source: Source,
    pub summary: Summary,
}

#[derive(Debug)]
struct Opening {
    stream: StreamId,
    route: Route,
    deadline_ms: u64,
}

#[derive(Debug)]
struct Open {
    stream: StreamId,
    deadline_ms: u64,
    reading: Reading,
}

#[derive(Debug)]
enum Exchange {
    Opening(Opening),
    Open(Open),
}

impl Exchange {
    fn stream(&self) -> StreamId {
        match self {
            Self::Opening(opening) => opening.stream,
            Self::Open(open) => open.stream,
        }
    }

    fn route(&self) -> Route {
        match self {
            Self::Opening(opening) => opening.route,
            Self::Open(open) => open.reading.route(),
        }
    }

    fn deadline_ms(&self) -> u64 {
        match self {
            Self::Opening(opening) => opening.deadline_ms,
            Self::Open(open) => open.deadline_ms,
        }
    }
}

#[derive(Debug)]
struct Probe {
    first: u16,
    tried: u16,
    started_ms: u64,
    exchange: Exchange,
}

#[derive(Debug)]
struct Backoff {
    first: u16,
    at_ms: u64,
}

#[derive(Clone, Copy, Debug, Default)]
struct RouteSet {
    metadata: bool,
    archive: bool,
}

impl RouteSet {
    fn insert(&mut self, route: Route) {
        match route {
            Route::Metadata => self.metadata = true,
            Route::Archive => self.archive = true,
        }
    }

    fn within(self, other: Self) -> bool {
        (!self.metadata || other.metadata) && (!self.archive || other.archive)
    }
}

#[derive(Debug, Default)]
struct Retry {
    rounds: usize,
    delay_ms_last: u64,
    first_failure_ms: Option<u64>,
    terminal: u32,
    failed: RouteSet,
    retried: RouteSet,
}

impl Retry {
    fn open(&self, gateway: u16) -> bool {
        self.terminal & (1 << gateway) == 0
    }
}

impl Abandoned {
    fn in_transit(self) -> bool {
        matches!(
            self,
            Self::Refused | Self::Reset | Self::Timeout | Self::Exchange(ExchangeError::Truncated)
        )
    }
}

#[derive(Debug)]
struct Unpack {
    packed: Response,
    archive_len: u32,
    first: u16,
    tried: u16,
}

#[derive(Debug, Default)]
struct Loading {
    consensus: Read,
    certs: Read,
    segments: [Read; SEGMENTS_MAX],
    segments_len: usize,
    mark: Read,
    archive: Option<Result<Option<Vec<u8>>, StorageError>>,
}

impl Loading {
    fn answer(&mut self, key: &str, result: Result<Option<Vec<u8>>, StorageError>) {
        if key == CACHE_KEY {
            if self.archive.is_none() {
                self.archive = Some(result);
            }
            return;
        }
        let mut value = result.ok().flatten();
        if dirstore::md_index(key).is_some() {
            let len = value.as_ref().map_or(0, Vec::len);
            if self.segments_len.saturating_add(len) > SEGMENTS_LEN_MAX {
                value = None;
            }
            self.segments_len += value.as_ref().map_or(0, Vec::len);
        }
        let slot = match key {
            CONSENSUS_KEY => &mut self.consensus,
            CERTS_KEY => &mut self.certs,
            FULL_KEY => &mut self.mark,
            _ => match dirstore::md_index(key).and_then(|index| self.segments.get_mut(index)) {
                Some(slot) => slot,
                None => return,
            },
        };
        slot.answer(value);
    }

    fn answered(&self) -> bool {
        self.consensus.is_done()
            && self.certs.is_done()
            && self.mark.is_done()
            && self.archive.is_some()
            && self.segments.iter().all(Read::is_done)
    }
}

#[derive(Debug)]
enum Phase {
    Loading(Box<Loading>),
    Loaded,
    Gateway(Probe),
    Backoff(Backoff),
    Unpack(Unpack),
    Tor { tor: Box<Tor>, source: Source },
    Done,
}

pub struct Driver {
    gateways: Vec<Gateway>,
    provider: &'static Provider,
    drbg: Drbg,
    origin_ms: u64,
    now_ms: u64,
    span_ms: u64,
    measured: Option<(&'static str, String)>,
    next_stream: StreamId,
    phase: Phase,
    stored: Option<(Directory, Kept)>,
    legacy: Legacy,
    orphans: Orphans,
    handed: Option<Handed>,
    handovers: usize,
    usable: bool,
    retry: Retry,
    armed_ms: Option<u64>,
    actions: VecDeque<Action>,
    #[cfg(feature = "sim")]
    stored_ids: Vec<u64>,
}

impl core::fmt::Debug for Driver {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Driver")
            .field("phase", &self.phase)
            .field("handed", &self.handed)
            .finish_non_exhaustive()
    }
}

impl Driver {
    pub fn new(
        gateways: Vec<Gateway>,
        provider: &'static Provider,
        seed: &[u8; SEED_LEN],
        now_ms: u64,
    ) -> Self {
        assert!(!gateways.is_empty(), "a driver has a gateway");
        assert!(
            gateways.len() <= crate::gateway::GATEWAYS_MAX,
            "a driver has at most the gateway bound"
        );
        let mut driver = Self {
            gateways,
            provider,
            drbg: Drbg::new(seed),
            origin_ms: now_ms,
            now_ms,
            span_ms: now_ms,
            measured: None,
            next_stream: 1,
            phase: Phase::Loading(Box::default()),
            stored: None,
            legacy: Legacy::Absent,
            orphans: [None; crate::dirwrite::GROUPS],
            handed: None,
            handovers: 0,
            usable: false,
            retry: Retry::default(),
            armed_ms: None,
            actions: VecDeque::new(),
            #[cfg(feature = "sim")]
            stored_ids: Vec::new(),
        };
        for key in [CONSENSUS_KEY, CERTS_KEY, CACHE_KEY, FULL_KEY]
            .into_iter()
            .chain(MD_KEYS)
        {
            driver.push(Action::Load { key });
        }
        driver
    }

    pub fn now_ms(&self) -> u64 {
        self.now_ms
    }

    pub fn handed(&self) -> Option<Handed> {
        self.handed
    }

    pub fn handovers(&self) -> usize {
        self.handovers
    }

    pub fn is_usable(&self) -> bool {
        self.usable
    }

    pub fn is_done(&self) -> bool {
        matches!(self.phase, Phase::Done)
    }

    #[cfg(feature = "sim")]
    pub fn left_service(&self) -> bool {
        self.usable && matches!(&self.phase, Phase::Tor { tor, .. } if !tor.usable())
    }

    #[cfg(feature = "sim")]
    pub fn stored_ids(&self) -> &[u64] {
        &self.stored_ids
    }

    #[cfg(feature = "sim")]
    pub fn take_sim_replies(&mut self) -> Vec<(anon_rpc_tor::client::Key, bool)> {
        match &mut self.phase {
            Phase::Tor { tor, .. } => tor.take_sim_replies(),
            _ => Vec::new(),
        }
    }

    #[cfg(feature = "sim")]
    pub fn take_sim_state_asks(&mut self) -> usize {
        match &mut self.phase {
            Phase::Tor { tor, .. } => tor.take_sim_state_asks(),
            _ => 0,
        }
    }

    #[cfg(feature = "sim")]
    pub fn sim_missing(&self) -> Vec<anon_rpc_tor::client::Key> {
        match &self.phase {
            Phase::Tor { tor, .. } => tor.sim_missing().to_vec(),
            _ => Vec::new(),
        }
    }

    #[cfg(feature = "sim")]
    pub fn sim_reload_asked(&self) -> bool {
        match &self.phase {
            Phase::Tor { tor, .. } => tor.sim_reload_asked(),
            _ => false,
        }
    }

    #[cfg(feature = "sim")]
    pub fn sim_client_output(&mut self, now_ms: u64, output: anon_rpc_tor::client::Output) {
        self.now_ms = self.now_ms.max(now_ms);
        let Phase::Tor { tor, .. } = &mut self.phase else {
            return;
        };
        let mut out = Vec::new();
        tor.sim_output(now_ms, output, &mut out);
        self.after_tor(out);
    }

    pub fn poll(&mut self) -> Option<Action> {
        self.actions.pop_front()
    }

    fn push(&mut self, action: Action) {
        assert!(
            self.actions.len() < ACTIONS_MAX,
            "the host drains actions after every event"
        );
        if let Action::WakeAt { at_ms } = action {
            self.armed_ms = Some(at_ms);
        }
        self.actions.push_back(action);
    }

    fn log(&mut self, level: Level, span: &'static str, text: String) {
        self.push(Action::Log { level, span, text });
    }

    fn span(&mut self, span: &'static str, text: &str) {
        let elapsed_ms = self.now_ms - self.span_ms;
        self.span_ms = self.now_ms;
        self.log(Level::Info, span, format!("{text} in {elapsed_ms} ms"));
    }

    fn measured(&mut self, span: &'static str, text: String) {
        assert!(
            self.measured.is_none(),
            "a step ends before the next one runs"
        );
        self.measured = Some((span, text));
    }

    fn fail(&mut self, code: &'static str, text: String) {
        self.phase = Phase::Done;
        self.push(Action::Failed { code, text });
    }

    fn now_s(&self) -> u64 {
        self.now_ms / MS_PER_S
    }

    pub fn handle(&mut self, now_ms: u64, event: Event) {
        self.now_ms = self.now_ms.max(now_ms);
        if let Some((span, text)) = self.measured.take() {
            self.span(span, &text);
        }
        if event == Event::Tick {
            self.armed_ms = None;
        }
        if matches!(self.phase, Phase::Tor { .. }) {
            return self.on_tor(event);
        }
        match event {
            Event::Tick => self.on_tick(),
            Event::Opened { stream } => self.on_opened(stream),
            Event::OpenFailed { stream } => self.on_abandon(stream, Abandoned::Refused),
            Event::Reset { stream } => self.on_abandon(stream, Abandoned::Reset),
            Event::Received { stream, bytes } => self.on_received(stream, &bytes),
            Event::Ended { stream } => self.on_ended(stream),
            Event::Loaded { key, result } => self.on_loaded(&key, result),
            Event::Fetch { call, .. } => self.push(Action::CallFailed {
                call,
                error: FetchError::Unavailable,
                text: String::from("Tor is not bootstrapped"),
            }),
            Event::Stored { key, .. } => self.settle_orphan(&key),
            Event::Cancel { .. } | Event::Read { .. } => {}
        }
        self.check_deadline();
        self.arm_again();
    }

    fn wait_ms(&self) -> Option<u64> {
        match &self.phase {
            Phase::Gateway(probe) => Some(probe.exchange.deadline_ms()),
            Phase::Backoff(backoff) => Some(backoff.at_ms),
            _ => None,
        }
    }

    fn arm_again(&mut self) {
        let Some(at_ms) = self.wait_ms() else {
            return;
        };
        if self.armed_ms != Some(at_ms) && !sim_canary!("wasm-wake-once") {
            self.push(Action::WakeAt { at_ms });
        }
    }

    fn exchange_mut(&mut self, stream: StreamId) -> Option<&mut Exchange> {
        match &mut self.phase {
            Phase::Gateway(probe) if probe.exchange.stream() == stream => Some(&mut probe.exchange),
            _ => None,
        }
    }

    fn check_deadline(&mut self) {
        let Phase::Gateway(probe) = &self.phase else {
            return;
        };
        if self.now_ms >= probe.exchange.deadline_ms() && !sim_canary!("ignore-deadline") {
            let stream = probe.exchange.stream();
            self.on_abandon(stream, Abandoned::Timeout);
        }
    }

    fn next_stream(&mut self) -> StreamId {
        let stream = self.next_stream;
        assert!(
            stream < StreamId::MAX,
            "a driver opens a bounded number of streams"
        );
        self.next_stream += 1;
        stream
    }
}

impl Driver {
    fn on_loaded(&mut self, key: &str, result: Result<Option<Vec<u8>>, StorageError>) {
        let Phase::Loading(loading) = &mut self.phase else {
            return;
        };
        loading.answer(key, result);
        if !loading.answered() {
            return;
        }
        let Phase::Loading(mut loading) = core::mem::replace(&mut self.phase, Phase::Loaded) else {
            return;
        };
        self.actions.shrink_to_fit();
        let archive = loading.archive.take().unwrap_or(Ok(None));
        let mark = core::mem::take(&mut loading.mark).into_value();
        self.legacy = match &archive {
            Ok(None) => Legacy::Absent,
            Ok(Some(archive)) => {
                Legacy::held(u32::try_from(archive.len()).unwrap_or(0), mark.as_deref())
            }
            Err(StorageError) => Legacy::held(0, mark.as_deref()),
        };
        let read_failed = archive.is_err();
        if !self.keep_documents(*loading) {
            self.on_legacy(archive);
        }
        let refused = self.legacy == Legacy::Stale;
        if (read_failed && sim_canary!("wasm-read-failure-blocks"))
            || (refused && sim_canary!("wasm-corrupt-cache-blocks"))
        {
            return;
        }
        self.probe();
    }

    fn settle_orphan(&mut self, key: &str) {
        if let Some(slot) = self.orphans.iter_mut().find(|slot| **slot == Some(key)) {
            *slot = None;
        }
    }

    fn keep_documents(&mut self, loading: Loading) -> bool {
        let Loading {
            consensus,
            certs,
            segments,
            ..
        } = loading;
        let Some(consensus) = consensus.into_value() else {
            return false;
        };
        let certs = certs.into_value().unwrap_or_default();
        let assembled = dirstore::assemble(segments.map(Read::into_value));
        let Some(assembled) = assembled.filter(|_| !certs.is_empty()) else {
            self.log(
                Level::Info,
                "cache",
                String::from("the stored directory is incomplete"),
            );
            return false;
        };
        let parts = Parts {
            consensus,
            certs: certs.clone(),
            microdescs: assembled.text,
        };
        match Directory::from_parts(parts) {
            Ok(directory) if self.usable_from_store(&directory.summary) => {
                let text = format!(
                    "opened the stored directory: {} segments, {} bytes of microdescriptors",
                    assembled.chain.count, assembled.chain.len_bytes
                );
                self.span("cache", &text);
                #[cfg(feature = "sim")]
                {
                    self.stored_ids = assembled.ids;
                }
                let kept = Kept::Documents {
                    chain: assembled.chain,
                    certs,
                    legacy: self.legacy,
                };
                self.stored = Some((directory, kept));
                return true;
            }
            Ok(_) => self.log(
                Level::Info,
                "cache",
                String::from("the stored directory is stale"),
            ),
            Err(error) => {
                let text = format!("the stored directory was refused: {error:?}");
                self.log(Level::Warn, "cache", text);
            }
        }
        false
    }

    fn on_legacy(&mut self, result: Result<Option<Vec<u8>>, StorageError>) {
        let archive = match result {
            Ok(Some(archive)) => archive,
            Ok(None) => return,
            Err(StorageError) => {
                let text = String::from("storage refused the read");
                return self.log(Level::Warn, "cache", text);
            }
        };
        match bootstrap::open(archive) {
            Ok(directory) if self.usable_from_store(&directory.summary) => {
                self.span("cache", "opened the stored directory");
                let kept = Kept::Archive {
                    legacy: self.legacy,
                };
                self.stored = Some((directory, kept));
                return;
            }
            Ok(_) => self.log(
                Level::Info,
                "cache",
                String::from("the stored directory is stale"),
            ),
            Err(error) => {
                let text = format!("the stored directory was refused: {error:?}");
                self.log(Level::Warn, "cache", text);
            }
        }
        self.legacy = Legacy::Stale;
    }

    fn pick_gateway(&mut self) -> u16 {
        let count = u64::try_from(self.gateways.len()).unwrap_or(1);
        let index = self
            .drbg
            .below(count)
            .ok()
            .and_then(|index| u16::try_from(index).ok());
        index.unwrap_or(0)
    }

    fn probe(&mut self) {
        let first = self.pick_gateway();
        self.retry = Retry::default();
        self.start(first, 0, Route::Metadata);
    }

    fn usable_from_store(&self, summary: &Summary) -> bool {
        let until_s = summary
            .valid_until_s
            .saturating_add(anon_rpc_tor::dir::POST_VALID_TOLERANCE_S);
        let within = i64::try_from(self.now_s()).is_ok_and(|now_s| now_s <= until_s);
        (within || sim_canary!("accept-stale-cache")) && !sim_canary!("wasm-dir-ignores-stored")
    }

    fn gateway_index(&self, first: u16, tried: u16) -> u16 {
        let count = u16::try_from(self.gateways.len()).unwrap_or(1);
        assert!(tried < count, "a probe tries each gateway once");
        (first + tried) % count
    }

    fn start(&mut self, first: u16, tried: u16, route: Route) {
        let stream = self.next_stream();
        let timeout_ms = match route {
            Route::Metadata => METADATA_TIMEOUT_MS,
            Route::Archive => ARCHIVE_TIMEOUT_MS,
        };
        let deadline_ms = self.now_ms.saturating_add(timeout_ms);
        let gateway = self.gateway_index(first, tried);
        self.span_ms = self.now_ms;
        self.phase = Phase::Gateway(Probe {
            first,
            tried,
            started_ms: self.now_ms,
            exchange: Exchange::Opening(Opening {
                stream,
                route,
                deadline_ms,
            }),
        });
        self.push(Action::Open {
            stream,
            gateway,
            tunnel: false,
        });
        self.push(Action::WakeAt { at_ms: deadline_ms });
    }

    fn on_opened(&mut self, stream: StreamId) {
        let Phase::Gateway(probe) = &mut self.phase else {
            return;
        };
        if probe.exchange.stream() != stream || !matches!(probe.exchange, Exchange::Opening(_)) {
            return;
        }
        let gateway = (probe.first + probe.tried) % u16::try_from(self.gateways.len()).unwrap_or(1);
        let placeholder = Exchange::Opening(Opening {
            stream,
            route: Route::Metadata,
            deadline_ms: 0,
        });
        let Exchange::Opening(opening) = core::mem::replace(&mut probe.exchange, placeholder)
        else {
            return;
        };
        let route = opening.route;
        probe.exchange = Exchange::Open(Open {
            stream,
            deadline_ms: opening.deadline_ms,
            reading: Reading::new(route),
        });
        let request = self
            .gateways
            .get(usize::from(gateway))
            .map(|gateway| gateway.request(route))
            .unwrap_or_default();
        self.push(Action::Write {
            stream,
            bytes: request,
        });
        self.push(Action::CloseWrite { stream });
    }

    fn on_received(&mut self, stream: StreamId, bytes: &[u8]) {
        let Some(Exchange::Open(open)) = self.exchange_mut(stream) else {
            return;
        };
        if let Err(error) = open.reading.receive(bytes) {
            self.on_abandon(stream, Abandoned::Exchange(error));
        }
    }
}

impl Driver {
    fn on_ended(&mut self, stream: StreamId) {
        let Phase::Gateway(probe) = &mut self.phase else {
            return;
        };
        if probe.exchange.stream() != stream {
            return;
        }
        let placeholder = Exchange::Opening(Opening {
            stream,
            route: Route::Metadata,
            deadline_ms: 0,
        });
        let Exchange::Open(open) = core::mem::replace(&mut probe.exchange, placeholder) else {
            self.on_abandon(stream, Abandoned::Reset);
            return;
        };
        let (first, tried) = (probe.first, probe.tried);
        let route = open.reading.route();
        self.push(Action::Close { stream });
        let outcome = open
            .reading
            .finish()
            .map_err(Abandoned::Exchange)
            .and_then(|response| self.finished(first, tried, route, response));
        if let Err(abandoned) = outcome {
            self.next_gateway(first, tried, route, abandoned);
        }
    }

    fn finished(
        &mut self,
        first: u16,
        tried: u16,
        route: Route,
        response: Response,
    ) -> Result<(), Abandoned> {
        let gateway = self.gateway_index(first, tried);
        let len = response.body().len();
        self.span(
            "gateway",
            &format!("gateway {gateway} served {} ({len} bytes)", route.path()),
        );
        match route {
            Route::Metadata => self.on_metadata(first, tried, &response),
            Route::Archive => {
                let archive_len = response
                    .head
                    .decompressed_len
                    .and_then(|len| u32::try_from(len).ok())
                    .filter(|&len| len <= ARCHIVE_LEN_MAX)
                    .ok_or(Abandoned::NoArchiveLength)?;
                self.phase = Phase::Unpack(Unpack {
                    packed: response,
                    archive_len,
                    first,
                    tried,
                });
                self.push(Action::WakeAt { at_ms: self.now_ms });
                Ok(())
            }
        }
    }

    fn on_metadata(
        &mut self,
        first: u16,
        tried: u16,
        response: &Response,
    ) -> Result<(), Abandoned> {
        let gateway = self.gateway_index(first, tried);
        let metadata = metadata::parse(response.body()).map_err(Abandoned::Metadata)?;
        if metadata.demo {
            let text = format!("gateway {gateway} says it is a demonstration instance");
            self.log(Level::Warn, "gateway", text);
        }
        if !metadata.connect && !sim_canary!("tunnel-without-connect") {
            return Err(Abandoned::NoConnect);
        }
        if let Some((directory, kept)) = self.stored.take() {
            self.hand_over(directory, kept, Source::Cache { gateway });
            return Ok(());
        }
        if !metadata.bootstrap {
            return Err(Abandoned::NoBootstrap);
        }
        self.start(first, tried, Route::Archive);
        Ok(())
    }

    fn on_abandon(&mut self, stream: StreamId, abandoned: Abandoned) {
        let Phase::Gateway(probe) = &self.phase else {
            return;
        };
        if probe.exchange.stream() != stream {
            return;
        }
        let (first, tried, route) = (probe.first, probe.tried, probe.exchange.route());
        let elapsed_ms = self.now_ms - probe.started_ms;
        self.push(Action::Close { stream });
        let text = format!("the exchange ended after {elapsed_ms} ms");
        self.log(Level::Debug, "gateway", text);
        self.next_gateway(first, tried, route, abandoned);
    }

    fn next_gateway(&mut self, first: u16, tried: u16, route: Route, abandoned: Abandoned) {
        let gateway = self.gateway_index(first, tried);
        let text = format!("gateway {gateway} abandoned: {abandoned:?}");
        self.log(Level::Warn, "gateway", text);
        if abandoned.in_transit() {
            self.retry.first_failure_ms.get_or_insert(self.now_ms);
            self.retry.failed.insert(route);
        } else {
            self.retry.terminal |= 1 << gateway;
        }
        if let Some(next) = self.open_from(first, tried + 1) {
            self.start(first, next, Route::Metadata);
            return;
        }
        let Some(delay_ms) = self.next_round() else {
            let text = String::from("no gateway could bootstrap Tor");
            self.fail("network-error", text);
            return;
        };
        let at_ms = self.now_ms.saturating_add(delay_ms);
        let text = format!(
            "round {} of the gateways in {delay_ms} ms",
            self.retry.rounds + 1
        );
        self.log(Level::Info, "gateway", text);
        self.phase = Phase::Backoff(Backoff { first, at_ms });
        self.push(Action::WakeAt { at_ms });
    }

    fn open_from(&self, first: u16, tried: u16) -> Option<u16> {
        let count = u16::try_from(self.gateways.len()).unwrap_or(1);
        (tried..count).find(|&tried| self.retry.open(self.gateway_index(first, tried)))
    }

    fn next_round(&mut self) -> Option<u64> {
        let first_failure_ms = self.retry.first_failure_ms?;
        let count = u16::try_from(self.gateways.len()).unwrap_or(1);
        let any_open = (0..count).any(|gateway| self.retry.open(gateway));
        if !any_open
            || self.retry.rounds + 1 >= GATEWAY_ROUNDS_MAX
            || sim_canary!("wasm-gateway-tries-once")
        {
            return None;
        }
        let low_ms = RETRY_DELAY_MS_MIN;
        let high_ms = (low_ms + 1).max(self.retry.delay_ms_last.saturating_mul(RETRY_DELAY_GROWTH));
        let delay_ms = low_ms + self.drbg.below(high_ms - low_ms).ok()?;
        let late = self.now_ms.saturating_add(delay_ms) > first_failure_ms + GATEWAY_RETRY_MS_MAX;
        let settled = self.retry.failed.within(self.retry.retried)
            || sim_canary!("wasm-gateway-second-round-late")
            || (self.retry.rounds > 0 && sim_canary!("wasm-gateway-archive-round-late"));
        if late && settled {
            return None;
        }
        self.retry.retried = self.retry.failed;
        self.retry.delay_ms_last = delay_ms;
        self.retry.rounds += 1;
        Some(delay_ms)
    }
}

impl Driver {
    fn on_tick(&mut self) {
        if let Phase::Backoff(backoff) = &self.phase {
            let first = backoff.first;
            if self.now_ms >= backoff.at_ms
                && let Some(tried) = self.open_from(first, 0)
            {
                self.start(first, tried, Route::Metadata);
            }
            return;
        }
        if !matches!(self.phase, Phase::Unpack(_)) {
            return;
        }
        let Phase::Unpack(step) = core::mem::replace(&mut self.phase, Phase::Done) else {
            return;
        };
        self.span_ms = self.now_ms;
        let opened =
            bootstrap::unpack(step.packed.body(), step.archive_len).and_then(bootstrap::open);
        drop(step.packed);
        match opened {
            Ok(directory) => {
                let text = format!("unpacked {} bytes", step.archive_len);
                self.measured("directory", text);
                let source = Source::Gateway {
                    first: step.first,
                    tried: step.tried,
                };
                let kept = Kept::Archive {
                    legacy: self.legacy,
                };
                self.hand_over(directory, kept, source);
            }
            Err(error) => {
                self.next_gateway(
                    step.first,
                    step.tried,
                    Route::Archive,
                    Abandoned::Directory(error),
                );
            }
        }
    }

    fn hand_over(&mut self, directory: Directory, kept: Kept, source: Source) {
        let summary = directory.summary;
        assert!(
            self.handovers < HANDOVERS_MAX,
            "each source is handed over at most once"
        );
        self.handovers += 1;
        self.handed = Some(Handed { source, summary });
        let gateway = match source {
            Source::Cache { gateway } => gateway,
            Source::Gateway { first, tried } => self.gateway_index(first, tried),
        };
        let text = format!(
            "handing the client a {} byte directory valid until {} through gateway {gateway}",
            summary.archive_len, summary.valid_until_s
        );
        self.log(Level::Info, "directory", text);
        let clock = Clock {
            origin_ms: self.origin_ms,
            now_ms: self.now_ms,
        };
        let next_stream = self.next_stream;
        self.next_stream = self
            .next_stream
            .saturating_add(crate::client::STREAMS_PER_CLIENT_MAX);
        let orphans = core::mem::replace(&mut self.orphans, [None; crate::dirwrite::GROUPS]);
        let request = self
            .gateways
            .get(usize::from(gateway))
            .map(|gateway| gateway.request(Route::Metadata))
            .unwrap_or_default();
        match Tor::start(
            directory,
            (kept, orphans),
            Pulse::new(gateway, request),
            self.provider,
            &mut self.drbg,
            clock,
            next_stream,
        ) {
            Ok(tor) => {
                let mut tor = Box::new(tor);
                let mut out = Vec::new();
                tor.bootstrap(&mut out);
                self.phase = Phase::Tor { tor, source };
                self.after_tor(out);
            }
            Err(error) => self.fail(
                "internal-error",
                format!("the Tor configuration is invalid: {error:?}"),
            ),
        }
    }

    fn after_tor(&mut self, actions: Vec<Action>) {
        let usable = matches!(&self.phase, Phase::Tor { tor, .. } if tor.usable());
        if usable && !self.usable {
            self.on_usable();
        }
        for action in actions {
            match action {
                Action::Failed { code, text } if !self.usable => return self.refused(code, &text),
                Action::Failed { .. } => {
                    self.phase = Phase::Done;
                    self.push(action);
                }
                action => self.push(action),
            }
        }
    }

    fn on_usable(&mut self) {
        self.usable = true;
        let Phase::Tor { tor, .. } = &mut self.phase else {
            return;
        };
        let mut out = Vec::new();
        tor.on_usable(&mut out);
        for action in out {
            self.push(action);
        }
    }

    fn refused(&mut self, code: &'static str, text: &str) {
        let Phase::Tor { mut tor, source } = core::mem::replace(&mut self.phase, Phase::Done)
        else {
            return;
        };
        let mut out = Vec::new();
        tor.close_all(&mut out);
        for action in out {
            self.push(action);
        }
        self.orphans = tor.orphans();
        if matches!(source, Source::Cache { .. }) && tor.on_archive() {
            self.legacy = Legacy::Stale;
        }
        let reason = format!("the client could not bootstrap from it ({code}: {text})");
        match source {
            Source::Cache { .. } => {
                self.log(
                    Level::Warn,
                    "cache",
                    format!("the stored directory was set aside: {reason}"),
                );
                self.probe();
            }
            Source::Gateway { first, tried } => {
                self.log(Level::Warn, "directory", reason);
                self.next_gateway(first, tried, Route::Archive, Abandoned::Rejected);
            }
        }
    }

    fn on_tor(&mut self, event: Event) {
        let now_ms = self.now_ms;
        let Phase::Tor { tor, .. } = &mut self.phase else {
            return;
        };
        let mut out = Vec::new();
        tor.handle(now_ms, event, &mut out);
        self.after_tor(out);
    }
}

pub const LOAD_ROUNDS_MAX: usize = 8;

pub fn load_directory(
    packed: &[u8],
    archive_len: u32,
    provider: &'static Provider,
    seed: &[u8; SEED_LEN],
    now_ms: u64,
) -> Result<String, String> {
    let directory = bootstrap::unpack(packed, archive_len)
        .and_then(bootstrap::open)
        .map_err(|error| format!("{error:?}"))?;
    let summary = directory.summary;
    let mut drbg = Drbg::new(seed);
    let clock = Clock {
        origin_ms: now_ms,
        now_ms,
    };
    let kept = Kept::Archive {
        legacy: Legacy::Absent,
    };
    let orphans = [None; crate::dirwrite::GROUPS];
    let pulse = Pulse::new(0, Vec::new());
    let mut tor = Tor::start(
        directory,
        (kept, orphans),
        pulse,
        provider,
        &mut drbg,
        clock,
        1,
    )
    .map_err(|error| format!("{error:?}"))?;
    let mut out = Vec::new();
    tor.bootstrap(&mut out);
    // Bound: each pass answers the loads the last one asked for; LOAD_ROUNDS_MAX pass at most.
    for _ in 0..LOAD_ROUNDS_MAX {
        if tor.usable() {
            return Ok(format!(
                "ready {} {}",
                summary.archive_len, summary.valid_until_s
            ));
        }
        if let Some(Action::Failed { code, text }) = out
            .iter()
            .find(|action| matches!(action, Action::Failed { .. }))
        {
            return Err(format!("{code}: {text}"));
        }
        let keys: Vec<&'static str> = out
            .iter()
            .filter_map(|action| match action {
                Action::Load { key } => Some(*key),
                _ => None,
            })
            .collect();
        out.clear();
        for key in keys {
            let event = Event::Loaded {
                key: String::from(key),
                result: Ok(None),
            };
            tor.handle(now_ms, event, &mut out);
        }
    }
    Err(String::from("the client asked for more than it was given"))
}
