use alloc::boxed::Box;
use alloc::collections::VecDeque;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use anon_rpc_tor::rng::{Drbg, SEED_LEN};

use crate::bootstrap::{self, ARCHIVE_LEN_MAX, BootstrapError, Directory, Summary};
use crate::client::{Clock, Tor};
use crate::gateway::{ExchangeError, Gateway, Reading, Response, Route};
use crate::http::{FetchError, Request};
use crate::metadata::{self, MetadataError};
use crate::provider::Provider;

pub const ACTIONS_MAX: usize = anon_rpc_tor::client::OUTPUTS_MAX + 64;
pub const METADATA_TIMEOUT_MS: u64 = 30_000;
pub const ARCHIVE_TIMEOUT_MS: u64 = 180_000;
pub const CACHE_KEY: &str = "tor/bootstrap.zip";
pub const MS_PER_S: u64 = 1_000;
pub const HANDOVERS_MAX: usize = 1 + crate::gateway::GATEWAYS_MAX;

const _: () = assert!(ACTIONS_MAX >= 8);
const _: () = assert!(METADATA_TIMEOUT_MS < ARCHIVE_TIMEOUT_MS);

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
    Load {
        key: &'static str,
    },
    Store {
        key: &'static str,
        bytes: Vec<u8>,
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
struct Unpack {
    packed: Response,
    archive_len: u32,
    first: u16,
    tried: u16,
}

#[derive(Debug)]
enum Phase {
    Cache,
    Gateway(Probe),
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
    stored: Option<Directory>,
    handed: Option<Handed>,
    handovers: usize,
    usable: bool,
    actions: VecDeque<Action>,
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
            phase: Phase::Cache,
            stored: None,
            handed: None,
            handovers: 0,
            usable: false,
            actions: VecDeque::new(),
        };
        driver.push(Action::Load { key: CACHE_KEY });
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

    pub fn poll(&mut self) -> Option<Action> {
        self.actions.pop_front()
    }

    fn push(&mut self, action: Action) {
        assert!(
            self.actions.len() < ACTIONS_MAX,
            "the host drains actions after every event"
        );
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
        if matches!(self.phase, Phase::Tor { .. }) {
            if let Event::Stored { key, result } = &event
                && key == CACHE_KEY
            {
                return self.on_stored(key, *result);
            }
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
            Event::Stored { key, result } => self.on_stored(&key, result),
            Event::Fetch { call, .. } => self.push(Action::CallFailed {
                call,
                error: FetchError::Unavailable,
                text: String::from("Tor is not bootstrapped"),
            }),
            Event::Cancel { .. } | Event::Read { .. } => {}
        }
        self.check_deadline();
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
        if !matches!(self.phase, Phase::Cache) || key != CACHE_KEY {
            return;
        }
        match result {
            Ok(Some(archive)) => match bootstrap::open(archive) {
                Ok(directory)
                    if self.live(&directory.summary) || sim_canary!("accept-stale-cache") =>
                {
                    self.span("cache", "opened the stored directory");
                    self.stored = Some(directory);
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
            },
            Ok(None) => {}
            Err(StorageError) => {
                let text = String::from("storage refused the read");
                self.log(Level::Warn, "cache", text);
            }
        }
        self.probe();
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
        self.start(first, 0, Route::Metadata);
    }

    fn live(&self, summary: &Summary) -> bool {
        i64::try_from(self.now_s()).is_ok_and(|now_s| now_s < summary.valid_until_s)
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
            self.next_gateway(first, tried, abandoned);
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
        if let Some(directory) = self.stored.take() {
            self.hand_over(directory, Source::Cache { gateway });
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
        let (first, tried) = (probe.first, probe.tried);
        let elapsed_ms = self.now_ms - probe.started_ms;
        self.push(Action::Close { stream });
        let text = format!("the exchange ended after {elapsed_ms} ms");
        self.log(Level::Debug, "gateway", text);
        self.next_gateway(first, tried, abandoned);
    }

    fn next_gateway(&mut self, first: u16, tried: u16, abandoned: Abandoned) {
        let gateway = self.gateway_index(first, tried);
        let text = format!("gateway {gateway} abandoned: {abandoned:?}");
        self.log(Level::Warn, "gateway", text);
        let next = tried + 1;
        if usize::from(next) >= self.gateways.len() {
            let text = String::from("no gateway could bootstrap Tor");
            self.fail("network-error", text);
            return;
        }
        self.start(first, next, Route::Metadata);
    }
}

impl Driver {
    fn on_tick(&mut self) {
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
                self.hand_over(directory, source);
            }
            Err(error) => self.next_gateway(step.first, step.tried, Abandoned::Directory(error)),
        }
    }

    fn on_stored(&mut self, key: &str, result: Result<(), StorageError>) {
        if key == CACHE_KEY && result.is_err() {
            let text =
                String::from("storage refused the directory; the next start fetches it again");
            self.log(Level::Warn, "cache", text);
        }
    }

    fn hand_over(&mut self, directory: Directory, source: Source) {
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
        match Tor::start(
            directory,
            gateway,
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
        let Phase::Tor { tor, source } = &mut self.phase else {
            return;
        };
        let archive = match source {
            Source::Gateway { .. } => tor.take_archive(),
            Source::Cache { .. } => None,
        };
        if let Some(bytes) = archive {
            self.push(Action::Store {
                key: CACHE_KEY,
                bytes,
            });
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
                self.next_gateway(first, tried, Abandoned::Rejected);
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
    let mut tor = Tor::start(directory, 0, provider, &mut drbg, clock, 1)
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
