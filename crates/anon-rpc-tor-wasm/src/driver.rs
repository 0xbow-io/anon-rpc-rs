use alloc::boxed::Box;
use alloc::collections::VecDeque;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use anon_rpc_tor::rng::{Drbg, SEED_LEN};

use crate::bootstrap::{self, ARCHIVE_LEN_MAX, BootstrapError, Checked, Directory, Summary};
use crate::client::{Clock, Docs, Tor};
use crate::gateway::{ExchangeError, Gateway, Reading, Response, Route};
use crate::metadata::{self, MetadataError};

pub const ACTIONS_MAX: usize = anon_rpc_tor::client::OUTPUTS_MAX + 64;
pub const METADATA_TIMEOUT_MS: u64 = 30_000;
pub const ARCHIVE_TIMEOUT_MS: u64 = 180_000;
pub const CACHE_KEY: &str = "tor/bootstrap.zip";
pub const MS_PER_S: u64 = 1_000;

const _: () = assert!(ACTIONS_MAX >= 8);
const _: () = assert!(METADATA_TIMEOUT_MS < ARCHIVE_TIMEOUT_MS);

pub type StreamId = u32;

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
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Abandoned {
    Refused,
    Reset,
    Timeout,
    Exchange(ExchangeError),
    Metadata(MetadataError),
    NoBootstrap,
    NoArchiveLength,
    Directory(BootstrapError),
    Stale,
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

impl Opening {
    fn opened(self) -> Open {
        Open {
            stream: self.stream,
            deadline_ms: self.deadline_ms,
            reading: Reading::new(self.route),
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Source {
    Cache,
    Gateway { first: u16, tried: u16 },
}

#[derive(Debug)]
enum Step {
    Unpack { packed: Response, archive_len: u32 },
    Check { archive: Vec<u8> },
    Match { checked: Checked },
}

#[derive(Debug)]
enum Phase {
    Cache,
    Gateway(Probe),
    Verify {
        source: Source,
        step: Step,
    },
    Hand {
        directory: Directory,
        source: Source,
    },
    Tor(Box<Tor>),
    Done,
}

pub struct Driver {
    gateways: Vec<Gateway>,
    drbg: Drbg,
    origin_ms: u64,
    now_ms: u64,
    span_ms: u64,
    measured: Option<(&'static str, String)>,
    next_stream: StreamId,
    phase: Phase,
    handed: Option<Summary>,
    actions: VecDeque<Action>,
}

impl Driver {
    pub fn new(gateways: Vec<Gateway>, seed: &[u8; SEED_LEN], now_ms: u64) -> Self {
        assert!(!gateways.is_empty(), "a driver has a gateway");
        assert!(
            gateways.len() <= crate::gateway::GATEWAYS_MAX,
            "a driver has at most the gateway bound"
        );
        let mut driver = Self {
            gateways,
            drbg: Drbg::new(seed),
            origin_ms: now_ms,
            now_ms,
            span_ms: now_ms,
            measured: None,
            next_stream: 1,
            phase: Phase::Cache,
            handed: None,
            actions: VecDeque::new(),
        };
        driver.push(Action::Load { key: CACHE_KEY });
        driver
    }

    pub fn now_ms(&self) -> u64 {
        self.now_ms
    }

    pub fn handed(&self) -> Option<Summary> {
        self.handed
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
        if matches!(self.phase, Phase::Tor(_)) {
            if let Event::Stored { key, result } = &event
                && key == CACHE_KEY
            {
                return self.on_stored(key, *result);
            }
            return self.on_tor(self.now_ms, event);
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

    fn verify(&mut self, source: Source, step: Step) {
        self.phase = Phase::Verify { source, step };
        self.push(Action::WakeAt { at_ms: self.now_ms });
    }
}

impl Driver {
    fn on_loaded(&mut self, key: &str, result: Result<Option<Vec<u8>>, StorageError>) {
        if !matches!(self.phase, Phase::Cache) || key != CACHE_KEY {
            return;
        }
        match result {
            Ok(Some(archive)) => {
                self.span("cache", "loaded the stored directory");
                self.verify(Source::Cache, Step::Check { archive });
                return;
            }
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
        let stream = self.next_stream;
        self.next_stream = self.next_stream.checked_add(1).unwrap_or(StreamId::MAX);
        assert!(
            stream < StreamId::MAX,
            "a driver opens a bounded number of streams"
        );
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
        self.push(Action::Open { stream, gateway });
        self.push(Action::WakeAt { at_ms: deadline_ms });
    }

    fn on_opened(&mut self, stream: StreamId) {
        let Phase::Gateway(probe) = &self.phase else {
            return;
        };
        let Exchange::Opening(opening) = &probe.exchange else {
            return;
        };
        if opening.stream != stream {
            return;
        }
        let route = opening.route;
        let gateway = self.gateway_index(probe.first, probe.tried);
        let request = self
            .gateways
            .get(usize::from(gateway))
            .map(|gateway| gateway.request(route))
            .unwrap_or_default();
        let Phase::Gateway(probe) = &mut self.phase else {
            return;
        };
        let placeholder = Exchange::Opening(Opening {
            stream,
            route,
            deadline_ms: 0,
        });
        if let Exchange::Opening(opening) = core::mem::replace(&mut probe.exchange, placeholder) {
            probe.exchange = Exchange::Open(opening.opened());
        }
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
            Route::Metadata => {
                let metadata = metadata::parse(response.body()).map_err(Abandoned::Metadata)?;
                if metadata.demo {
                    let text = format!("gateway {gateway} says it is a demonstration instance");
                    self.log(Level::Warn, "gateway", text);
                }
                if !metadata.bootstrap {
                    return Err(Abandoned::NoBootstrap);
                }
                self.start(first, tried, Route::Archive);
            }
            Route::Archive => {
                let archive_len = response
                    .head
                    .decompressed_len
                    .and_then(|len| u32::try_from(len).ok())
                    .filter(|&len| len <= ARCHIVE_LEN_MAX)
                    .ok_or(Abandoned::NoArchiveLength)?;
                let step = Step::Unpack {
                    packed: response,
                    archive_len,
                };
                self.verify(Source::Gateway { first, tried }, step);
            }
        }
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
            let text = String::from("no gateway served a directory that verifies");
            self.fail("network-error", text);
            return;
        }
        self.start(first, next, Route::Metadata);
    }
}

impl Driver {
    fn on_tick(&mut self) {
        if !matches!(self.phase, Phase::Verify { .. } | Phase::Hand { .. }) {
            return;
        }
        match core::mem::replace(&mut self.phase, Phase::Done) {
            Phase::Verify { source, step } => self.step(source, step),
            Phase::Hand { directory, source } => self.hand_over(directory, source),
            phase => self.phase = phase,
        }
    }

    fn step(&mut self, source: Source, step: Step) {
        self.span_ms = self.now_ms;
        let done = match step {
            Step::Unpack {
                packed,
                archive_len,
            } => self.unpack(source, &packed, archive_len),
            Step::Check { archive } => self.check(source, archive),
            Step::Match { checked } => {
                let directory = checked.match_microdescs();
                let summary = directory.summary;
                let text = format!("matched {} microdescriptors", summary.microdescs);
                self.measured("directory", text);
                self.phase = Phase::Hand { directory, source };
                self.push(Action::WakeAt { at_ms: self.now_ms });
                Ok(())
            }
        };
        match (done, source) {
            (Ok(()), _) => {}
            (Err(abandoned), Source::Cache) => {
                let text = format!("the stored directory was refused: {abandoned:?}");
                self.log(Level::Warn, "cache", text);
                self.probe();
            }
            (Err(abandoned), Source::Gateway { first, tried }) => {
                self.next_gateway(first, tried, abandoned);
            }
        }
    }

    fn unpack(
        &mut self,
        source: Source,
        packed: &Response,
        archive_len: u32,
    ) -> Result<(), Abandoned> {
        let archive =
            bootstrap::unpack(packed.body(), archive_len).map_err(Abandoned::Directory)?;
        self.measured("directory", format!("unpacked {archive_len} bytes"));
        self.verify(source, Step::Check { archive });
        Ok(())
    }

    fn check(&mut self, source: Source, archive: Vec<u8>) -> Result<(), Abandoned> {
        let checked =
            bootstrap::check_consensus(archive, self.now_s()).map_err(Abandoned::Directory)?;
        let summary = checked.summary();
        if source == Source::Cache && !self.live(&summary) && !sim_canary!("accept-stale-cache") {
            return Err(Abandoned::Stale);
        }
        let text = format!("verified the consensus of {} relays", summary.relays);
        self.measured("directory", text);
        self.verify(source, Step::Match { checked });
        Ok(())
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
        let text = format!(
            "directory: {} relays, {} microdescriptors, {} authority certificates",
            summary.relays, summary.microdescs, summary.certs
        );
        self.log(Level::Info, "directory", text);
        assert!(self.handed.is_none(), "the directory is handed over once");
        self.handed = Some(summary);
        let gateway = match source {
            Source::Gateway { first, tried } => self.gateway_index(first, tried),
            Source::Cache => self.pick_gateway(),
        };
        let docs = Docs::of(&directory);
        if source != Source::Cache {
            self.push(Action::Store {
                key: CACHE_KEY,
                bytes: directory.into_archive(),
            });
        }
        let now_ms = self.now_ms;
        let clock = Clock {
            origin_ms: self.origin_ms,
            now_ms,
        };
        match Tor::start(docs, gateway, &mut self.drbg, clock, self.next_stream) {
            Ok(tor) => {
                let mut tor = Box::new(tor);
                let mut out = Vec::new();
                tor.bootstrap(&mut out);
                self.phase = Phase::Tor(tor);
                self.push_all(out);
            }
            Err(error) => self.fail(
                "internal-error",
                format!("the Tor configuration is invalid: {error:?}"),
            ),
        }
    }

    fn push_all(&mut self, actions: Vec<Action>) {
        for action in actions {
            if matches!(action, Action::Failed { .. }) {
                self.phase = Phase::Done;
            }
            self.push(action);
        }
    }

    fn on_tor(&mut self, now_ms: u64, event: Event) {
        let Phase::Tor(tor) = &mut self.phase else {
            return;
        };
        let mut out = Vec::new();
        tor.handle(now_ms, event, &mut out);
        self.push_all(out);
    }
}
