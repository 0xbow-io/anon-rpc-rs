use alloc::boxed::Box;
use alloc::collections::{BTreeMap, VecDeque};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec::Vec;
use core::net::SocketAddr;

use anon_rpc_tor::client::{
    BOOT_RESTARTS_MAX, Client, Component, Config, ConfigError, ConnId, Input, IsolationKey, Key,
    LinkTransport, OUTPUTS_MAX, Output, RequestId, Span, StorageError as TorStorageError,
    StreamId as TorStreamId, Target,
};
use anon_rpc_tor::path::guard::Now;
use anon_rpc_tor::path::state::decode_guards;
use anon_rpc_tor::rng::{Drbg, SEED_LEN};

use crate::bootstrap::{Directory, Part};
use crate::dirstore::{self, CERTS_KEY, CONSENSUS_KEY};
use crate::dirwrite::{Ids, Kept, Orphans, Writes};
use crate::driver::{Action, CallId, Event, Level, MS_PER_S, StorageError, StreamId};
use crate::head::{self, HEAD_LEN_MAX, Parsed};
use crate::http::{FetchError, Request, Scheme};
use crate::keys::Keys;
use crate::known::KnownChains;
use crate::provider::Provider;
use crate::pulse::{ANSWER_MS_MAX, Due, Pulse};
use crate::roots;
use crate::route::{Order, Router, call_failed};
use crate::wake::Wake;

pub const TUNNELS_MAX: usize = 64;
pub const CALLS_MAX: usize = 1_024;
pub const STREAMS_PER_CLIENT_MAX: StreamId = 1 << 24;
pub const GUARDS_KEY: &str = "tor/guards";
pub const CBT_KEY: &str = "tor/build-times";
pub const IDLE_MAX: usize = 16;
pub const IDLE_AGE_MS: u64 = 15_000;
pub const BROWSER_BOOT_RESTARTS_MAX: u32 = 0;
pub const ARCHIVE_PATHS_PCT: u32 = 95;
pub const TUNNEL_STALL_MS: u64 = 10_000;
const ANSWER_ROUNDS_MAX: usize = 65_536;
const STATUS_OK: u16 = 200;

type TorClient = Client<LinkTransport<'static, Provider>>;

enum Tunnel {
    Dialing { conn: ConnId, address: SocketAddr },
    Requested { conn: ConnId, head: Vec<u8> },
    Open { conn: ConnId },
}

impl Tunnel {
    fn conn(&self) -> ConnId {
        match self {
            Self::Dialing { conn, .. } | Self::Requested { conn, .. } | Self::Open { conn } => {
                *conn
            }
        }
    }
}

enum Reply {
    Loaded(Key, Result<Vec<u8>, TorStorageError>),
    Stored(Key, Result<(), TorStorageError>),
    Connected(ConnId, Vec<u8>),
    ConnectFailed(ConnId),
    Write(TorStreamId, Vec<u8>),
    Release(TorStreamId),
    Pace(TorStreamId),
    Read(TorStreamId, u64),
    Start(CallId),
    Open {
        call: CallId,
        isolation: u64,
        target: Target,
    },
}

pub(crate) struct Tor {
    client: TorClient,
    directory: Option<Directory>,
    writes: Writes,
    pulse: Pulse,
    router: Router,
    tunnels: BTreeMap<StreamId, Tunnel>,
    streams: BTreeMap<ConnId, StreamId>,
    unlinked: BTreeMap<StreamId, u64>,
    receiving: Option<ConnId>,
    keys: Keys,
    next_stream: StreamId,
    stream_end: StreamId,
    origin_ms: u64,
    ticked_ms: u64,
    due_ms: Option<u64>,
    usable: bool,
    ready: bool,
    replies: VecDeque<Reply>,
    wake: Wake,
    #[cfg(feature = "sim")]
    sim_replies: Vec<(Key, bool)>,
    #[cfg(feature = "sim")]
    sim_missing: Vec<Key>,
    #[cfg(feature = "sim")]
    sim_state_asks: usize,
}

fn storage_key(key: Key) -> Option<&'static str> {
    match key {
        Key::Guards => Some(GUARDS_KEY),
        Key::Cbt => Some(CBT_KEY),
        Key::Consensus | Key::AuthCerts | Key::Microdescs => None,
    }
}

fn readable_guards(bytes: &[u8]) -> bool {
    decode_guards(bytes).is_ok() || sim_canary!("wasm-corrupt-guards-block")
}

fn part(key: Key) -> Option<Part> {
    match key {
        Key::Consensus => Some(Part::Consensus),
        Key::AuthCerts => Some(Part::Certs),
        Key::Microdescs => Some(Part::Microdescs),
        Key::Guards | Key::Cbt => None,
    }
}

fn stored_key(key: Key) -> Option<&'static str> {
    match key {
        Key::Consensus => Some(CONSENSUS_KEY),
        Key::AuthCerts => Some(CERTS_KEY),
        Key::Microdescs | Key::Guards | Key::Cbt => None,
    }
}

fn document_key(key: &str) -> Option<Key> {
    match key {
        CONSENSUS_KEY => Some(Key::Consensus),
        CERTS_KEY => Some(Key::AuthCerts),
        _ => None,
    }
}

fn tor_key(key: &str) -> Option<Key> {
    match key {
        GUARDS_KEY => Some(Key::Guards),
        CBT_KEY => Some(Key::Cbt),
        _ => None,
    }
}

fn component(span: &Span) -> &'static str {
    match span.component {
        Component::Client => "client",
        Component::Boot => "boot",
        Component::Channel => "channel",
        Component::Circuit => "circuit",
        Component::Stream => "stream",
        Component::Fetch => "fetch",
        Component::Store => "store",
        Component::Onion => "onion",
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Clock {
    pub(crate) origin_ms: u64,
    pub(crate) now_ms: u64,
}

impl Clock {
    fn now(self) -> Now {
        assert!(
            self.now_ms >= self.origin_ms,
            "the clock starts at its origin"
        );
        Now {
            wall_s: self.now_ms / MS_PER_S,
            mono_ms: self.now_ms - self.origin_ms,
        }
    }
}

pub(crate) fn connect_request(address: SocketAddr) -> Vec<u8> {
    format!("CONNECT {address} HTTP/1.1\r\nHost: {address}\r\n\r\n").into_bytes()
}

impl core::fmt::Debug for Tor {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Tor")
            .field("tunnels", &self.tunnels.len())
            .field("usable", &self.usable)
            .field("ready", &self.ready)
            .finish_non_exhaustive()
    }
}

impl Tor {
    #[expect(
        clippy::trivially_copy_pass_by_ref,
        reason = "the TLS clients borrow the provider for the life of the bundle"
    )]
    pub(crate) fn start(
        directory: Directory,
        kept: (Kept, Orphans),
        pulse: Pulse,
        provider: &'static Provider,
        drbg: &mut Drbg,
        clock: Clock,
        next_stream: StreamId,
    ) -> Result<Self, ConfigError> {
        let client_seed: [u8; SEED_LEN] = drbg.array();
        let seed: [u8; SEED_LEN] = drbg.array();
        let ids = Ids::new(seed.first_chunk().copied().unwrap_or_default());
        let md_text = directory.part(Part::Microdescs);
        let md_len = u64::try_from(md_text.len()).unwrap_or(u64::MAX);
        let (kept, orphans) = kept;
        let first_paths_pct = if directory.is_archive() && !sim_canary!("wasm-trusts-part-archive")
        {
            ARCHIVE_PATHS_PCT
        } else {
            0
        };
        let writes = Writes::new(ids, kept, orphans, (md_len, Some(md_text)));
        let transport = LinkTransport::new(provider);
        let boot_restarts_max = if sim_canary!("wasm-waits-to-restart") {
            BOOT_RESTARTS_MAX
        } else {
            BROWSER_BOOT_RESTARTS_MAX
        };
        let config = Config {
            boot_restarts_max,
            first_paths_pct,
            ..Config::tor_network()
        };
        let client = Client::new(config, transport, &client_seed, clock.now())?;
        Ok(Self {
            client,
            directory: Some(directory),
            writes,
            pulse,
            router: Router::new(provider, Rc::new(KnownChains::default()), clock.now_ms),
            tunnels: BTreeMap::new(),
            streams: BTreeMap::new(),
            unlinked: BTreeMap::new(),
            receiving: None,
            keys: Keys::default(),
            next_stream,
            stream_end: next_stream.saturating_add(STREAMS_PER_CLIENT_MAX),
            origin_ms: clock.origin_ms,
            ticked_ms: clock.now_ms,
            due_ms: None,
            usable: false,
            ready: false,
            replies: VecDeque::new(),
            wake: Wake::default(),
            #[cfg(feature = "sim")]
            sim_replies: Vec::new(),
            #[cfg(feature = "sim")]
            sim_missing: Vec::new(),
            #[cfg(feature = "sim")]
            sim_state_asks: 0,
        })
    }

    pub(crate) fn bootstrap(&mut self, out: &mut Vec<Action>) {
        self.writes.start(out);
        self.feed(Input::Bootstrap, out);
        self.answer(out);
        self.settle_wake(out);
    }

    pub(crate) fn usable(&self) -> bool {
        self.usable
    }

    pub(crate) fn orphans(&self) -> Orphans {
        self.writes.orphans()
    }

    pub(crate) fn on_archive(&self) -> bool {
        self.writes.on_archive()
    }

    pub(crate) fn on_usable(&mut self, out: &mut Vec<Action>) {
        let parts = self.directory.take().and_then(|directory| {
            let rewrite = sim_canary!("wasm-dir-rewrites-stored");
            (directory.is_archive() || rewrite).then(|| directory.into_documents())
        });
        let whole = self.client.has_every_microdesc();
        self.writes.on_usable(parts, whole, out);
        self.take_writes();
    }

    #[cfg(feature = "sim")]
    pub(crate) fn sim_output(&mut self, now_ms: u64, output: Output, out: &mut Vec<Action>) {
        self.ticked_ms = self.ticked_ms.max(now_ms);
        self.on_output(output, out);
        self.answer(out);
        self.settle_wake(out);
    }

    #[cfg(feature = "sim")]
    pub(crate) fn take_sim_replies(&mut self) -> Vec<(Key, bool)> {
        core::mem::take(&mut self.sim_replies)
    }

    #[cfg(feature = "sim")]
    pub(crate) fn take_sim_state_asks(&mut self) -> usize {
        core::mem::take(&mut self.sim_state_asks)
    }

    #[cfg(feature = "sim")]
    pub(crate) fn sim_missing(&self) -> &[Key] {
        &self.sim_missing
    }

    #[cfg(feature = "sim")]
    pub(crate) fn sim_reload_asked(&self) -> bool {
        self.writes.reload_asked()
    }

    fn take_writes(&mut self) {
        for (key, result) in self.writes.take_replies() {
            #[cfg(feature = "sim")]
            self.sim_replies.push((key, result.is_ok()));
            self.replies.push_back(Reply::Stored(key, result));
        }
    }

    pub(crate) fn close_all(&mut self, out: &mut Vec<Action>) {
        for stream in self.tunnels.keys() {
            out.push(Action::Close { stream: *stream });
        }
        self.tunnels.clear();
        self.streams.clear();
        self.unlinked.clear();
        self.router.close_all(out);
    }

    pub(crate) fn handle(&mut self, now_ms: u64, event: Event, out: &mut Vec<Action>) {
        let tick = event == Event::Tick;
        if tick {
            self.wake.fired();
        }
        if now_ms > self.ticked_ms || tick {
            self.ticked_ms = self.ticked_ms.max(now_ms);
            self.router.now_ms = self.ticked_ms;
            self.wake.ticked(self.ticked_ms);
            let now = self.clock(self.ticked_ms).now();
            self.feed(Input::Tick { now }, out);
            self.drop_unlinked(out);
            self.check_pulse(out);
        }
        match event {
            Event::Tick if self.usable && self.router.roots.is_none() => self.load_roots(out),
            Event::Tick => {}
            Event::Opened { stream } => self.on_opened(stream, out),
            Event::OpenFailed { stream } | Event::Ended { stream } | Event::Reset { stream } => {
                self.on_lost(stream, out);
            }
            Event::Received { stream, bytes } => self.on_received(stream, &bytes, out),
            Event::Loaded { key, result } => self.on_loaded(&key, result, out),
            Event::Stored { key, result } => {
                if result.is_err() && sim_canary!("wasm-store-failure-blocks") {
                    self.usable = false;
                }
                if let Some(key) = tor_key(&key) {
                    let result = result.map_err(|StorageError| TorStorageError::AccessFailed);
                    self.feed(Input::Stored { key, result }, out);
                } else if self.writes.on_stored(&key, result.is_ok(), out) {
                    self.take_writes();
                }
            }
            Event::Fetch {
                call,
                request,
                isolation,
            } => match request {
                Ok(request) => self.fetch(call, request, isolation, out),
                Err(error) => call_failed(call, error, out),
            },
            Event::Cancel { call } => self.router.cancel(call, out),
            Event::Read { call, bytes } => self.router.read(call, bytes, out),
        }
        if tick || self.due_ms.is_some_and(|at_ms| self.ticked_ms >= at_ms) {
            self.router.tick(out);
        }
        self.take_orders();
        self.answer(out);
        self.settle_wake(out);
    }

    fn settle_wake(&mut self, out: &mut Vec<Action>) {
        self.due_ms = self.router.wake_ms();
        let unlinked_ms = self.unlinked.first_key_value().map(|(_, &at_ms)| at_ms);
        let due_ms = [self.due_ms, unlinked_ms, self.pulse.wake_ms()]
            .into_iter()
            .flatten()
            .min();
        if let Some(at_ms) = self.wake.settle(due_ms) {
            out.push(Action::WakeAt { at_ms });
        }
    }

    fn on_loaded(
        &mut self,
        key: &str,
        result: Result<Option<Vec<u8>>, StorageError>,
        out: &mut Vec<Action>,
    ) {
        if dirstore::md_index(key).is_some() {
            if let Some(text) = self.writes.on_loaded(key, result.ok().flatten()) {
                let result = if text.is_empty() {
                    Err(TorStorageError::Missing)
                } else {
                    Ok(text)
                };
                self.replies
                    .push_back(Reply::Loaded(Key::Microdescs, result));
            }
            return;
        }
        if let Some(key) = tor_key(key).or_else(|| document_key(key)) {
            let result = match result {
                Ok(Some(bytes)) if key == Key::Guards && !readable_guards(&bytes) => {
                    out.push(Action::Log {
                        level: Level::Warn,
                        span: "client",
                        text: String::from("the stored guards don't decode; choosing new ones"),
                    });
                    Err(TorStorageError::Missing)
                }
                Ok(Some(bytes)) => Ok(bytes),
                Ok(None) => Err(TorStorageError::Missing),
                Err(StorageError) => Err(TorStorageError::AccessFailed),
            };
            self.replies.push_back(Reply::Loaded(key, result));
        }
    }

    fn clock(&self, now_ms: u64) -> Clock {
        Clock {
            origin_ms: self.origin_ms,
            now_ms,
        }
    }

    fn feed(&mut self, input: Input<'_>, out: &mut Vec<Action>) {
        self.client.handle(input);
        for _ in 0..OUTPUTS_MAX {
            let Some(output) = self.client.poll_output() else {
                break;
            };
            self.on_output(output, out);
        }
        assert!(
            self.client.poll_output().is_none(),
            "the client holds at most OUTPUTS_MAX outputs"
        );
        if self.usable && !self.ready && self.client.has_open_guard_channel() {
            self.ready = true;
            out.push(Action::Ready);
        }
    }
}

impl Tor {
    fn answer(&mut self, out: &mut Vec<Action>) {
        for _ in 0..ANSWER_ROUNDS_MAX {
            let Some(reply) = self.replies.pop_front() else {
                return;
            };
            self.answer_one(reply, out);
        }
        assert!(self.replies.is_empty(), "replies stay under their bound");
    }

    fn answer_one(&mut self, reply: Reply, out: &mut Vec<Action>) {
        match reply {
            Reply::Loaded(key, result) => self.feed(Input::Loaded { key, result }, out),
            Reply::Stored(key, result) => self.feed(Input::Stored { key, result }, out),
            Reply::Connected(conn, early) => {
                self.feed(Input::Connected { conn }, out);
                if !early.is_empty() {
                    self.receive(conn, &early, out);
                }
            }
            Reply::ConnectFailed(conn) => self.feed(Input::ConnectFailed { conn }, out),
            Reply::Write(stream, bytes) => self.feed(
                Input::Write {
                    stream,
                    bytes: &bytes,
                },
                out,
            ),
            Reply::Release(stream) => self.feed(Input::Release { stream }, out),
            Reply::Pace(stream) => self.feed(Input::Pace { stream }, out),
            Reply::Read(stream, bytes) => self.feed(Input::Read { stream, bytes }, out),
            Reply::Start(call) => {
                self.router.start(call, out);
                self.take_orders();
            }
            Reply::Open {
                call,
                isolation,
                target,
            } => self.feed(
                Input::Open {
                    request: RequestId(u64::from(call)),
                    isolation: IsolationKey(isolation),
                    target: &target,
                },
                out,
            ),
        }
    }

    fn on_output(&mut self, output: Output, out: &mut Vec<Action>) {
        match output {
            Output::Connect { conn, address } => self.connect(conn, address, out),
            Output::Send { conn, bytes } => {
                let stream = self.streams.get(&conn).copied();
                if let Some(stream) = stream
                    .filter(|stream| matches!(self.tunnels.get(stream), Some(Tunnel::Open { .. })))
                {
                    self.pulse.sent(self.ticked_ms);
                    out.push(Action::Write { stream, bytes });
                }
            }
            Output::Close { conn } => {
                if let Some(stream) = self.streams.remove(&conn) {
                    self.tunnels.remove(&stream);
                    self.unlinked.remove(&stream);
                    out.push(Action::Close { stream });
                }
            }
            Output::WakeAt { now_ms } => self.wake.client(self.origin_ms.saturating_add(now_ms)),
            Output::Load { key } => self.load(key, out),
            Output::Store { key, bytes } => {
                if let Some(name) = storage_key(key) {
                    #[cfg(feature = "sim")]
                    let Some(bytes) = ({
                        self.sim_state_asks += 1;
                        self.writes.sim_hold_state(name, bytes)
                    }) else {
                        return;
                    };
                    out.push(Action::Store { key: name, bytes });
                } else {
                    self.writes.client_store(key, bytes, out);
                    self.take_writes();
                }
            }
            Output::Append {
                key,
                offset_bytes,
                bytes,
            } => {
                self.writes.client_append(key, offset_bytes, bytes, out);
                self.take_writes();
            }
            Output::Progress { text } => out.push(Action::Log {
                level: Level::Info,
                span: "progress",
                text,
            }),
            Output::Span(span) => {
                if (span.component, span.event) == (Component::Channel, "open") {
                    self.linked();
                }
                out.push(span_log(&span));
            }
            Output::Bootstrapped => self.usable = true,
            Output::Failed {
                request: None,
                kind,
                detail,
            } => self.failed(kind.name(), &detail, out),
            other => self.on_call_output(other, out),
        }
    }

    fn failed(&mut self, kind: &str, detail: &str, out: &mut Vec<Action>) {
        let text = format!("{kind}: {detail}");
        if self.usable {
            out.push(Action::Log {
                level: Level::Warn,
                span: "client",
                text,
            });
        } else {
            out.push(Action::Failed {
                code: "network-error",
                text,
            });
        }
    }

    fn load(&mut self, key: Key, out: &mut Vec<Action>) {
        if let Some(name) = storage_key(key) {
            return out.push(Action::Load { key: name });
        }
        let held = part(key)
            .zip(self.directory.as_mut())
            .map(|(part, directory)| directory.take(part))
            .filter(|bytes| !bytes.is_empty());
        match held {
            Some(bytes) => self.replies.push_back(Reply::Loaded(key, Ok(bytes))),
            None if key == Key::Microdescs => self.writes.reload(out),
            None if stored_key(key).is_some() && !sim_canary!("wasm-dir-refetches-stored") => {
                if let Some(name) = stored_key(key) {
                    out.push(Action::Load { key: name });
                }
            }
            None => {
                #[cfg(feature = "sim")]
                self.sim_missing.push(key);
                self.replies
                    .push_back(Reply::Loaded(key, Err(TorStorageError::Missing)));
            }
        }
    }
}

fn span_log(span: &Span) -> Action {
    let text = if span.detail.is_empty() {
        format!("{} in {} ms", span.event, span.elapsed_ms)
    } else {
        format!("{} {} in {} ms", span.event, span.detail, span.elapsed_ms)
    };
    Action::Log {
        level: Level::Info,
        span: component(span),
        text,
    }
}

impl Tor {
    fn connect(&mut self, conn: ConnId, address: SocketAddr, out: &mut Vec<Action>) {
        if self.tunnels.len() >= TUNNELS_MAX {
            self.replies.push_back(Reply::ConnectFailed(conn));
            return;
        }
        let stream = self.next_stream;
        assert!(
            stream < self.stream_end,
            "a client opens a bounded number of streams"
        );
        self.next_stream += 1;
        self.tunnels
            .insert(stream, Tunnel::Dialing { conn, address });
        self.streams.insert(conn, stream);
        if !sim_canary!("wasm-tunnel-waits") {
            self.unlinked
                .insert(stream, self.ticked_ms.saturating_add(TUNNEL_STALL_MS));
        }
        self.pulse.sent(self.ticked_ms);
        out.push(Action::Open {
            stream,
            gateway: self.pulse.gateway,
            tunnel: true,
        });
    }

    fn receive(&mut self, conn: ConnId, bytes: &[u8], out: &mut Vec<Action>) {
        self.receiving = Some(conn);
        self.feed(Input::Received { conn, bytes }, out);
        self.receiving = None;
    }

    fn linked(&mut self) {
        let stream = self.receiving.and_then(|conn| self.streams.get(&conn));
        if let Some(stream) = stream {
            self.unlinked.remove(stream);
        }
    }

    fn drop_unlinked(&mut self, out: &mut Vec<Action>) {
        for _ in 0..TUNNELS_MAX {
            let Some((&stream, &at_ms)) = self.unlinked.first_key_value() else {
                return;
            };
            if at_ms > self.ticked_ms {
                return;
            }
            out.push(Action::Log {
                level: Level::Warn,
                span: "channel",
                text: format!("a relay's handshake took over {TUNNEL_STALL_MS} ms"),
            });
            self.unlinked.remove(&stream);
            self.on_lost(stream, out);
        }
    }

    fn check_pulse(&mut self, out: &mut Vec<Action>) {
        let busy = !self.usable || !self.router.is_idle();
        match self.pulse.due(self.ticked_ms, busy) {
            Some(Due::Ask) => {
                let stream = self.next_stream;
                assert!(
                    stream < self.stream_end,
                    "a client opens a bounded number of streams"
                );
                self.next_stream += 1;
                self.pulse.asked(stream, self.ticked_ms);
                out.push(Action::Open {
                    stream,
                    gateway: self.pulse.gateway,
                    tunnel: false,
                });
            }
            Some(Due::HangUp { stream }) => {
                out.push(Action::Log {
                    level: Level::Warn,
                    span: "gateway",
                    text: format!("no answer in {ANSWER_MS_MAX} ms; dialing it again"),
                });
                out.push(Action::Close { stream });
                out.push(Action::HangUp {
                    gateway: self.pulse.gateway,
                });
            }
            None => {}
        }
    }

    fn on_opened(&mut self, stream: StreamId, out: &mut Vec<Action>) {
        if let Some(request) = self.pulse.request(stream) {
            let bytes = request.to_vec();
            out.push(Action::Write { stream, bytes });
            return out.push(Action::CloseWrite { stream });
        }
        let Some(Tunnel::Dialing { conn, address }) = self.tunnels.get(&stream) else {
            return;
        };
        let (conn, address) = (*conn, *address);
        self.tunnels.insert(
            stream,
            Tunnel::Requested {
                conn,
                head: Vec::new(),
            },
        );
        out.push(Action::Write {
            stream,
            bytes: connect_request(address),
        });
    }

    fn on_lost(&mut self, stream: StreamId, out: &mut Vec<Action>) {
        let Some(tunnel) = self.tunnels.remove(&stream) else {
            return;
        };
        let conn = tunnel.conn();
        self.streams.remove(&conn);
        self.unlinked.remove(&stream);
        out.push(Action::Close { stream });
        match tunnel {
            Tunnel::Open { .. } => self.feed(Input::Closed { conn }, out),
            Tunnel::Dialing { .. } | Tunnel::Requested { .. } => {
                self.replies.push_back(Reply::ConnectFailed(conn));
            }
        }
    }

    fn on_received(&mut self, stream: StreamId, bytes: &[u8], out: &mut Vec<Action>) {
        if let Some(stream) = self.pulse.heard() {
            out.push(Action::Close { stream });
        }
        match self.tunnels.get_mut(&stream) {
            Some(Tunnel::Open { conn }) => {
                let conn = *conn;
                self.receive(conn, bytes, out);
            }
            Some(Tunnel::Requested { conn, head }) => {
                let conn = *conn;
                if head.len() + bytes.len() > HEAD_LEN_MAX {
                    return self.on_lost(stream, out);
                }
                head.extend_from_slice(bytes);
                match head::parse(head) {
                    Ok(Parsed::Partial) => {}
                    Ok(Parsed::Complete {
                        head: parsed,
                        head_len,
                    }) if parsed.status == STATUS_OK || sim_canary!("ignore-connect-status") => {
                        let early = head
                            .get(usize::from(head_len)..)
                            .unwrap_or_default()
                            .to_vec();
                        self.tunnels.insert(stream, Tunnel::Open { conn });
                        self.replies.push_back(Reply::Connected(conn, early));
                    }
                    Ok(Parsed::Complete { .. }) | Err(_) => self.on_lost(stream, out),
                }
            }
            Some(Tunnel::Dialing { .. }) | None => {}
        }
    }
}

impl Tor {
    fn fetch(
        &mut self,
        call: CallId,
        request: Box<Request>,
        isolation: Option<String>,
        out: &mut Vec<Action>,
    ) {
        if self.router.is_full(call) {
            return call_failed(call, FetchError::Busy, out);
        }
        if request.scheme == Scheme::Https && self.router.roots.is_none() {
            self.load_roots(out);
        }
        let isolation = self.keys.id(isolation);
        self.router.fetch(call, request, isolation, out);
    }

    fn take_orders(&mut self) {
        // Bound: each turn moves one order; the router's orders come from this turn's calls and streams.
        while let Some(order) = self.router.take_order() {
            let reply = match order {
                Order::Open {
                    call,
                    isolation,
                    host,
                    port,
                } => Reply::Open {
                    call,
                    isolation,
                    target: Target { host, port },
                },
                Order::Start(call) => Reply::Start(call),
                Order::Write(stream, bytes) => Reply::Write(stream, bytes),
                Order::Release(stream) => Reply::Release(stream),
                Order::Pace(stream) => Reply::Pace(stream),
                Order::Read(stream, bytes) => Reply::Read(stream, bytes),
            };
            self.replies.push_back(reply);
        }
    }

    fn load_roots(&mut self, out: &mut Vec<Action>) {
        let roots = roots::mozilla();
        out.push(Action::Log {
            level: Level::Info,
            span: "fetch",
            text: format!("{} web roots", roots.prepared_roots().len()),
        });
        self.router.roots = Some(roots);
    }

    fn on_call_output(&mut self, output: Output, out: &mut Vec<Action>) {
        match output {
            Output::Opened { request, stream } => match CallId::try_from(request.0) {
                Ok(call) => self.router.opened(call, stream, out),
                Err(_) => self.replies.push_back(Reply::Release(stream)),
            },
            Output::Connected { stream } => self.router.connected(stream),
            Output::Data { stream, bytes } => self.router.data(stream, &bytes, out),
            Output::Ended { stream, kind } => self.router.ended(stream, kind, out),
            Output::Failed {
                request: Some(request),
                kind,
                ..
            } => {
                if let Ok(call) = CallId::try_from(request.0) {
                    self.router.refused(call, kind, out);
                }
            }
            _ => return,
        }
        self.take_orders();
    }
}
