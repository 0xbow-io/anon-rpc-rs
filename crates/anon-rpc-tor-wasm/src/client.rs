use alloc::collections::{BTreeMap, VecDeque};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use core::net::SocketAddr;

use anon_rpc_tor::client::{
    BOOT_RESTARTS_MAX, Client, Component, Config, ConfigError, ConnId, Input, IsolationKey, Key,
    LinkTransport, OUTPUTS_MAX, Output, RequestId, Span, StorageError as TorStorageError,
    StreamId as TorStreamId, Target,
};
use anon_rpc_tor::path::guard::Now;
use anon_rpc_tor::rng::{Drbg, SEED_LEN};
use tls_client::roots::Roots;

use crate::bootstrap::Directory;
use crate::driver::{Action, CallId, Event, Level, MS_PER_S, StorageError, StreamId};
use crate::head::{self, HEAD_LEN_MAX, Parsed};
use crate::http::{Exchange, FetchError, Request, Scheme, Step, Wire};
use crate::known::KnownChains;
use crate::provider::Provider;
use crate::roots;
use crate::wake::Wake;

pub const TUNNELS_MAX: usize = 64;
pub const CALLS_MAX: usize = 1_024;
pub const ISOLATION_KEYS_MAX: usize = 4_096;
pub const STREAMS_PER_CLIENT_MAX: StreamId = 1 << 24;
pub const GUARDS_KEY: &str = "tor/guards";
pub const CBT_KEY: &str = "tor/build-times";
pub const IDLE_MAX: usize = 16;
pub const IDLE_AGE_MS: u64 = 15_000;
pub const BROWSER_BOOT_RESTARTS_MAX: u32 = 0;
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
    Document(Key),
    Stored(Key),
    Connected(ConnId, Vec<u8>),
    ConnectFailed(ConnId),
    Write(TorStreamId, Vec<u8>),
    Release(TorStreamId),
    Start(CallId),
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Origin {
    isolation: u64,
    scheme: Scheme,
    host: String,
    port: u16,
}

impl Origin {
    fn of(request: &Request, isolation: IsolationKey) -> Self {
        Self {
            isolation: isolation.0,
            scheme: request.scheme,
            host: request.host.clone(),
            port: request.port,
        }
    }
}

struct Idle {
    origin: Origin,
    wire: Wire,
    since_ms: u64,
}

struct Call {
    origin: Origin,
    exchange: Exchange,
    stream: Option<TorStreamId>,
    started_ms: u64,
    opened_ms: Option<u64>,
    secured_ms: Option<u64>,
    head_ms: Option<u64>,
    body_bytes: u64,
}

pub(crate) struct Tor {
    client: TorClient,
    directory: Option<Directory>,
    fetched_documents: bool,
    gateway: u16,
    provider: &'static Provider,
    roots: Option<Arc<Roots>>,
    known: Rc<KnownChains>,
    tunnels: BTreeMap<StreamId, Tunnel>,
    streams: BTreeMap<ConnId, StreamId>,
    calls: BTreeMap<CallId, Call>,
    call_streams: BTreeMap<TorStreamId, CallId>,
    idle: BTreeMap<TorStreamId, Idle>,
    isolation_keys: BTreeMap<String, u64>,
    next_stream: StreamId,
    stream_end: StreamId,
    origin_ms: u64,
    ticked_ms: u64,
    usable: bool,
    ready: bool,
    replies: VecDeque<Reply>,
    wake: Wake,
}

fn storage_key(key: Key) -> Option<&'static str> {
    match key {
        Key::Guards => Some(GUARDS_KEY),
        Key::Cbt => Some(CBT_KEY),
        Key::Consensus | Key::AuthCerts | Key::Microdescs => None,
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

fn stage(elapsed_ms: Option<u64>) -> String {
    elapsed_ms.map_or_else(
        || String::from("-"),
        |elapsed_ms| format!("{elapsed_ms} ms"),
    )
}

impl core::fmt::Debug for Tor {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Tor")
            .field("tunnels", &self.tunnels.len())
            .field("calls", &self.calls.len())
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
        gateway: u16,
        provider: &'static Provider,
        drbg: &mut Drbg,
        clock: Clock,
        next_stream: StreamId,
    ) -> Result<Self, ConfigError> {
        let client_seed: [u8; SEED_LEN] = drbg.array();
        let transport = LinkTransport::new(provider);
        let boot_restarts_max = if sim_canary!("wasm-waits-to-restart") {
            BOOT_RESTARTS_MAX
        } else {
            BROWSER_BOOT_RESTARTS_MAX
        };
        let config = Config {
            boot_restarts_max,
            ..Config::tor_network()
        };
        let client = Client::new(config, transport, &client_seed, clock.now())?;
        Ok(Self {
            client,
            directory: Some(directory),
            fetched_documents: false,
            gateway,
            provider,
            roots: None,
            known: Rc::new(KnownChains::default()),
            tunnels: BTreeMap::new(),
            streams: BTreeMap::new(),
            calls: BTreeMap::new(),
            call_streams: BTreeMap::new(),
            idle: BTreeMap::new(),
            isolation_keys: BTreeMap::new(),
            next_stream,
            stream_end: next_stream.saturating_add(STREAMS_PER_CLIENT_MAX),
            origin_ms: clock.origin_ms,
            ticked_ms: clock.now_ms,
            usable: false,
            ready: false,
            replies: VecDeque::new(),
            wake: Wake::default(),
        })
    }

    pub(crate) fn bootstrap(&mut self, out: &mut Vec<Action>) {
        self.feed(Input::Bootstrap, out);
        self.answer(out);
        self.settle_wake(out);
    }

    pub(crate) fn usable(&self) -> bool {
        self.usable
    }

    pub(crate) fn take_archive(&mut self) -> Option<Vec<u8>> {
        let directory = self.directory.take()?;
        let whole = !self.fetched_documents && self.client.has_every_microdesc();
        whole.then(|| directory.into_archive())
    }

    pub(crate) fn close_all(&mut self, out: &mut Vec<Action>) {
        for stream in self.tunnels.keys() {
            out.push(Action::Close { stream: *stream });
        }
        self.tunnels.clear();
        self.streams.clear();
        self.idle.clear();
        let calls = core::mem::take(&mut self.calls);
        for call in calls.into_keys() {
            out.push(Action::CallFailed {
                call,
                error: FetchError::Unavailable,
                text: String::from("the Tor client stopped"),
            });
        }
    }

    pub(crate) fn handle(&mut self, now_ms: u64, event: Event, out: &mut Vec<Action>) {
        if event == Event::Tick {
            self.wake.fired();
        }
        if now_ms > self.ticked_ms || event == Event::Tick {
            self.ticked_ms = self.ticked_ms.max(now_ms);
            self.wake.ticked(self.ticked_ms);
            let now = self.clock(self.ticked_ms).now();
            self.feed(Input::Tick { now }, out);
        }
        match event {
            Event::Tick if self.usable && self.roots.is_none() => self.load_roots(out),
            Event::Tick => self.expire_idle(),
            Event::Opened { stream } => self.on_opened(stream, out),
            Event::OpenFailed { stream } | Event::Ended { stream } | Event::Reset { stream } => {
                self.on_lost(stream, out);
            }
            Event::Received { stream, bytes } => self.on_received(stream, &bytes, out),
            Event::Loaded { key, result } => self.on_loaded(&key, result),
            Event::Stored { key, result } => {
                if let Some(key) = tor_key(&key) {
                    let result = result.map_err(|StorageError| TorStorageError::AccessFailed);
                    self.feed(Input::Stored { key, result }, out);
                }
            }
            Event::Fetch {
                call,
                request,
                isolation,
            } => match request {
                Ok(request) => self.fetch(call, &request, isolation, out),
                Err(error) => call_failed(call, error, out),
            },
            Event::Cancel { call } => self.finish(call),
        }
        self.expire_handshakes(out);
        self.answer(out);
        self.settle_wake(out);
    }

    fn expire_handshakes(&mut self, out: &mut Vec<Action>) {
        let now_ms = self.ticked_ms;
        let stalled: Vec<CallId> = self
            .calls
            .iter()
            .filter(|(_, entry)| {
                entry
                    .exchange
                    .stall_at_ms()
                    .is_some_and(|at_ms| now_ms >= at_ms)
            })
            .map(|(call, _)| *call)
            .collect();
        for call in stalled {
            let mut steps = Vec::new();
            if let Some(entry) = self.calls.get_mut(&call) {
                entry.exchange.expire(now_ms, &mut steps);
            }
            self.apply(call, steps, out);
        }
    }

    fn settle_wake(&mut self, out: &mut Vec<Action>) {
        let stall_ms = self
            .calls
            .values()
            .filter_map(|entry| entry.exchange.stall_at_ms())
            .min();
        if let Some(at_ms) = self.wake.settle(stall_ms) {
            out.push(Action::WakeAt { at_ms });
        }
    }

    fn on_loaded(&mut self, key: &str, result: Result<Option<Vec<u8>>, StorageError>) {
        if let Some(key) = tor_key(key) {
            let result = match result {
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

fn document(directory: Option<&Directory>, key: Key) -> Result<&[u8], TorStorageError> {
    let directory = directory.ok_or(TorStorageError::Missing)?;
    let bytes = match key {
        Key::Consensus => directory.consensus(),
        Key::AuthCerts => directory.certs(),
        Key::Microdescs => directory.microdescs(),
        Key::Guards | Key::Cbt => &[],
    };
    if bytes.is_empty() {
        return Err(TorStorageError::Missing);
    }
    Ok(bytes)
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
            Reply::Document(key) => {
                let result = document(self.directory.as_ref(), key).map(<[u8]>::to_vec);
                self.feed(Input::Loaded { key, result }, out);
            }
            Reply::Stored(key) => self.feed(
                Input::Stored {
                    key,
                    result: Ok(()),
                },
                out,
            ),
            Reply::Connected(conn, early) => {
                self.feed(Input::Connected { conn }, out);
                if !early.is_empty() {
                    self.feed(
                        Input::Received {
                            conn,
                            bytes: &early,
                        },
                        out,
                    );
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
            Reply::Start(call) => {
                let mut steps = Vec::new();
                if let Some(entry) = self.calls.get_mut(&call) {
                    entry.exchange.start(&mut steps);
                }
                self.apply(call, steps, out);
            }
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
                    out.push(Action::Write { stream, bytes });
                }
            }
            Output::Close { conn } => {
                if let Some(stream) = self.streams.remove(&conn) {
                    self.tunnels.remove(&stream);
                    out.push(Action::Close { stream });
                }
            }
            Output::WakeAt { now_ms } => self.wake.client(self.origin_ms.saturating_add(now_ms)),
            Output::Load { key } => self.load(key, out),
            Output::Store { key, bytes } => {
                if let Some(name) = storage_key(key) {
                    out.push(Action::Store { key: name, bytes });
                } else {
                    self.fetched_documents = true;
                    self.replies.push_back(Reply::Stored(key));
                }
            }
            Output::Append { key, .. } => {
                self.fetched_documents = true;
                self.replies.push_back(Reply::Stored(key));
            }
            Output::Progress { text } => out.push(Action::Log {
                level: Level::Info,
                span: "progress",
                text,
            }),
            Output::Span(span) => out.push(span_log(&span)),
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
        match storage_key(key) {
            Some(name) => out.push(Action::Load { key: name }),
            None => self.replies.push_back(Reply::Document(key)),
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
        out.push(Action::Open {
            stream,
            gateway: self.gateway,
            tunnel: true,
        });
    }

    fn on_opened(&mut self, stream: StreamId, out: &mut Vec<Action>) {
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
        out.push(Action::Close { stream });
        match tunnel {
            Tunnel::Open { .. } => self.feed(Input::Closed { conn }, out),
            Tunnel::Dialing { .. } | Tunnel::Requested { .. } => {
                self.replies.push_back(Reply::ConnectFailed(conn));
            }
        }
    }

    fn on_received(&mut self, stream: StreamId, bytes: &[u8], out: &mut Vec<Action>) {
        match self.tunnels.get_mut(&stream) {
            Some(Tunnel::Open { conn }) => {
                let conn = *conn;
                self.feed(Input::Received { conn, bytes }, out);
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
        request: &Request,
        isolation: Option<String>,
        out: &mut Vec<Action>,
    ) {
        if self.calls.len() >= CALLS_MAX || self.calls.contains_key(&call) {
            return call_failed(call, FetchError::Busy, out);
        }
        if request.scheme == Scheme::Https && self.roots.is_none() {
            self.load_roots(out);
        }
        let Some(isolation) = self.isolation_key(isolation) else {
            return call_failed(call, FetchError::Busy, out);
        };
        let origin = Origin::of(request, isolation);
        if let Some((stream, wire)) = self.take_idle(&origin) {
            return match Exchange::resume(wire, request) {
                Ok(exchange) => self.resume(call, origin, stream, exchange),
                Err(error) => {
                    self.replies.push_back(Reply::Release(stream));
                    call_failed(call, error, out);
                }
            };
        }
        let wall_s = self.ticked_ms / MS_PER_S;
        let memo = KnownChains::memo(&self.known, isolation.0, &request.host, request.port);
        let trust = self.roots.as_ref().map(|roots| (roots, memo));
        let exchange = match Exchange::new(request, self.provider, trust, wall_s) {
            Ok(exchange) => exchange,
            Err(error) => return call_failed(call, error, out),
        };
        self.calls.insert(
            call,
            Call {
                origin,
                exchange,
                stream: None,
                started_ms: self.ticked_ms,
                opened_ms: None,
                secured_ms: None,
                head_ms: None,
                body_bytes: 0,
            },
        );
        let target = Target {
            host: request.host.clone(),
            port: request.port,
        };
        let request = RequestId(u64::from(call));
        self.feed(
            Input::Open {
                request,
                isolation,
                target: &target,
            },
            out,
        );
    }

    fn resume(&mut self, call: CallId, origin: Origin, stream: TorStreamId, exchange: Exchange) {
        let now_ms = self.ticked_ms;
        self.call_streams.insert(stream, call);
        self.calls.insert(
            call,
            Call {
                origin,
                exchange,
                stream: Some(stream),
                started_ms: now_ms,
                opened_ms: Some(now_ms),
                secured_ms: None,
                head_ms: None,
                body_bytes: 0,
            },
        );
        self.replies.push_back(Reply::Start(call));
    }

    fn take_idle(&mut self, origin: &Origin) -> Option<(TorStreamId, Wire)> {
        let now_ms = self.ticked_ms;
        let stream = self
            .idle
            .iter()
            .find(|(_, idle)| {
                idle.origin == *origin && now_ms.saturating_sub(idle.since_ms) < IDLE_AGE_MS
            })
            .map(|(stream, _)| *stream)?;
        self.idle.remove(&stream).map(|idle| (stream, idle.wire))
    }

    fn expire_idle(&mut self) {
        let now_ms = self.ticked_ms;
        let stale: Vec<TorStreamId> = self
            .idle
            .iter()
            .filter(|(_, idle)| now_ms.saturating_sub(idle.since_ms) >= IDLE_AGE_MS)
            .map(|(stream, _)| *stream)
            .collect();
        for stream in stale {
            self.drop_idle(stream);
        }
    }

    fn drop_idle(&mut self, stream: TorStreamId) {
        if self.idle.remove(&stream).is_some() {
            self.replies.push_back(Reply::Release(stream));
        }
    }

    fn load_roots(&mut self, out: &mut Vec<Action>) {
        match roots::load(roots::ROOTS_FILE) {
            Ok(loaded) => {
                let text = format!(
                    "loaded {} web roots, refused {}",
                    loaded.added, loaded.refused
                );
                out.push(Action::Log {
                    level: Level::Info,
                    span: "fetch",
                    text,
                });
                self.roots = Some(loaded.roots);
            }
            Err(error) => out.push(Action::Log {
                level: Level::Error,
                span: "fetch",
                text: format!("the web roots are unreadable: {error:?}"),
            }),
        }
    }

    fn isolation_key(&mut self, isolation: Option<String>) -> Option<IsolationKey> {
        let Some(name) = isolation else {
            return Some(IsolationKey(0));
        };
        if let Some(&key) = self.isolation_keys.get(&name) {
            return Some(IsolationKey(key));
        }
        if self.isolation_keys.len() >= ISOLATION_KEYS_MAX {
            return None;
        }
        let key = u64::try_from(self.isolation_keys.len()).ok()? + 1;
        self.isolation_keys.insert(name, key);
        Some(IsolationKey(key))
    }

    fn on_call_output(&mut self, output: Output, out: &mut Vec<Action>) {
        let mut steps = Vec::new();
        let call = match output {
            Output::Opened { request, stream } => {
                let Some(call) = CallId::try_from(request.0)
                    .ok()
                    .filter(|call| self.calls.contains_key(call))
                else {
                    self.replies.push_back(Reply::Release(stream));
                    return;
                };
                self.call_streams.insert(stream, call);
                if let Some(entry) = self.calls.get_mut(&call) {
                    entry.stream = Some(stream);
                    entry.opened_ms = Some(self.ticked_ms);
                    entry.exchange.start(&mut steps);
                }
                call
            }
            Output::Connected { stream } => {
                let Some(&call) = self.call_streams.get(&stream) else {
                    return;
                };
                if let Some(entry) = self.calls.get_mut(&call) {
                    entry.exchange.connected(self.ticked_ms);
                }
                call
            }
            Output::Data { stream, bytes } => {
                let Some(&call) = self.call_streams.get(&stream) else {
                    return self.drop_idle(stream);
                };
                if let Some(entry) = self.calls.get_mut(&call) {
                    entry.exchange.receive(&bytes, &mut steps);
                }
                call
            }
            Output::Ended { stream, kind } => {
                let Some(call) = self.call_streams.remove(&stream) else {
                    return self.drop_idle(stream);
                };
                if let Some(entry) = self.calls.get_mut(&call) {
                    entry.exchange.closed(kind, &mut steps);
                }
                call
            }
            Output::Failed {
                request: Some(request),
                kind,
                ..
            } => {
                let Some(call) = CallId::try_from(request.0).ok() else {
                    return;
                };
                if let Some(entry) = self.calls.get_mut(&call) {
                    entry.exchange.fail(FetchError::Tor(kind), &mut steps);
                }
                call
            }
            _ => return,
        };
        self.apply(call, steps, out);
    }

    fn apply(&mut self, call: CallId, steps: Vec<Step>, out: &mut Vec<Action>) {
        for step in steps {
            let now_ms = self.ticked_ms;
            let Some(entry) = self.calls.get_mut(&call) else {
                return;
            };
            match step {
                Step::Write(bytes) => {
                    if let Some(stream) = entry.stream {
                        self.replies.push_back(Reply::Write(stream, bytes));
                    }
                }
                Step::Secured => entry.secured_ms = Some(now_ms),
                Step::Head { status, headers } => {
                    entry.head_ms = Some(now_ms);
                    out.push(Action::Respond {
                        call,
                        status,
                        headers,
                    });
                }
                Step::Body(bytes) => {
                    entry.body_bytes += u64::try_from(bytes.len()).unwrap_or(u64::MAX);
                    out.push(Action::Body { call, bytes });
                }
                Step::Done => {
                    out.push(Action::Finish { call });
                    out.push(self.call_span(call));
                    return self.finish(call);
                }
                Step::Failed(error) => {
                    call_failed(call, error, out);
                    out.push(self.call_span(call));
                    return self.finish(call);
                }
            }
        }
    }

    fn call_span(&self, call: CallId) -> Action {
        let now_ms = self.ticked_ms;
        let text = self.calls.get(&call).map_or_else(String::new, |entry| {
            let opened = entry.opened_ms.map(|at_ms| at_ms - entry.started_ms);
            let after_open_ms = entry.opened_ms.unwrap_or(entry.started_ms);
            let secured = entry.secured_ms.map(|at_ms| at_ms - after_open_ms);
            let before_head_ms = entry.secured_ms.unwrap_or(after_open_ms);
            let head = entry.head_ms.map(|at_ms| at_ms - before_head_ms);
            let body = entry.head_ms.map(|at_ms| now_ms - at_ms);
            format!(
                "call {call}: stream {}, tls {}, head {}, body {}, {} bytes, total {} ms",
                stage(opened),
                stage(secured),
                stage(head),
                stage(body),
                entry.body_bytes,
                now_ms - entry.started_ms,
            )
        });
        Action::Log {
            level: Level::Info,
            span: "fetch",
            text,
        }
    }

    fn finish(&mut self, call: CallId) {
        let Some(entry) = self.calls.remove(&call) else {
            return;
        };
        let Some(stream) = entry.stream else {
            return;
        };
        let ended = self.call_streams.remove(&stream).is_none();
        let wire = entry.exchange.into_idle();
        match wire {
            Some(wire) if !ended && self.idle.len() < IDLE_MAX => {
                let idle = Idle {
                    origin: entry.origin,
                    wire,
                    since_ms: self.ticked_ms,
                };
                self.idle.insert(stream, idle);
            }
            _ => self.replies.push_back(Reply::Release(stream)),
        }
    }
}

fn call_failed(call: CallId, error: FetchError, out: &mut Vec<Action>) {
    out.push(Action::CallFailed {
        call,
        error,
        text: format!("{error:?}"),
    });
}
