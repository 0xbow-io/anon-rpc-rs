use alloc::boxed::Box;
use alloc::collections::{BTreeMap, VecDeque};
use alloc::format;
use alloc::vec::Vec;
use core::cell::RefCell;
use core::net::SocketAddr;

use anon_rpc_tor::client::{
    Client, Component, Config, ConfigError, ConnId, Input, Key, LinkTransport, OUTPUTS_MAX, Output,
    Span, StorageError as TorStorageError,
};
use anon_rpc_tor::path::guard::Now;
use anon_rpc_tor::rng::{Drbg, SEED_LEN};
use tls_client_floor::{Entropy, Floor};

use crate::bootstrap::Directory;
use crate::driver::{Action, Event, Level, MS_PER_S, StorageError, StreamId};
use crate::head::{self, HEAD_LEN_MAX, Parsed};

pub const TUNNELS_MAX: usize = 64;
pub const GUARDS_KEY: &str = "tor/guards";
pub const CBT_KEY: &str = "tor/circuit-timeouts";
const REPLIES_MAX: usize = 8;
const STATUS_OK: u16 = 200;

const _: () = assert!(REPLIES_MAX >= Key::ALL.len());

struct Seeded(RefCell<Drbg>);

impl Entropy for Seeded {
    fn fill(&self, out: &mut [u8]) -> bool {
        self.0.borrow_mut().fill(out);
        true
    }
}

type Provider = Floor<Seeded>;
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
    Stored(Key),
    Connected(ConnId, Vec<u8>),
    ConnectFailed(ConnId),
}

pub(crate) struct Docs {
    consensus: Option<Vec<u8>>,
    certs: Option<Vec<u8>>,
    microdescs: Option<Vec<u8>>,
}

impl Docs {
    pub(crate) fn of(directory: &Directory) -> Self {
        Self {
            consensus: Some(directory.consensus().to_vec()),
            certs: Some(directory.certs().to_vec()),
            microdescs: Some(directory.microdescs().to_vec()),
        }
    }
}

pub(crate) struct Tor {
    client: TorClient,
    docs: Docs,
    gateway: u16,
    tunnels: BTreeMap<StreamId, Tunnel>,
    streams: BTreeMap<ConnId, StreamId>,
    next_stream: StreamId,
    origin_ms: u64,
    ticked_ms: u64,
    ready: bool,
    replies: VecDeque<Reply>,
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
            .field("ready", &self.ready)
            .finish_non_exhaustive()
    }
}

impl Tor {
    pub(crate) fn start(
        docs: Docs,
        gateway: u16,
        drbg: &mut Drbg,
        clock: Clock,
        next_stream: StreamId,
    ) -> Result<Self, ConfigError> {
        let client_seed: [u8; SEED_LEN] = drbg.array();
        let provider_seed: [u8; SEED_LEN] = drbg.array();
        let entropy = Seeded(RefCell::new(Drbg::new(&provider_seed)));
        let provider: &'static Provider = Box::leak(Box::new(Floor::new(entropy)));
        let transport = LinkTransport::new(provider);
        let start = clock.now();
        let client = Client::new(Config::tor_network(), transport, &client_seed, start)?;
        Ok(Self {
            client,
            docs,
            gateway,
            tunnels: BTreeMap::new(),
            streams: BTreeMap::new(),
            next_stream,
            origin_ms: clock.origin_ms,
            ticked_ms: clock.now_ms,
            ready: false,
            replies: VecDeque::new(),
        })
    }

    pub(crate) fn bootstrap(&mut self, out: &mut Vec<Action>) {
        self.feed(Input::Bootstrap, out);
        self.answer(out);
    }

    pub(crate) fn handle(&mut self, now_ms: u64, event: Event, out: &mut Vec<Action>) {
        if now_ms > self.ticked_ms || event == Event::Tick {
            self.ticked_ms = self.ticked_ms.max(now_ms);
            let now = self.clock(self.ticked_ms).now();
            self.feed(Input::Tick { now }, out);
        }
        match event {
            Event::Tick => {}
            Event::Opened { stream } => self.on_opened(stream, out),
            Event::OpenFailed { stream } | Event::Ended { stream } | Event::Reset { stream } => {
                self.on_lost(stream, out);
            }
            Event::Received { stream, bytes } => self.on_received(stream, &bytes, out),
            Event::Loaded { key, result } => {
                if let Some(key) = tor_key(&key) {
                    let result = match result {
                        Ok(Some(bytes)) => Ok(bytes),
                        Ok(None) => Err(TorStorageError::Missing),
                        Err(StorageError) => Err(TorStorageError::AccessFailed),
                    };
                    self.replies.push_back(Reply::Loaded(key, result));
                }
            }
            Event::Stored { key, result } => {
                if let Some(key) = tor_key(&key) {
                    let result = result.map_err(|StorageError| TorStorageError::AccessFailed);
                    self.feed(Input::Stored { key, result }, out);
                }
            }
        }
        self.answer(out);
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
                return;
            };
            self.on_output(output, out);
        }
        assert!(
            self.client.poll_output().is_none(),
            "the client holds at most OUTPUTS_MAX outputs"
        );
    }

    fn answer(&mut self, out: &mut Vec<Action>) {
        for _ in 0..REPLIES_MAX * TUNNELS_MAX {
            let Some(reply) = self.replies.pop_front() else {
                return;
            };
            match reply {
                Reply::Loaded(key, result) => {
                    let result = result.as_deref().map_err(|error| *error);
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
            }
        }
        assert!(self.replies.is_empty(), "replies stay under their bound");
    }
}

impl Tor {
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
            Output::WakeAt { now_ms } => out.push(Action::WakeAt {
                at_ms: self.origin_ms.saturating_add(now_ms),
            }),
            Output::Load { key } => self.load(key, out),
            Output::Store { key, bytes } => match storage_key(key) {
                Some(name) => out.push(Action::Store { key: name, bytes }),
                None => self.replies.push_back(Reply::Stored(key)),
            },
            Output::Progress { text } => out.push(Action::Log {
                level: Level::Info,
                span: "progress",
                text,
            }),
            Output::Span(span) => {
                let text = if span.detail.is_empty() {
                    format!("{} in {} ms", span.event, span.elapsed_ms)
                } else {
                    format!("{} {} in {} ms", span.event, span.detail, span.elapsed_ms)
                };
                out.push(Action::Log {
                    level: Level::Info,
                    span: component(&span),
                    text,
                });
            }
            Output::Bootstrapped => {
                self.ready = true;
                out.push(Action::Ready);
            }
            Output::Failed {
                request: None,
                kind,
                detail,
            } => self.failed(kind.name(), &detail, out),
            Output::Failed {
                request: Some(_), ..
            }
            | Output::Opened { .. }
            | Output::Data { .. }
            | Output::Ended { .. } => {}
        }
    }

    fn failed(&mut self, kind: &str, detail: &str, out: &mut Vec<Action>) {
        let text = format!("{kind}: {detail}");
        if self.ready {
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
            out.push(Action::Load { key: name });
            return;
        }
        let bytes = match key {
            Key::Consensus => self.docs.consensus.take(),
            Key::AuthCerts => self.docs.certs.take(),
            Key::Guards | Key::Cbt | Key::Microdescs => self.docs.microdescs.take(),
        };
        self.replies
            .push_back(Reply::Loaded(key, bytes.ok_or(TorStorageError::Missing)));
    }

    fn connect(&mut self, conn: ConnId, address: SocketAddr, out: &mut Vec<Action>) {
        if self.tunnels.len() >= TUNNELS_MAX {
            self.replies.push_back(Reply::ConnectFailed(conn));
            return;
        }
        let stream = self.next_stream;
        assert!(
            stream < StreamId::MAX,
            "a driver opens a bounded number of streams"
        );
        self.next_stream += 1;
        self.tunnels
            .insert(stream, Tunnel::Dialing { conn, address });
        self.streams.insert(conn, stream);
        out.push(Action::Open {
            stream,
            gateway: self.gateway,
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
