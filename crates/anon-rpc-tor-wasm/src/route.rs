use alloc::boxed::Box;
use alloc::collections::{BTreeMap, VecDeque};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;

use anon_rpc_tor::client::StreamId as TorStreamId;
use anon_rpc_tor::kind::Kind;
use tls_client::roots::Roots;

use crate::client::{CALLS_MAX, IDLE_AGE_MS, IDLE_MAX};
use crate::coding::Decoder;
use crate::driver::{Action, CallId, Level, MS_PER_S};
use crate::http::{self, Exchange, FetchError, Offer, Request, Scheme, Step, Wire};
use crate::known::KnownChains;
use crate::mux::{Note, Shared};
use crate::provider::Provider;

pub const LINKS_MAX: usize = 64;
pub const HTTP1_MEMORY_MAX: usize = CALLS_MAX;
pub const WAITERS_MAX: usize = 64;
pub const TURNS_MAX: u8 = 4;
pub const RESENDS_MAX: u8 = 1;
pub const UNREAD_BYTES_MAX: u64 = 128 * 1024;
pub const HELD_BYTES_MAX: usize = 32 << 20;
pub const RELEASE_PIECE_BYTES: usize = 16 * 1024;
const RELEASE_ROUNDS_MAX: usize = HELD_BYTES_MAX / RELEASE_PIECE_BYTES + 1;
const TEND_ROUNDS_MAX: usize = 8;
const WORK_ROUNDS_MAX: usize = CALLS_MAX * (TURNS_MAX as usize + 3);

enum Work {
    Route(CallId),
    Fail(CallId, FetchError),
    Tend(TorStreamId),
}
const REFUSED_STREAM: u32 = 0x7;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Origin {
    isolation: u64,
    scheme: Scheme,
    host: String,
    port: u16,
}

impl Origin {
    fn of(request: &Request, isolation: u64) -> Self {
        Self {
            isolation,
            scheme: request.scheme,
            host: request.host.clone(),
            port: request.port,
        }
    }

    fn same(&self, other: &Origin) -> bool {
        let isolation =
            self.isolation == other.isolation || sim_canary!("wasm-h2-shared-across-keys");
        isolation
            && self.scheme == other.scheme
            && self.host == other.host
            && self.port == other.port
    }
}

pub(crate) enum Order {
    Open {
        call: CallId,
        isolation: u64,
        host: String,
        port: u16,
    },
    Start(CallId),
    Write(TorStreamId, Vec<u8>),
    Release(TorStreamId),
    Pace(TorStreamId),
    Read(TorStreamId, u64),
}

struct Idle {
    origin: Origin,
    wire: Wire,
    since_ms: u64,
}

struct Call {
    origin: Origin,
    exchange: Option<Exchange>,
    request: Option<Box<Request>>,
    stream: Option<TorStreamId>,
    shared: bool,
    resends: u8,
    turns: u8,
    started_ms: u64,
    opened_ms: Option<u64>,
    secured_ms: Option<u64>,
    head_ms: Option<u64>,
    body_bytes: u64,
    unread_bytes: u64,
    held: Option<Held>,
    decoder: Option<Box<Decoder>>,
    body_ended: bool,
}

#[derive(Default)]
struct Held {
    bytes: VecDeque<u8>,
    since: u64,
    stream: StreamEnd,
}

#[derive(Clone, Copy, Default)]
enum StreamEnd {
    #[default]
    Open,
    Ended(Option<Kind>),
}

enum Way {
    Connecting {
        leader: CallId,
        waiting: Vec<CallId>,
        alone: bool,
    },
    Lone(CallId),
    Open(TorStreamId),
    Http1,
}

struct Kept {
    origin: Origin,
    way: Way,
}

pub(crate) struct Router {
    provider: &'static Provider,
    pub(crate) roots: Option<Arc<Roots>>,
    known: Rc<KnownChains>,
    calls: BTreeMap<CallId, Call>,
    call_streams: BTreeMap<TorStreamId, CallId>,
    idle: BTreeMap<TorStreamId, Idle>,
    shared: BTreeMap<TorStreamId, Shared>,
    ways: Vec<Kept>,
    orders: VecDeque<Order>,
    work: VecDeque<Work>,
    held_bytes: usize,
    pub(crate) held_bytes_max: usize,
    arrivals: u64,
    pub(crate) now_ms: u64,
    #[cfg(feature = "sim")]
    pub(crate) joined: Vec<(u64, u16)>,
}

impl Router {
    #[expect(
        clippy::trivially_copy_pass_by_ref,
        reason = "the TLS clients borrow the provider for the life of the bundle"
    )]
    pub(crate) fn new(provider: &'static Provider, known: Rc<KnownChains>, now_ms: u64) -> Self {
        Self {
            provider,
            roots: None,
            known,
            calls: BTreeMap::new(),
            call_streams: BTreeMap::new(),
            idle: BTreeMap::new(),
            shared: BTreeMap::new(),
            ways: Vec::new(),
            orders: VecDeque::new(),
            work: VecDeque::new(),
            held_bytes: 0,
            held_bytes_max: HELD_BYTES_MAX,
            arrivals: 0,
            now_ms,
            #[cfg(feature = "sim")]
            joined: Vec::new(),
        }
    }

    #[cfg(feature = "sim")]
    pub(crate) fn held_bytes(&self) -> usize {
        self.held_bytes
    }

    pub(crate) fn take_order(&mut self) -> Option<Order> {
        self.orders.pop_front()
    }

    pub(crate) fn is_idle(&self) -> bool {
        self.calls.is_empty()
    }

    pub(crate) fn is_full(&self, call: CallId) -> bool {
        self.calls.len() >= CALLS_MAX || self.calls.contains_key(&call)
    }

    fn on_fetch(
        &mut self,
        call: CallId,
        request: Box<Request>,
        isolation: u64,
        out: &mut Vec<Action>,
    ) {
        if self.is_full(call) {
            return call_failed(call, FetchError::Busy, out);
        }
        if let Err(error) = http::check(&request) {
            return call_failed(call, error, out);
        }
        let origin = Origin::of(&request, isolation);
        self.calls.insert(
            call,
            Call {
                origin,
                exchange: None,
                request: Some(request),
                stream: None,
                shared: false,
                resends: 0,
                turns: 0,
                started_ms: self.now_ms,
                opened_ms: None,
                secured_ms: None,
                head_ms: None,
                body_bytes: 0,
                unread_bytes: 0,
                held: None,
                decoder: None,
                body_ended: false,
            },
        );
        self.route(call, out);
    }

    pub(crate) fn fetch(
        &mut self,
        call: CallId,
        request: Box<Request>,
        isolation: u64,
        out: &mut Vec<Action>,
    ) {
        self.on_fetch(call, request, isolation, out);
        self.drain(out);
    }

    pub(crate) fn opened(&mut self, call: CallId, stream: TorStreamId, out: &mut Vec<Action>) {
        self.on_opened(call, stream, out);
        self.drain(out);
    }

    pub(crate) fn start(&mut self, call: CallId, out: &mut Vec<Action>) {
        self.on_start(call, out);
        self.drain(out);
    }

    pub(crate) fn data(&mut self, stream: TorStreamId, bytes: &[u8], out: &mut Vec<Action>) {
        self.on_data(stream, bytes, out);
        self.drain(out);
    }

    pub(crate) fn ended(&mut self, stream: TorStreamId, kind: Option<Kind>, out: &mut Vec<Action>) {
        self.on_ended(stream, kind, out);
        self.drain(out);
    }

    pub(crate) fn refused(&mut self, call: CallId, kind: Kind, out: &mut Vec<Action>) {
        self.on_refused(call, kind, out);
        self.drain(out);
    }

    pub(crate) fn cancel(&mut self, call: CallId, out: &mut Vec<Action>) {
        self.on_cancel(call);
        self.drain(out);
    }

    pub(crate) fn read(&mut self, call: CallId, bytes: u64, out: &mut Vec<Action>) {
        self.on_read(call, bytes, out);
        self.drain(out);
    }

    pub(crate) fn tick(&mut self, out: &mut Vec<Action>) {
        self.on_tick(out);
        self.drain(out);
    }

    pub(crate) fn close_all(&mut self, out: &mut Vec<Action>) {
        self.idle.clear();
        self.shared.clear();
        self.ways.clear();
        self.call_streams.clear();
        self.orders.clear();
        self.work.clear();
        self.held_bytes = 0;
        let calls = core::mem::take(&mut self.calls);
        for call in calls.into_keys() {
            out.push(Action::CallFailed {
                call,
                error: FetchError::Unavailable,
                text: String::from("the Tor client stopped"),
            });
        }
    }
}

impl Router {
    fn route(&mut self, call: CallId, out: &mut Vec<Action>) {
        let Some(origin) = self.calls.get(&call).map(|entry| entry.origin.clone()) else {
            return;
        };
        if origin.scheme == Scheme::Https
            && let Some(stream) = self.joinable(&origin)
        {
            self.attach(call, stream, out);
            return self.tend(stream, out);
        }
        if let Some((stream, wire)) = self.take_idle(&origin) {
            return self.resume(call, stream, wire, out);
        }
        if origin.scheme == Scheme::Http {
            return self.own(call, out);
        }
        let Some(at) = self.ways.iter().position(|kept| kept.origin.same(&origin)) else {
            self.remember(
                origin,
                Way::Connecting {
                    leader: call,
                    waiting: Vec::new(),
                    alone: true,
                },
            );
            return self.own(call, out);
        };
        let lead = match self.ways.get_mut(at).map(|kept| &mut kept.way) {
            Some(Way::Connecting { waiting, .. })
                if waiting.len() < WAITERS_MAX && !sim_canary!("wasm-waiter-opens-its-own") =>
            {
                waiting.push(call);
                #[cfg(feature = "sim")]
                self.joined.push((origin.isolation, origin.port));
                return;
            }
            Some(Way::Connecting { .. } | Way::Http1) | None => false,
            Some(Way::Lone(_) | Way::Open(_)) => true,
        };
        if lead && let Some(kept) = self.ways.get_mut(at) {
            kept.way = Way::Connecting {
                leader: call,
                waiting: Vec::new(),
                alone: false,
            };
        }
        self.own(call, out);
    }

    fn joinable(&self, origin: &Origin) -> Option<TorStreamId> {
        self.ways.iter().find_map(|kept| match kept.way {
            Way::Open(stream)
                if kept.origin.same(origin)
                    && self
                        .shared
                        .get(&stream)
                        .is_some_and(|shared| shared.joinable(self.now_ms)) =>
            {
                Some(stream)
            }
            _ => None,
        })
    }

    fn remember(&mut self, origin: Origin, way: Way) {
        if matches!(way, Way::Http1) {
            let key = origin.isolation;
            let mine = |kept: &Kept| kept.origin.isolation == key && matches!(kept.way, Way::Http1);
            let crosses = sim_canary!("wasm-ways-cross-keys");
            let full = if crosses {
                self.ways.len() >= LINKS_MAX
            } else {
                self.ways.iter().filter(|kept| mine(kept)).count() >= LINKS_MAX
            };
            let oldest = if crosses {
                self.ways
                    .iter()
                    .position(|kept| matches!(kept.way, Way::Http1))
            } else {
                self.ways.iter().position(mine)
            };
            if full && let Some(at) = oldest {
                self.ways.remove(at);
            }
            let total = self
                .ways
                .iter()
                .filter(|kept| matches!(kept.way, Way::Http1));
            if total.count() >= HTTP1_MEMORY_MAX
                && let Some(at) = self
                    .ways
                    .iter()
                    .position(|kept| matches!(kept.way, Way::Http1))
            {
                self.ways.remove(at);
            }
        } else if sim_canary!("wasm-ways-cross-keys") && self.ways.len() >= LINKS_MAX {
            return;
        }
        self.ways.push(Kept { origin, way });
    }

    fn own(&mut self, call: CallId, out: &mut Vec<Action>) {
        let wall_s = self.now_ms / MS_PER_S;
        let Some(entry) = self.calls.get_mut(&call) else {
            return;
        };
        if entry.exchange.is_none() {
            let Some(request) = entry.request.as_deref() else {
                return;
            };
            let origin = &entry.origin;
            let memo = KnownChains::memo(&self.known, origin.isolation, &origin.host, origin.port);
            let trust = self.roots.as_ref().map(|roots| (roots, memo));
            match Exchange::new(request, self.provider, trust, wall_s) {
                Ok(exchange) => entry.exchange = Some(exchange),
                Err(error) => return self.fail(call, error, out),
            }
        }
        self.orders.push_back(Order::Open {
            call,
            isolation: entry.origin.isolation,
            host: entry.origin.host.clone(),
            port: entry.origin.port,
        });
    }

    fn resume(&mut self, call: CallId, stream: TorStreamId, wire: Wire, out: &mut Vec<Action>) {
        let Some(entry) = self.calls.get_mut(&call) else {
            return;
        };
        let Some(request) = entry.request.as_deref() else {
            return;
        };
        match Exchange::resume(wire, request, self.provider) {
            Ok(exchange) => {
                entry.exchange = Some(exchange);
                entry.stream = Some(stream);
                entry.opened_ms = Some(self.now_ms);
                self.call_streams.insert(stream, call);
                self.orders.push_back(Order::Start(call));
            }
            Err(error) => {
                self.orders.push_back(Order::Release(stream));
                self.fail(call, error, out);
            }
        }
    }

    fn take_idle(&mut self, origin: &Origin) -> Option<(TorStreamId, Wire)> {
        let now_ms = self.now_ms;
        let stream = self
            .idle
            .iter()
            .find(|(_, idle)| {
                idle.origin == *origin && now_ms.saturating_sub(idle.since_ms) < IDLE_AGE_MS
            })
            .map(|(stream, _)| *stream)?;
        self.idle.remove(&stream).map(|idle| (stream, idle.wire))
    }

    fn offer(&mut self, call: CallId) -> Offer {
        let Some(kept) = self
            .ways
            .iter_mut()
            .find(|kept| matches!(kept.way, Way::Connecting { leader, .. } if leader == call))
        else {
            return Offer::Http1;
        };
        let Way::Connecting { waiting, alone, .. } = &kept.way else {
            return Offer::Http1;
        };
        if !*alone || sim_canary!("wasm-lone-offers-h2") {
            return Offer::Both;
        }
        if !waiting.is_empty() && !sim_canary!("wasm-leaves-a-waiter") {
            return Offer::Both;
        }
        kept.way = Way::Lone(call);
        Offer::Http1
    }
}

impl Router {
    fn on_opened(&mut self, call: CallId, stream: TorStreamId, out: &mut Vec<Action>) {
        let fresh = self
            .calls
            .get(&call)
            .is_some_and(|entry| entry.stream.is_none() && entry.exchange.is_some());
        if !fresh {
            return self.orders.push_back(Order::Release(stream));
        }
        let offer = self.offer(call);
        let mut steps = Vec::new();
        if let Some(entry) = self.calls.get_mut(&call) {
            entry.stream = Some(stream);
            entry.opened_ms = Some(self.now_ms);
            if let Some(exchange) = entry.exchange.as_mut() {
                exchange.start(offer, &mut steps);
            }
        }
        self.call_streams.insert(stream, call);
        self.apply(call, steps, out);
    }

    fn on_start(&mut self, call: CallId, out: &mut Vec<Action>) {
        let mut steps = Vec::new();
        if let Some(exchange) = self
            .calls
            .get_mut(&call)
            .and_then(|entry| entry.exchange.as_mut())
        {
            exchange.start(Offer::Http1, &mut steps);
        }
        self.apply(call, steps, out);
    }

    pub(crate) fn connected(&mut self, stream: TorStreamId) {
        let now_ms = self.now_ms;
        if let Some(exchange) = self
            .call_streams
            .get(&stream)
            .and_then(|call| self.calls.get_mut(call))
            .and_then(|entry| entry.exchange.as_mut())
        {
            exchange.connected(now_ms);
        }
    }

    fn on_data(&mut self, stream: TorStreamId, bytes: &[u8], out: &mut Vec<Action>) {
        if let Some(shared) = self.shared.get_mut(&stream) {
            let mut notes = Vec::new();
            shared.receive(bytes, self.now_ms, &mut notes);
            self.on_notes(notes, out);
            return self.tend(stream, out);
        }
        let Some(&call) = self.call_streams.get(&stream) else {
            return self.drop_idle(stream);
        };
        let Some(entry) = self.calls.get_mut(&call) else {
            return;
        };
        let mut steps = Vec::new();
        match (entry.held.is_some(), entry.exchange.as_mut()) {
            (true, _) => return self.hold(call, bytes, out),
            (false, Some(exchange)) => exchange.receive(bytes, &mut steps),
            (false, None) => {}
        }
        self.apply(call, steps, out);
    }

    fn hold(&mut self, call: CallId, bytes: &[u8], out: &mut Vec<Action>) {
        // Bound: each pass fails one other call that holds bytes, and at most CALLS_MAX calls exist.
        for _ in 0..CALLS_MAX {
            if self.held_bytes + bytes.len() <= self.held_bytes_max {
                break;
            }
            match self.oldest_held() {
                Some(oldest) if oldest != call && !sim_canary!("wasm-hold-fails-newest") => {
                    self.fail(oldest, FetchError::Lost(Kind::Internal), out);
                }
                _ => return self.fail(call, FetchError::Lost(Kind::Internal), out),
            }
        }
        if self.held_bytes + bytes.len() > self.held_bytes_max {
            return self.fail(call, FetchError::Lost(Kind::Internal), out);
        }
        self.arrivals += 1;
        let arrival = self.arrivals;
        let Some(held) = self
            .calls
            .get_mut(&call)
            .and_then(|entry| entry.held.as_mut())
        else {
            return;
        };
        if held.bytes.is_empty() {
            held.since = arrival;
        }
        held.bytes.extend(bytes);
        self.held_bytes += bytes.len();
        self.release(call, out);
    }

    fn oldest_held(&self) -> Option<CallId> {
        self.calls
            .iter()
            .filter_map(|(call, entry)| Some((*call, entry.held.as_ref()?)))
            .filter(|(_, held)| !held.bytes.is_empty())
            .min_by_key(|(_, held)| held.since)
            .map(|(call, _)| call)
    }

    fn hand(&mut self, call: CallId, bytes: &[u8], out: &mut Vec<Action>) {
        let mut steps = Vec::new();
        if let Some(exchange) = self
            .calls
            .get_mut(&call)
            .and_then(|entry| entry.exchange.as_mut())
        {
            exchange.receive(bytes, &mut steps);
        }
        self.apply(call, steps, out);
    }

    fn pace(&mut self, call: CallId, stream: TorStreamId) {
        if sim_canary!("wasm-http1-reads-ahead") {
            return;
        }
        if let Some(entry) = self.calls.get_mut(&call)
            && entry.held.is_none()
        {
            entry.held = Some(Held::default());
            self.orders.push_back(Order::Pace(stream));
        }
    }

    fn release(&mut self, call: CallId, out: &mut Vec<Action>) {
        // Bound: each pass hands on one piece of at most RELEASE_PIECE_BYTES, and at most HELD_BYTES_MAX are held.
        for _ in 0..RELEASE_ROUNDS_MAX {
            let Some(entry) = self.calls.get_mut(&call) else {
                return;
            };
            let (Some(held), Some(stream)) = (entry.held.as_mut(), entry.stream) else {
                return;
            };
            if held.bytes.is_empty() {
                if let StreamEnd::Ended(kind) = core::mem::take(&mut held.stream) {
                    self.end_exchange(call, kind, out);
                }
                return;
            }
            if entry.unread_bytes >= UNREAD_BYTES_MAX {
                return;
            }
            let take = held.bytes.len().min(RELEASE_PIECE_BYTES);
            let piece: Vec<u8> = held.bytes.drain(..take).collect();
            assert!(self.held_bytes >= take);
            self.held_bytes -= take;
            let read = u64::try_from(take).unwrap_or(u64::MAX);
            self.orders.push_back(Order::Read(stream, read));
            self.hand(call, &piece, out);
        }
    }

    fn on_read(&mut self, call: CallId, bytes: u64, out: &mut Vec<Action>) {
        let Some(entry) = self.calls.get_mut(&call) else {
            return;
        };
        let bytes = bytes.min(entry.unread_bytes);
        entry.unread_bytes -= bytes;
        let (coded, shared, stream) = (entry.decoder.is_some(), entry.shared, entry.stream);
        if coded {
            self.take_coded(call, &[], out);
        }
        if !shared {
            return self.release(call, out);
        }
        let Some(stream) = stream else {
            return;
        };
        let credits_read = !coded || sim_canary!("wasm-h2-credits-decoded");
        if credits_read && let Some(shared) = self.shared.get_mut(&stream) {
            shared.read(call, bytes);
        }
        self.tend(stream, out);
    }

    fn on_ended(&mut self, stream: TorStreamId, kind: Option<Kind>, out: &mut Vec<Action>) {
        if let Some(mut shared) = self.shared.remove(&stream) {
            self.forget_open(stream);
            let mut notes = Vec::new();
            shared.lost(kind, &mut notes);
            self.orders.push_back(Order::Release(stream));
            return self.on_notes(notes, out);
        }
        let Some(call) = self.call_streams.remove(&stream) else {
            return self.drop_idle(stream);
        };
        if let Some(held) = self
            .calls
            .get_mut(&call)
            .and_then(|entry| entry.held.as_mut())
            .filter(|held| !held.bytes.is_empty())
        {
            held.stream = StreamEnd::Ended(kind);
            return;
        }
        self.end_exchange(call, kind, out);
    }

    fn end_exchange(&mut self, call: CallId, kind: Option<Kind>, out: &mut Vec<Action>) {
        let mut steps = Vec::new();
        if let Some(exchange) = self
            .calls
            .get_mut(&call)
            .and_then(|entry| entry.exchange.as_mut())
        {
            exchange.closed(kind, &mut steps);
        }
        self.apply(call, steps, out);
    }

    fn on_refused(&mut self, call: CallId, kind: Kind, out: &mut Vec<Action>) {
        let mut steps = Vec::new();
        if let Some(exchange) = self
            .calls
            .get_mut(&call)
            .and_then(|entry| entry.exchange.as_mut())
        {
            exchange.fail(FetchError::Tor(kind), &mut steps);
        }
        self.apply(call, steps, out);
    }

    fn on_cancel(&mut self, call: CallId) {
        for kept in &mut self.ways {
            if let Way::Connecting { waiting, .. } = &mut kept.way {
                waiting.retain(|waiter| *waiter != call);
            }
        }
        self.leader_gone(call, None);
        self.finish(call);
    }
}

impl Router {
    fn apply(&mut self, call: CallId, steps: Vec<Step>, out: &mut Vec<Action>) {
        let mut behind = None;
        for step in steps {
            let now_ms = self.now_ms;
            let Some(entry) = self.calls.get_mut(&call) else {
                return;
            };
            match step {
                Step::Write(bytes) => {
                    if let Some(stream) = entry.stream {
                        self.orders.push_back(Order::Write(stream, bytes));
                    }
                }
                Step::Secured { h2 } => {
                    entry.secured_ms = Some(now_ms);
                    if self.settle(call, h2, out) {
                        return;
                    }
                }
                Step::Head {
                    status,
                    headers,
                    coded,
                } => {
                    entry.head_ms = Some(now_ms);
                    entry.decoder = coded.then(|| Box::new(Decoder::new()));
                    out.push(Action::Respond {
                        call,
                        status,
                        headers,
                    });
                }
                Step::Body(bytes) if entry.decoder.is_some() => {
                    self.take_coded(call, &bytes, out);
                    behind = self.behind(call).or(behind);
                }
                Step::Body(bytes) => {
                    let len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
                    entry.body_bytes += len;
                    entry.unread_bytes = entry.unread_bytes.saturating_add(len);
                    if entry.unread_bytes > UNREAD_BYTES_MAX
                        && entry.held.is_none()
                        && !entry.shared
                    {
                        behind = entry.stream;
                    }
                    out.push(Action::Body { call, bytes });
                }
                Step::Done => return self.end_body(call, out),
                Step::Failed(error) => return self.fail(call, error, out),
            }
        }
        if let Some(stream) = behind {
            self.pace(call, stream);
        }
    }

    #[cfg(feature = "sim")]
    pub(crate) fn held_encoded_bytes(&self, call: CallId) -> usize {
        self.calls
            .get(&call)
            .and_then(|entry| entry.decoder.as_ref())
            .map_or(0, |decoder| decoder.held_bytes())
    }

    fn behind(&self, call: CallId) -> Option<TorStreamId> {
        let entry = self.calls.get(&call)?;
        let behind = entry.unread_bytes > UNREAD_BYTES_MAX && entry.held.is_none() && !entry.shared;
        entry.stream.filter(|_| behind)
    }

    fn take_coded(&mut self, call: CallId, encoded: &[u8], out: &mut Vec<Action>) {
        let Some(entry) = self.calls.get_mut(&call) else {
            return;
        };
        let Some(decoder) = entry.decoder.as_mut() else {
            return;
        };
        let mut pieces = Vec::new();
        let result = decoder
            .push(encoded)
            .and_then(|()| decoder.decode(entry.unread_bytes, &mut pieces));
        let drained = decoder.is_drained();
        for bytes in pieces {
            let len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
            entry.body_bytes += len;
            entry.unread_bytes = entry.unread_bytes.saturating_add(len);
            out.push(Action::Body { call, bytes });
        }
        let taken = match result {
            Ok(taken) => taken,
            Err(error) => return self.fail(call, error, out),
        };
        if entry.shared
            && !sim_canary!("wasm-h2-credits-decoded")
            && let Some(shared) = entry.stream.and_then(|stream| self.shared.get_mut(&stream))
        {
            shared.read(call, taken.bytes());
        }
        if entry.body_ended && drained {
            self.end_body(call, out);
        }
    }

    fn end_body(&mut self, call: CallId, out: &mut Vec<Action>) {
        let Some(entry) = self.calls.get_mut(&call) else {
            return;
        };
        if let Some(decoder) = entry.decoder.as_ref() {
            if !decoder.is_drained() {
                entry.body_ended = true;
                return;
            }
            if let Err(error) = decoder.finish() {
                return self.fail(call, error, out);
            }
        }
        let shared = entry.shared;
        out.push(Action::Finish { call });
        out.push(self.call_span(call));
        if shared {
            self.calls.remove(&call);
        } else {
            self.finish(call);
        }
    }

    fn fail(&mut self, call: CallId, error: FetchError, out: &mut Vec<Action>) {
        if let Some(entry) = self.calls.get_mut(&call) {
            entry.exchange = None;
        }
        self.leader_gone(call, Some(error));
        call_failed(call, error, out);
        out.push(self.call_span(call));
        self.finish(call);
    }

    fn settle(&mut self, call: CallId, h2: bool, out: &mut Vec<Action>) -> bool {
        let at = self
            .ways
            .iter()
            .position(|kept| matches!(kept.way, Way::Connecting { leader, .. } if leader == call));
        let (origin, waiting) = match at.map(|at| self.ways.remove(at)) {
            Some(Kept {
                origin,
                way: Way::Connecting { waiting, .. },
            }) => (Some(origin), waiting),
            Some(_) | None => (None, Vec::new()),
        };
        if !h2 {
            if let Some(origin) = origin
                && !sim_canary!("wasm-forgets-http1")
            {
                self.remember(origin, Way::Http1);
            }
            for waiter in waiting {
                self.own(waiter, out);
            }
            return false;
        }
        let Some(stream) = self.upgrade(call) else {
            self.fail(call, FetchError::Stalled, out);
            for waiter in waiting {
                self.route(waiter, out);
            }
            return true;
        };
        if let Some(origin) = origin {
            self.remember(origin, Way::Open(stream));
        }
        self.attach(call, stream, out);
        for waiter in waiting {
            self.attach(waiter, stream, out);
        }
        let mut notes = Vec::new();
        if let Some(shared) = self.shared.get_mut(&stream) {
            shared.receive_carried(self.now_ms, &mut notes);
        }
        self.on_notes(notes, out);
        self.tend(stream, out);
        true
    }

    fn upgrade(&mut self, call: CallId) -> Option<TorStreamId> {
        let entry = self.calls.get_mut(&call)?;
        let stream = entry.stream?;
        let (tls, plain_in) = entry.exchange.take()?.into_h2()?;
        self.call_streams.remove(&stream);
        self.shared
            .insert(stream, Shared::start(tls, plain_in, self.now_ms));
        Some(stream)
    }

    fn attach(&mut self, call: CallId, stream: TorStreamId, out: &mut Vec<Action>) {
        let now_ms = self.now_ms;
        if !self.shared.contains_key(&stream) {
            return self.work.push_back(Work::Route(call));
        }
        let Some(entry) = self.calls.get_mut(&call) else {
            return;
        };
        let Some(request) = entry.request.take() else {
            return;
        };
        entry.exchange = None;
        entry.stream = Some(stream);
        entry.shared = true;
        entry.opened_ms.get_or_insert(now_ms);
        entry.secured_ms.get_or_insert(now_ms);
        let mut notes = Vec::new();
        if let Some(shared) = self.shared.get_mut(&stream) {
            shared.open(call, request, &mut notes);
        }
        self.on_notes(notes, out);
    }

    fn leader_gone(&mut self, call: CallId, error: Option<FetchError>) {
        let Some(at) = self
            .ways
            .iter()
            .position(|kept| matches!(kept.way, Way::Connecting { leader, .. } if leader == call))
        else {
            return;
        };
        let kept = self.ways.remove(at);
        let Way::Connecting { waiting, .. } = kept.way else {
            return;
        };
        for waiter in waiting {
            let turns = self.calls.get_mut(&waiter).map_or(0, |entry| {
                entry.turns = entry.turns.saturating_add(1);
                entry.turns
            });
            match error {
                Some(error) if turns > TURNS_MAX => {
                    self.work.push_back(Work::Fail(waiter, unsent(error)));
                }
                _ => self.work.push_back(Work::Route(waiter)),
            }
        }
    }
}

impl Router {
    fn on_notes(&mut self, notes: Vec<Note>, out: &mut Vec<Action>) {
        for note in notes {
            let now_ms = self.now_ms;
            match note {
                Note::Head {
                    call,
                    status,
                    headers,
                    coded,
                } => {
                    if let Some(entry) = self.calls.get_mut(&call) {
                        entry.head_ms = Some(now_ms);
                        entry.decoder = coded.then(|| Box::new(Decoder::new()));
                        out.push(Action::Respond {
                            call,
                            status,
                            headers,
                        });
                    }
                }
                Note::Body { call, bytes }
                    if self
                        .calls
                        .get(&call)
                        .is_some_and(|entry| entry.decoder.is_some()) =>
                {
                    self.take_coded(call, &bytes, out);
                }
                Note::Body { call, bytes } => {
                    if let Some(entry) = self.calls.get_mut(&call) {
                        let len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
                        entry.body_bytes += len;
                        entry.unread_bytes = entry.unread_bytes.saturating_add(len);
                        out.push(Action::Body { call, bytes });
                    }
                }
                Note::Done(call) => self.end_body(call, out),
                Note::Failed(call, error) => self.fail(call, error, out),
                Note::Again {
                    call,
                    request,
                    sent,
                } => self.again(call, request, sent),
            }
        }
    }

    fn again(&mut self, call: CallId, request: Box<Request>, sent: bool) {
        let Some(entry) = self.calls.get_mut(&call) else {
            return;
        };
        entry.request = Some(request);
        entry.stream = None;
        entry.shared = false;
        entry.decoder = None;
        entry.body_ended = false;
        entry.turns = entry.turns.saturating_add(1);
        if sent {
            entry.resends = entry.resends.saturating_add(1);
        }
        let work = if entry.resends > RESENDS_MAX {
            Work::Fail(call, FetchError::Reset(REFUSED_STREAM))
        } else if entry.turns > TURNS_MAX {
            Work::Fail(call, FetchError::ClosedEarly)
        } else {
            Work::Route(call)
        };
        self.work.push_back(work);
    }

    fn tend(&mut self, stream: TorStreamId, out: &mut Vec<Action>) {
        // Bound: each round hands the connection's output on; a round that ends calls runs again, TEND_ROUNDS_MAX at most.
        for _ in 0..TEND_ROUNDS_MAX {
            let mut notes = Vec::new();
            let Some(shared) = self.shared.get_mut(&stream) else {
                return;
            };
            if let Some(bytes) = shared.take_write(self.now_ms, &mut notes) {
                self.orders.push_back(Order::Write(stream, bytes));
            }
            if notes.is_empty() {
                break;
            }
            self.on_notes(notes, out);
        }
        let Some(shared) = self.shared.get_mut(&stream) else {
            return;
        };
        let kept = self
            .ways
            .iter()
            .any(|kept| matches!(kept.way, Way::Open(open) if open == stream));
        if shared.is_dead() || (shared.calls() == 0 && !kept) {
            self.close_shared(stream);
        } else if shared.calls() == 0 && !sim_canary!("wasm-idle-keeps-buffers") {
            shared.release_buffers();
        }
    }

    fn drain(&mut self, out: &mut Vec<Action>) {
        // Bound: a call routes at most TURNS_MAX + 1 times, fails once and ends one tend, so WORK_ROUNDS_MAX covers every call.
        for _ in 0..WORK_ROUNDS_MAX {
            let Some(work) = self.work.pop_front() else {
                return;
            };
            match work {
                Work::Route(call) => self.route(call, out),
                Work::Fail(call, error) if self.calls.contains_key(&call) => {
                    self.fail(call, error, out);
                }
                Work::Fail(..) => {}
                Work::Tend(stream) => self.tend(stream, out),
            }
        }
    }

    fn close_shared(&mut self, stream: TorStreamId) {
        if let Some(bytes) = self.shared.remove(&stream).and_then(Shared::close) {
            self.orders.push_back(Order::Write(stream, bytes));
        }
        self.forget_open(stream);
        self.orders.push_back(Order::Release(stream));
    }

    fn forget_open(&mut self, stream: TorStreamId) {
        self.ways
            .retain(|kept| !matches!(kept.way, Way::Open(open) if open == stream));
    }

    fn finish(&mut self, call: CallId) {
        self.ways
            .retain(|kept| !matches!(kept.way, Way::Lone(lone) if lone == call));
        let Some(entry) = self.calls.remove(&call) else {
            return;
        };
        let held = entry.held.as_ref().map_or(0, |held| held.bytes.len());
        assert!(self.held_bytes >= held);
        self.held_bytes -= held;
        let Some(stream) = entry.stream else {
            return;
        };
        if entry.shared {
            if let Some(shared) = self.shared.get_mut(&stream) {
                shared.cancel(call);
            }
            return self.work.push_back(Work::Tend(stream));
        }
        let ended = self.call_streams.remove(&stream).is_none() || entry.held.is_some();
        let wire = entry.exchange.and_then(Exchange::into_idle);
        match wire {
            Some(wire) if !ended && self.idle.len() < IDLE_MAX => {
                let idle = Idle {
                    origin: entry.origin,
                    wire,
                    since_ms: self.now_ms,
                };
                self.idle.insert(stream, idle);
            }
            _ => self.orders.push_back(Order::Release(stream)),
        }
    }

    fn drop_idle(&mut self, stream: TorStreamId) {
        if self.idle.remove(&stream).is_some() {
            self.orders.push_back(Order::Release(stream));
        }
    }
}

impl Router {
    fn on_tick(&mut self, out: &mut Vec<Action>) {
        let now_ms = self.now_ms;
        let aged = |since_ms: u64| now_ms.saturating_sub(since_ms) >= IDLE_AGE_MS;
        if self.idle.values().any(|idle| aged(idle.since_ms)) {
            let stale: Vec<TorStreamId> = self
                .idle
                .iter()
                .filter(|(_, idle)| aged(idle.since_ms))
                .map(|(stream, _)| *stream)
                .collect();
            for stream in stale {
                self.drop_idle(stream);
            }
        }
        let due = |shared: &Shared| {
            shared.idle_since_ms().is_some_and(aged)
                || shared.wake_ms().is_some_and(|at_ms| now_ms >= at_ms)
        };
        if self.shared.values().any(due) {
            let streams: Vec<TorStreamId> = self
                .shared
                .iter()
                .filter(|(_, shared)| due(shared))
                .map(|(stream, _)| *stream)
                .collect();
            for stream in streams {
                self.expire_shared(stream, out);
            }
        }
        self.expire_handshakes(out);
    }

    fn expire_shared(&mut self, stream: TorStreamId, out: &mut Vec<Action>) {
        let now_ms = self.now_ms;
        let Some(shared) = self.shared.get_mut(&stream) else {
            return;
        };
        if shared
            .idle_since_ms()
            .is_some_and(|since_ms| now_ms.saturating_sub(since_ms) >= IDLE_AGE_MS)
        {
            return self.close_shared(stream);
        }
        let mut notes = Vec::new();
        shared.expire(now_ms, &mut notes);
        self.on_notes(notes, out);
        self.tend(stream, out);
    }

    fn expire_handshakes(&mut self, out: &mut Vec<Action>) {
        let now_ms = self.now_ms;
        let stalled: Vec<CallId> = self
            .calls
            .iter()
            .filter(|(_, entry)| {
                entry
                    .exchange
                    .as_ref()
                    .and_then(Exchange::stall_at_ms)
                    .is_some_and(|at_ms| now_ms >= at_ms)
            })
            .map(|(call, _)| *call)
            .collect();
        for call in stalled {
            let mut steps = Vec::new();
            if let Some(exchange) = self
                .calls
                .get_mut(&call)
                .and_then(|entry| entry.exchange.as_mut())
            {
                exchange.expire(now_ms, &mut steps);
            }
            self.apply(call, steps, out);
        }
    }

    pub(crate) fn wake_ms(&self) -> Option<u64> {
        let stalls = self
            .calls
            .values()
            .filter_map(|entry| entry.exchange.as_ref().and_then(Exchange::stall_at_ms));
        let pings = self.shared.values().filter_map(Shared::wake_ms);
        stalls.chain(pings).min()
    }

    fn call_span(&self, call: CallId) -> Action {
        let now_ms = self.now_ms;
        let text = self.calls.get(&call).map_or_else(String::new, |entry| {
            let opened = entry.opened_ms.map(|at_ms| at_ms - entry.started_ms);
            let after_open_ms = entry.opened_ms.unwrap_or(entry.started_ms);
            let secured = entry.secured_ms.map(|at_ms| at_ms - after_open_ms);
            let before_head_ms = entry.secured_ms.unwrap_or(after_open_ms);
            let head = entry
                .head_ms
                .map(|at_ms| at_ms.saturating_sub(before_head_ms));
            let body = entry.head_ms.map(|at_ms| now_ms - at_ms);
            format!(
                "call {call}: stream {}, tls {}, head {}, body {}, {} bytes, {}, total {} ms",
                stage(opened),
                stage(secured),
                stage(head),
                stage(body),
                entry.body_bytes,
                if entry.shared { "h2" } else { "http/1.1" },
                now_ms - entry.started_ms,
            )
        });
        Action::Log {
            level: Level::Info,
            span: "fetch",
            text,
        }
    }
}

fn unsent(error: FetchError) -> FetchError {
    match error {
        FetchError::Lost(kind) => FetchError::Tor(kind),
        FetchError::Silent => FetchError::HandshakeTimeout,
        other => other,
    }
}

fn stage(elapsed_ms: Option<u64>) -> String {
    elapsed_ms.map_or_else(
        || String::from("-"),
        |elapsed_ms| format!("{elapsed_ms} ms"),
    )
}

pub(crate) fn call_failed(call: CallId, error: FetchError, out: &mut Vec<Action>) {
    out.push(Action::CallFailed {
        call,
        error,
        text: format!("{error:?}"),
    });
}

#[cfg(feature = "sim")]
pub(crate) type IdleWires = (Vec<(TorStreamId, Wire)>, Vec<(TorStreamId, Shared)>);

#[cfg(feature = "sim")]
impl Router {
    pub(crate) fn take_idle_wires(&mut self) -> IdleWires {
        let wires = core::mem::take(&mut self.idle)
            .into_iter()
            .map(|(stream, idle)| (stream, idle.wire))
            .collect();
        let idle: Vec<TorStreamId> = self
            .shared
            .iter()
            .filter(|(_, shared)| shared.calls() == 0)
            .map(|(stream, _)| *stream)
            .collect();
        let mut shared = Vec::new();
        for stream in idle {
            self.forget_open(stream);
            if let Some(kept) = self.shared.remove(&stream) {
                shared.push((stream, kept));
            }
        }
        (wires, shared)
    }

    pub(crate) fn waits(&self, call: CallId) -> bool {
        self.ways.iter().any(
            |kept| matches!(&kept.way, Way::Connecting { waiting, .. } if waiting.contains(&call)),
        )
    }

    pub(crate) fn on_http1(&self, call: CallId) -> bool {
        self.calls
            .get(&call)
            .is_some_and(|entry| !entry.shared && entry.stream.is_some())
    }
}
