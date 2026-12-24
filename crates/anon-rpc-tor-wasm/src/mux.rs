use alloc::boxed::Box;
use alloc::collections::VecDeque;
use alloc::string::String;
use alloc::vec::Vec;

use anon_rpc_tor::kind::Kind;
use http2::{BodySent, Connection, Event, Loss, OpenError, Opened, RequestBody, Sent, StreamId};

use crate::driver::CallId;
use crate::http::{
    DROPPED_WHEN_DECODED, FetchError, HANDSHAKE_STALL_MS, PUMP_ROUNDS_MAX, RESPONSE_HEADERS_MAX,
    Request, Step, Tls, asks_gzip, read_plain, tls_write,
};

pub const PING_QUIET_MS: u64 = HANDSHAKE_STALL_MS / 2;
pub const QUEUED_MAX: usize = crate::client::CALLS_MAX;
const LENGTH_DIGITS_MAX: usize = 20;
const PING_PAYLOAD: [u8; 8] = *b"anon-rpc";
const METHODS_WITH_BODY: [&str; 3] = ["POST", "PUT", "PATCH"];
const STATUSES_WITHOUT_BODY: [u16; 2] = [204, 304];
const ACCEPT_ENCODING: &str = "accept-encoding";

const _: () = assert!(PING_QUIET_MS < HANDSHAKE_STALL_MS);

pub(crate) enum Note {
    Head {
        call: CallId,
        status: u16,
        headers: Vec<(String, Vec<u8>)>,
        coded: bool,
    },
    Body {
        call: CallId,
        bytes: Vec<u8>,
    },
    Done(CallId),
    Failed(CallId, FetchError),
    Again {
        call: CallId,
        request: Box<Request>,
        sent: bool,
    },
}

struct Slot {
    call: CallId,
    id: StreamId,
    sent: Sent,
    request: Box<Request>,
    body: Option<(RequestBody, usize)>,
    gzip_asked: bool,
    coded: bool,
}

enum Owned {
    Head {
        stream: StreamId,
        status: u16,
        headers: Vec<(String, Vec<u8>)>,
        end: bool,
    },
    Data {
        stream: StreamId,
        bytes: Vec<u8>,
        end: bool,
    },
    Reset {
        stream: StreamId,
        code: u32,
        unprocessed: bool,
    },
    Failed {
        stream: StreamId,
        error: http2::StreamError,
    },
    Other,
}

impl Owned {
    fn of(event: Event<'_>) -> Owned {
        match event {
            Event::Head {
                stream,
                status,
                fields,
                end,
            } => Owned::Head {
                stream,
                status,
                headers: fields
                    .iter()
                    .take(RESPONSE_HEADERS_MAX)
                    .map(|(name, value)| {
                        (String::from_utf8_lossy(name).into_owned(), value.to_vec())
                    })
                    .collect(),
                end,
            },
            Event::Data { stream, data, end } => Owned::Data {
                stream,
                bytes: data.to_vec(),
                end,
            },
            Event::Reset {
                stream,
                code,
                unprocessed,
            } => Owned::Reset {
                stream,
                code: code.0,
                unprocessed,
            },
            Event::Failed { stream, error } => Owned::Failed { stream, error },
            Event::Away { .. } | Event::Settings | Event::Writable | Event::Pong(_) => Owned::Other,
        }
    }
}

pub(crate) struct Shared {
    tls: Box<Tls>,
    connection: Option<Connection>,
    plain_in: Vec<u8>,
    out: Vec<u8>,
    slots: Vec<Slot>,
    queued: VecDeque<(CallId, Box<Request>)>,
    heard_ms: u64,
    pinged: bool,
    idle_since_ms: Option<u64>,
}

impl Shared {
    pub(crate) fn start(tls: Box<Tls>, plain_in: Vec<u8>, now_ms: u64) -> Shared {
        let mut out = Vec::new();
        let mut connection = Connection::start(&mut out);
        connection.advance(now_ms);
        Shared {
            tls,
            connection: Some(connection),
            plain_in,
            out,
            slots: Vec::new(),
            queued: VecDeque::new(),
            heard_ms: now_ms,
            pinged: false,
            idle_since_ms: None,
        }
    }

    pub(crate) fn calls(&self) -> usize {
        self.slots.len() + self.queued.len()
    }

    pub(crate) fn is_dead(&self) -> bool {
        self.connection.is_none()
    }

    pub(crate) fn idle_since_ms(&self) -> Option<u64> {
        self.idle_since_ms.filter(|_| self.calls() == 0)
    }

    pub(crate) fn joinable(&self, now_ms: u64) -> bool {
        let quiet = now_ms.saturating_sub(self.heard_ms) >= PING_QUIET_MS
            && !sim_canary!("wasm-h2-joins-quiet");
        let room = self.queued.len() < QUEUED_MAX;
        self.connection
            .as_ref()
            .is_some_and(|connection| !connection.is_going_away())
            && room
            && !quiet
    }

    pub(crate) fn open(&mut self, call: CallId, request: Box<Request>, notes: &mut Vec<Note>) {
        self.idle_since_ms = None;
        let Some(connection) = self.connection.as_mut() else {
            return notes.push(Note::Again {
                call,
                request,
                sent: false,
            });
        };
        if !connection.can_open() {
            return self.queued.push_back((call, request));
        }
        let start = self.out.len();
        let gzip_asked = asks_gzip(&request) && !sim_canary!("wasm-h2-asks-no-gzip");
        let opened = encode(connection, &request, gzip_asked, &mut self.out);
        let (id, body) = match opened {
            Ok(Opened::Sent(id)) => (id, None),
            Ok(Opened::Sending(body)) => (body.stream(), Some((body, 0))),
            Err(OpenError::Busy) => return self.queued.push_back((call, request)),
            Err(OpenError::Request(_)) => {
                return notes.push(Note::Failed(call, FetchError::BadHeaders));
            }
            Err(OpenError::GoingAway | OpenError::Exhausted) => {
                return notes.push(Note::Again {
                    call,
                    request,
                    sent: false,
                });
            }
        };
        self.slots.push(Slot {
            call,
            id,
            sent: Sent::Queued { start },
            request,
            body,
            gzip_asked,
            coded: false,
        });
        self.send_bodies();
    }

    pub(crate) fn read(&mut self, call: CallId, bytes: u64) {
        let Some(slot) = self.slots.iter().find(|slot| slot.call == call) else {
            return;
        };
        if let Some(connection) = self.connection.as_mut() {
            let bytes = usize::try_from(bytes).unwrap_or(usize::MAX);
            connection.consumed(slot.id, bytes, &mut self.out);
        }
    }

    pub(crate) fn cancel(&mut self, call: CallId) {
        self.queued.retain(|(queued, _)| *queued != call);
        let Some(at) = self.slots.iter().position(|slot| slot.call == call) else {
            return;
        };
        let slot = self.slots.swap_remove(at);
        if let Some(connection) = self.connection.as_mut() {
            connection.cancel(slot.id, &mut self.out);
        }
    }
}

impl Shared {
    pub(crate) fn receive(&mut self, bytes: &[u8], now_ms: u64, notes: &mut Vec<Note>) {
        self.heard_ms = now_ms;
        self.pinged = false;
        if let Some(connection) = self.connection.as_mut() {
            connection.advance(now_ms);
        }
        if let Err(error) = self.take_in(bytes, notes) {
            self.end(error, notes);
        }
        self.pump(notes);
    }

    pub(crate) fn receive_carried(&mut self, now_ms: u64, notes: &mut Vec<Note>) {
        if !self.plain_in.is_empty() && !sim_canary!("wasm-h2-carried-unread") {
            self.receive(&[], now_ms, notes);
        }
    }

    fn take_in(&mut self, bytes: &[u8], notes: &mut Vec<Note>) -> Result<(), FetchError> {
        let mut at = 0usize;
        // Bound: each pass takes one record or drains plaintext; PUMP_ROUNDS_MAX pass at most.
        for _ in 0..PUMP_ROUNDS_MAX {
            let used = self
                .tls
                .input(bytes.get(at..).unwrap_or_default())
                .map_err(FetchError::Tls)?;
            at += used;
            let read = read_plain(&mut self.tls, &mut self.plain_in)?;
            self.read_frames(notes)?;
            if at >= bytes.len() {
                return Ok(());
            }
            if used == 0 && read == 0 {
                return Err(FetchError::Stalled);
            }
        }
        Err(FetchError::Stalled)
    }

    fn read_frames(&mut self, notes: &mut Vec<Note>) -> Result<(), FetchError> {
        let Some(connection) = self.connection.take() else {
            return Ok(());
        };
        let mut events = Vec::new();
        let read = connection.read(&self.plain_in, &mut self.out, &mut |event| {
            events.push(Owned::of(event));
        });
        let failed = match read {
            Ok((connection, used)) => {
                self.connection = Some(connection);
                self.plain_in.drain(..used.min(self.plain_in.len()));
                None
            }
            Err(failed) => Some(failed.violation),
        };
        for event in events {
            self.on_event(event, notes);
        }
        failed.map_or(Ok(()), |violation| Err(FetchError::Http2(violation)))
    }

    fn on_event(&mut self, event: Owned, notes: &mut Vec<Note>) {
        match event {
            Owned::Head {
                stream,
                status,
                headers,
                end,
            } => self.on_head(stream, status, headers, end, notes),
            Owned::Data { stream, bytes, end } => self.on_data(stream, bytes, end, notes),
            Owned::Reset {
                stream,
                code,
                unprocessed,
            } => self.on_reset(stream, code, unprocessed, notes),
            Owned::Failed { stream, error } => {
                if let Some(slot) = self.take_slot(stream) {
                    notes.push(Note::Failed(slot.call, FetchError::Stream(error)));
                }
            }
            Owned::Other => {}
        }
    }

    fn on_head(
        &mut self,
        stream: StreamId,
        status: u16,
        mut headers: Vec<(String, Vec<u8>)>,
        end: bool,
        notes: &mut Vec<Note>,
    ) {
        let Some(slot) = self.slots.iter_mut().find(|slot| slot.id == stream) else {
            return;
        };
        let has_body =
            !end && slot.request.method != "HEAD" && !STATUSES_WITHOUT_BODY.contains(&status);
        let encodings = headers
            .iter()
            .filter(|(name, _)| name.eq_ignore_ascii_case("content-encoding"))
            .map(|(_, value)| value.as_slice());
        slot.coded = slot.gzip_asked && has_body && http1::is_gzip(encodings);
        if slot.coded && !sim_canary!("gzip-keeps-length") {
            headers.retain(|(name, _)| {
                !DROPPED_WHEN_DECODED
                    .iter()
                    .any(|dropped| name.eq_ignore_ascii_case(dropped))
            });
        }
        notes.push(Note::Head {
            call: slot.call,
            status,
            headers,
            coded: slot.coded,
        });
        if end {
            self.settle(stream, notes);
        }
    }

    fn on_data(&mut self, stream: StreamId, bytes: Vec<u8>, end: bool, notes: &mut Vec<Note>) {
        let Some(call) = self.call_of(stream) else {
            return;
        };
        let len = bytes.len();
        if len > 0 {
            notes.push(Note::Body { call, bytes });
            if sim_canary!("wasm-window-given-early")
                && let Some(connection) = self.connection.as_mut()
            {
                connection.consumed(stream, len, &mut self.out);
            }
        }
        if end {
            self.settle(stream, notes);
        }
    }

    fn on_reset(&mut self, stream: StreamId, code: u32, unprocessed: bool, notes: &mut Vec<Note>) {
        let Some(slot) = self.take_slot(stream) else {
            return;
        };
        let again = unprocessed && slot.sent.may_send_again(Loss::Unprocessed);
        if again || (sim_canary!("wasm-h2-resends-a-reset") && !unprocessed) {
            notes.push(Note::Again {
                call: slot.call,
                request: slot.request,
                sent: true,
            });
        } else if slot.coded && sim_canary!("wasm-h2-reset-reads-as-end") {
            notes.push(Note::Done(slot.call));
        } else {
            notes.push(Note::Failed(slot.call, FetchError::Reset(code)));
        }
    }

    fn settle(&mut self, stream: StreamId, notes: &mut Vec<Note>) {
        if let Some(slot) = self.take_slot(stream) {
            notes.push(Note::Done(slot.call));
        }
    }

    fn call_of(&self, stream: StreamId) -> Option<CallId> {
        self.slots
            .iter()
            .find(|slot| slot.id == stream)
            .map(|slot| slot.call)
    }

    fn take_slot(&mut self, stream: StreamId) -> Option<Slot> {
        let at = self.slots.iter().position(|slot| slot.id == stream)?;
        Some(self.slots.swap_remove(at))
    }
}

impl Shared {
    fn pump(&mut self, notes: &mut Vec<Note>) {
        self.send_bodies();
        // Bound: each pass opens one queued call or stops; at most QUEUED_MAX are queued.
        for _ in 0..QUEUED_MAX {
            let ready = self.connection.as_ref().is_some_and(Connection::can_open);
            if !ready {
                break;
            }
            let Some((call, request)) = self.queued.pop_front() else {
                break;
            };
            self.open(call, request, notes);
        }
    }

    fn send_bodies(&mut self) {
        let Some(connection) = self.connection.as_mut() else {
            return;
        };
        for slot in &mut self.slots {
            let Some((body, at)) = slot.body.take() else {
                continue;
            };
            let rest = slot.request.body.get(at..).unwrap_or_default();
            slot.body = match connection.send_body(body, rest, true, &mut self.out) {
                BodySent::More { body, taken } => Some((body, at + taken)),
                BodySent::Done { .. } | BodySent::Gone(_) => None,
            };
        }
    }

    pub(crate) fn take_write(&mut self, now_ms: u64, notes: &mut Vec<Note>) -> Option<Vec<u8>> {
        if self.calls() == 0 && self.idle_since_ms.is_none() {
            self.idle_since_ms = Some(now_ms);
        }
        if self.out.is_empty() {
            return self.flush_tls();
        }
        let plain = core::mem::take(&mut self.out);
        let mut steps = Vec::new();
        let written = tls_write(&mut self.tls, &plain, &mut steps);
        let handed = plain.len();
        for slot in &mut self.slots {
            slot.sent = slot.sent.after_write(handed);
        }
        if let Some(connection) = self.connection.as_mut() {
            connection.flushed();
        }
        if let Err(error) = written {
            self.end(error, notes);
        }
        let mut bytes = Vec::new();
        for step in steps {
            if let Step::Write(piece) = step {
                bytes.extend_from_slice(&piece);
            }
        }
        if let Some(rest) = self.flush_tls() {
            bytes.extend_from_slice(&rest);
        }
        (!bytes.is_empty()).then_some(bytes)
    }

    fn flush_tls(&mut self) -> Option<Vec<u8>> {
        let pending = self.tls.output();
        if pending.is_empty() {
            return None;
        }
        let bytes = pending.to_vec();
        self.tls.consume_output(bytes.len());
        Some(bytes)
    }

    pub(crate) fn close(mut self) -> Option<Vec<u8>> {
        if sim_canary!("wasm-h2-closes-silently") {
            return None;
        }
        if let Some(connection) = self.connection.take() {
            connection.go_away(&mut self.out);
        }
        let plain = core::mem::take(&mut self.out);
        let mut steps = Vec::new();
        let _ = tls_write(&mut self.tls, &plain, &mut steps);
        self.tls.close();
        let mut bytes = Vec::new();
        for step in steps {
            if let Step::Write(piece) = step {
                bytes.extend_from_slice(&piece);
            }
        }
        if let Some(rest) = self.flush_tls() {
            bytes.extend_from_slice(&rest);
        }
        (!bytes.is_empty()).then_some(bytes)
    }

    pub(crate) fn release_buffers(&mut self) {
        if self.calls() == 0 && self.out.is_empty() {
            self.tls.release_buffers();
            self.plain_in = Vec::new();
            self.out = Vec::new();
        }
    }
}

impl Shared {
    pub(crate) fn lost(&mut self, kind: Option<Kind>, notes: &mut Vec<Note>) {
        let error = kind.map_or(FetchError::ClosedEarly, FetchError::Lost);
        self.end(error, notes);
    }

    fn end(&mut self, error: FetchError, notes: &mut Vec<Note>) {
        if let Some(connection) = self.connection.take()
            && !matches!(error, FetchError::Http2(_))
        {
            connection.go_away(&mut self.out);
        }
        for slot in core::mem::take(&mut self.slots) {
            let again = slot.sent.may_send_again(Loss::Connection)
                || sim_canary!("wasm-h2-resends-written");
            if again {
                notes.push(Note::Again {
                    call: slot.call,
                    request: slot.request,
                    sent: false,
                });
            } else {
                notes.push(Note::Failed(slot.call, error));
            }
        }
        for (call, request) in core::mem::take(&mut self.queued) {
            notes.push(Note::Again {
                call,
                request,
                sent: false,
            });
        }
    }

    fn timed(&self) -> bool {
        self.calls() > usize::from(sim_canary!("wasm-h2-times-only-shared"))
            && !sim_canary!("wasm-h2-stall-unbounded")
    }

    pub(crate) fn wake_ms(&self) -> Option<u64> {
        if !self.timed() || self.connection.is_none() {
            return None;
        }
        let wait_ms = if self.pinged {
            HANDSHAKE_STALL_MS
        } else {
            PING_QUIET_MS
        };
        Some(self.heard_ms.saturating_add(wait_ms))
    }

    pub(crate) fn expire(&mut self, now_ms: u64, notes: &mut Vec<Note>) {
        if !self.timed() {
            return;
        }
        let quiet_ms = now_ms.saturating_sub(self.heard_ms);
        if quiet_ms >= HANDSHAKE_STALL_MS {
            return self.end(FetchError::Silent, notes);
        }
        if quiet_ms >= PING_QUIET_MS
            && !self.pinged
            && let Some(connection) = self.connection.as_mut()
        {
            self.pinged = connection.ping(PING_PAYLOAD, &mut self.out);
        }
    }
}

fn encode(
    connection: &mut Connection,
    request: &Request,
    gzip_asked: bool,
    out: &mut Vec<u8>,
) -> Result<Opened, OpenError> {
    let mut digits = [0_u8; LENGTH_DIGITS_MAX];
    let has_body = !request.body.is_empty();
    let length = (has_body || METHODS_WITH_BODY.contains(&request.method.as_str()))
        .then(|| decimal(request.body.len(), &mut digits));
    let fields: Vec<(&str, &[u8])> = request
        .headers
        .iter()
        .filter(|(name, _)| !http1::set_by_client(name))
        .map(|(name, value)| (name.as_str(), value.as_slice()))
        .chain(length.map(|digits| ("content-length", digits)))
        .chain(gzip_asked.then_some((ACCEPT_ENCODING, http1::GZIP)))
        .collect();
    let head = http2::Request {
        method: &request.method,
        scheme: "https",
        authority: &request.authority,
        path: &request.target,
        fields: &fields,
    };
    connection.open(&head, has_body, out)
}

fn decimal(mut value: usize, digits: &mut [u8; LENGTH_DIGITS_MAX]) -> &[u8] {
    let mut at = LENGTH_DIGITS_MAX;
    // Bound: a usize has at most LENGTH_DIGITS_MAX decimal digits.
    for _ in 0..LENGTH_DIGITS_MAX {
        at -= 1;
        if let Some(digit) = digits.get_mut(at) {
            *digit = b'0' + u8::try_from(value % 10).unwrap_or(0);
        }
        value /= 10;
        if value == 0 {
            break;
        }
    }
    digits.get(at..).unwrap_or_default()
}
