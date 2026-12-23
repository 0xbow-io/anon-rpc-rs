use alloc::vec::Vec;

use crate::bounds::{
    ANSWERS_UNSENT_MAX, CONNECTION_WINDOW_BYTES, CONTINUATIONS_MAX, HEADER_BLOCK_BYTES_MAX,
    HEADER_LIST_BYTES_MAX, IDLE_FRAMES_MAX, IDLE_REFILL_MS, INTERIM_HEADS_MAX,
    PEER_STREAMS_ASSUMED, PINGS_UNANSWERED_MAX, PROGRESS_BYTES_MIN, REQUEST_FIELDS_MAX,
    SPARE_FIELDS_BYTES_MAX, STREAM_WINDOW_BYTES, STREAM_WINDOW_BYTES_MAX, STREAMS_MAX,
};
use crate::fields::Fields;
use crate::frame::{
    self, ACK, CONTINUATION, DATA, END_HEADERS, END_STREAM, ErrorCode, FRAME_BYTES_DEFAULT,
    FRAME_BYTES_LIMIT, FRAME_HEADER_BYTES, FrameHeader, GOAWAY, GOAWAY_BYTES_MIN, HEADERS, PING,
    PING_BYTES, PREFACE, PRIORITY, PRIORITY_BYTES, PRIORITY_FLAG, PUSH_PROMISE, RST_STREAM,
    RST_STREAM_BYTES, SETTING_BYTES, SETTINGS, STREAM_ID_LIMIT, WINDOW_DEFAULT, WINDOW_LIMIT,
    WINDOW_UPDATE, WINDOW_UPDATE_BYTES,
};
use crate::hpack::{Decoder, Encoder, HpackError, Indexing};
use crate::message::{self, Request, RequestError};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StreamId(u32);

impl StreamId {
    pub fn get(self) -> u32 {
        self.0
    }
}

#[derive(Debug)]
pub enum Event<'a> {
    Head {
        stream: StreamId,
        status: u16,
        fields: Fields,
        end: bool,
    },
    Data {
        stream: StreamId,
        data: &'a [u8],
        end: bool,
    },
    Reset {
        stream: StreamId,
        code: ErrorCode,
        unprocessed: bool,
    },
    Failed {
        stream: StreamId,
        error: StreamError,
    },
    Away {
        last_stream: u32,
        code: ErrorCode,
    },
    Settings,
    Writable,
    Pong([u8; PING_BYTES]),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StreamError {
    Malformed,
    HeadersTooLarge,
    TooManyInterims,
    FlowControl,
    WindowIncrement,
    Closed,
    FrameSize,
}

impl StreamError {
    pub fn code(self) -> ErrorCode {
        match self {
            StreamError::Malformed
            | StreamError::HeadersTooLarge
            | StreamError::TooManyInterims
            | StreamError::WindowIncrement => ErrorCode::PROTOCOL_ERROR,
            StreamError::FlowControl => ErrorCode::FLOW_CONTROL_ERROR,
            StreamError::Closed => ErrorCode::STREAM_CLOSED,
            StreamError::FrameSize => ErrorCode::FRAME_SIZE_ERROR,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Violation {
    Preface,
    FrameSize,
    StreamZero,
    IdleStream,
    Padding,
    FlowControl,
    WindowIncrement,
    SettingValue,
    Push,
    Continuation,
    HeaderBlockTooLarge,
    Compression(HpackError),
    IdleFrames,
    AnswersUnsent,
}

impl Violation {
    pub fn code(self) -> ErrorCode {
        match self {
            Violation::Preface
            | Violation::StreamZero
            | Violation::IdleStream
            | Violation::Padding
            | Violation::WindowIncrement
            | Violation::SettingValue
            | Violation::Push
            | Violation::Continuation => ErrorCode::PROTOCOL_ERROR,
            Violation::FrameSize => ErrorCode::FRAME_SIZE_ERROR,
            Violation::FlowControl => ErrorCode::FLOW_CONTROL_ERROR,
            Violation::Compression(_) => ErrorCode::COMPRESSION_ERROR,
            Violation::HeaderBlockTooLarge | Violation::IdleFrames | Violation::AnswersUnsent => {
                ErrorCode::ENHANCE_YOUR_CALM
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use]
pub struct Failed {
    pub violation: Violation,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpenError {
    Busy,
    GoingAway,
    Exhausted,
    Request(RequestError),
}

#[derive(Debug)]
#[must_use]
pub enum Opened {
    Sent(StreamId),
    Sending(RequestBody),
}

#[derive(Debug, PartialEq, Eq)]
#[must_use]
pub struct RequestBody {
    stream: StreamId,
}

impl RequestBody {
    pub fn stream(&self) -> StreamId {
        self.stream
    }
}

#[derive(Debug, PartialEq, Eq)]
#[must_use]
pub enum BodySent {
    More { body: RequestBody, taken: usize },
    Done { stream: StreamId, taken: usize },
    Gone(StreamId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Send {
    Body,
    Done,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Recv {
    Head,
    Body,
    Done,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PeerPreface {
    Awaiting,
    Settled,
}

#[derive(Debug)]
struct Stream {
    id: u32,
    send: Send,
    recv: Recv,
    send_window: i64,
    recv_window: i64,
    recv_credit: u32,
    read_credit: u32,
    recv_target: u32,
    head_request: bool,
    unreturned: i64,
    length: Option<u64>,
    received: u64,
    interims: u32,
}

#[derive(Clone, Copy, Debug)]
struct Peer {
    max_streams: u32,
    initial_window: i64,
    frame_bytes: u32,
    header_list_bytes: u32,
}

#[derive(Debug)]
struct Block {
    stream: u32,
    end: bool,
    bytes: Vec<u8>,
    continuations: u32,
}

#[derive(Debug)]
pub struct Connection {
    encoder: Encoder,
    decoder: Decoder,
    peer: Peer,
    preface: PeerPreface,
    send_window: i64,
    recv_window: i64,
    recv_credit: u32,
    streams: Vec<Stream>,
    next_id: u32,
    away: Option<u32>,
    block: Option<Block>,
    idle_frames: u32,
    refilled_ms: Option<u64>,
    late_bytes: i64,
    unreturned: i64,
    answers_unsent: u32,
    pings_unanswered: u32,
    settings_unacked: u32,
    trailers: Fields,
    name: Vec<u8>,
}

const _: () =
    assert!(STREAM_WINDOW_BYTES_MAX <= WINDOW_LIMIT && CONNECTION_WINDOW_BYTES <= WINDOW_LIMIT);
const _: () = assert!(STREAM_WINDOW_BYTES <= STREAM_WINDOW_BYTES_MAX);
const _: () = assert!(CONNECTION_WINDOW_BYTES >= WINDOW_DEFAULT);
const _: () = assert!(HEADER_BLOCK_BYTES_MAX >= FRAME_BYTES_DEFAULT as usize);

fn signed(value: u32) -> i64 {
    i64::from(value)
}

fn window_update(out: &mut Vec<u8>, stream: u32, increment: u32) {
    assert!(
        increment > 0 && increment <= WINDOW_LIMIT,
        "an increment is 1 to 2^31-1"
    );
    frame::write_u32_frame(out, WINDOW_UPDATE, stream, increment);
}

fn reset(out: &mut Vec<u8>, stream: u32, code: ErrorCode) {
    frame::write_u32_frame(out, RST_STREAM, stream, code.0);
}

impl Connection {
    pub fn start(out: &mut Vec<u8>) -> Connection {
        out.extend_from_slice(PREFACE);
        let settings: [(u16, u32); 3] = [
            (frame::SETTINGS_ENABLE_PUSH, 0),
            (frame::SETTINGS_INITIAL_WINDOW_SIZE, STREAM_WINDOW_BYTES),
            (frame::SETTINGS_MAX_HEADER_LIST_SIZE, HEADER_LIST_BYTES_MAX),
        ];
        frame::write_header(out, settings.len() * SETTING_BYTES, SETTINGS, 0, 0);
        for (id, value) in settings {
            out.extend_from_slice(&id.to_be_bytes());
            out.extend_from_slice(&value.to_be_bytes());
        }
        window_update(out, 0, CONNECTION_WINDOW_BYTES - WINDOW_DEFAULT);
        Connection {
            encoder: Encoder::new(),
            decoder: Decoder::new(),
            peer: Peer {
                max_streams: PEER_STREAMS_ASSUMED,
                initial_window: signed(WINDOW_DEFAULT),
                frame_bytes: FRAME_BYTES_DEFAULT,
                header_list_bytes: u32::MAX,
            },
            preface: PeerPreface::Awaiting,
            send_window: signed(WINDOW_DEFAULT),
            recv_window: signed(CONNECTION_WINDOW_BYTES),
            recv_credit: 0,
            streams: Vec::new(),
            next_id: 1,
            away: None,
            block: None,
            idle_frames: 0,
            refilled_ms: None,
            late_bytes: 0,
            unreturned: 0,
            answers_unsent: 0,
            pings_unanswered: 0,
            settings_unacked: 1,
            trailers: Fields::new(),
            name: Vec::new(),
        }
    }

    pub fn spare_bytes(&self) -> usize {
        self.trailers.capacity_bytes()
    }

    pub fn active_streams(&self) -> usize {
        self.streams.len()
    }

    pub fn stream_limit(&self) -> u32 {
        self.peer.max_streams.min(STREAMS_MAX)
    }

    pub fn can_open(&self) -> bool {
        self.away.is_none()
            && self.next_id <= STREAM_ID_LIMIT
            && self.streams.len() < self.stream_limit() as usize
    }

    pub fn is_going_away(&self) -> bool {
        self.away.is_some() || self.next_id > STREAM_ID_LIMIT
    }

    pub fn is_settled(&self) -> bool {
        self.preface == PeerPreface::Settled
    }

    pub fn flushed(&mut self) {
        self.answers_unsent = 0;
    }

    pub fn send_window(&self) -> i64 {
        self.send_window
    }

    fn find(&self, id: u32) -> Option<usize> {
        self.streams
            .binary_search_by_key(&id, |stream| stream.id)
            .ok()
    }

    fn is_idle_id(&self, id: u32) -> bool {
        id.is_multiple_of(2) || id >= self.next_id
    }

    pub fn open(
        &mut self,
        request: &Request<'_>,
        has_body: bool,
        out: &mut Vec<u8>,
    ) -> Result<Opened, OpenError> {
        if self.away.is_some() {
            return Err(OpenError::GoingAway);
        }
        if self.next_id > STREAM_ID_LIMIT {
            return Err(OpenError::Exhausted);
        }
        if self.streams.len() >= self.stream_limit() as usize {
            return Err(OpenError::Busy);
        }
        message::check_request(request, REQUEST_FIELDS_MAX).map_err(OpenError::Request)?;
        if request_list_bytes(request) > u64::from(self.peer.header_list_bytes) {
            return Err(OpenError::Request(RequestError::TooLarge));
        }
        let id = self.next_id;
        self.next_id += 2;
        self.write_request(id, request, !has_body, out);
        let stream = Stream {
            id,
            send: if has_body { Send::Body } else { Send::Done },
            recv: Recv::Head,
            send_window: self.peer.initial_window,
            recv_window: signed(STREAM_WINDOW_BYTES),
            recv_credit: 0,
            read_credit: 0,
            recv_target: STREAM_WINDOW_BYTES,
            head_request: request.method == "HEAD",
            unreturned: 0,
            length: None,
            received: 0,
            interims: 0,
        };
        assert!(
            self.streams.last().is_none_or(|last| last.id < id),
            "stream ids grow, so the table stays sorted"
        );
        self.streams.push(stream);
        let stream = StreamId(id);
        Ok(if has_body {
            Opened::Sending(RequestBody { stream })
        } else {
            Opened::Sent(stream)
        })
    }

    fn write_request(&mut self, id: u32, request: &Request<'_>, end: bool, out: &mut Vec<u8>) {
        let header_at = out.len();
        frame::write_header(out, 0, HEADERS, 0, id);
        let block_at = out.len();
        self.encoder.begin(out);
        let pseudo: [(&[u8], &str); 4] = [
            (b":method", request.method),
            (b":scheme", request.scheme),
            (b":authority", request.authority),
            (b":path", request.path),
        ];
        for (name, value) in pseudo {
            self.encoder
                .field(name, value.as_bytes(), Indexing::Incremental, out);
        }
        for (name, value) in request.fields {
            self.name.clear();
            self.name
                .extend(name.bytes().map(|byte| byte.to_ascii_lowercase()));
            let indexing = indexing_of(&self.name);
            self.encoder.field(&self.name, value, indexing, out);
        }
        let block_bytes = out.len() - block_at;
        let frame_bytes = self.peer.frame_bytes as usize;
        let end_flag = if end { END_STREAM } else { 0 };
        if block_bytes <= frame_bytes {
            frame::patch_length(out, header_at, block_bytes);
            if let Some(flags) = out.get_mut(header_at + 4) {
                *flags = END_HEADERS | end_flag;
            }
            return;
        }
        let block = out.split_off(block_at);
        out.truncate(header_at);
        let mut pieces = block.chunks(frame_bytes).peekable();
        let mut kind = HEADERS;
        let mut flags = end_flag;
        // Bound: each turn writes one piece of a block cut into frames.
        while let Some(piece) = pieces.next() {
            if pieces.peek().is_none() {
                flags |= END_HEADERS;
            }
            frame::write_header(out, piece.len(), kind, flags, id);
            out.extend_from_slice(piece);
            kind = CONTINUATION;
            flags = 0;
        }
    }

    pub fn send_capacity(&self, body: &RequestBody) -> usize {
        let Some(at) = self.find(body.stream.0) else {
            return 0;
        };
        let stream_window = self.streams.get(at).map_or(0, |stream| stream.send_window);
        let window = stream_window.min(self.send_window).max(0);
        usize::try_from(window).unwrap_or(0)
    }

    pub fn send_body(
        &mut self,
        body: RequestBody,
        data: &[u8],
        last: bool,
        out: &mut Vec<u8>,
    ) -> BodySent {
        let id = body.stream.0;
        let Some(at) = self.find(id) else {
            return BodySent::Gone(body.stream);
        };
        let mut taken = 0;
        let frame_bytes = self.peer.frame_bytes as usize;
        // Bound: each turn frames at least one byte, or the empty last frame, then ends.
        loop {
            let room = self.send_capacity(&body).min(frame_bytes);
            let piece = (data.len() - taken).min(room);
            let ends = last && taken + piece == data.len();
            if piece == 0 && !ends {
                break;
            }
            let flags = if ends { END_STREAM } else { 0 };
            frame::write_header(out, piece, DATA, flags, id);
            out.extend_from_slice(data.get(taken..taken + piece).unwrap_or_default());
            taken += piece;
            let charged = signed(u32::try_from(piece).unwrap_or(u32::MAX));
            self.send_window -= charged;
            self.unreturned += charged;
            if let Some(stream) = self.streams.get_mut(at) {
                stream.send_window -= charged;
                stream.unreturned += charged;
            }
            if ends {
                self.end_send(at);
                return BodySent::Done {
                    stream: body.stream,
                    taken,
                };
            }
        }
        BodySent::More { body, taken }
    }

    fn end_send(&mut self, at: usize) {
        let Some(stream) = self.streams.get_mut(at) else {
            return;
        };
        stream.send = Send::Done;
        if stream.recv == Recv::Done {
            self.streams.remove(at);
        }
    }

    pub fn cancel(&mut self, stream: StreamId, out: &mut Vec<u8>) {
        let Some(at) = self.find(stream.0) else {
            return;
        };
        let removed = self.streams.remove(at);
        self.expect_late(&removed);
        reset(out, removed.id, ErrorCode::CANCEL);
    }

    pub fn advance(&mut self, now_ms: u64) {
        let Some(refilled_ms) = self.refilled_ms else {
            self.refilled_ms = Some(now_ms);
            return;
        };
        let refills = now_ms.saturating_sub(refilled_ms) / IDLE_REFILL_MS;
        if refills == 0 {
            return;
        }
        self.refilled_ms = Some(refilled_ms + refills * IDLE_REFILL_MS);
        let refills = u32::try_from(refills).unwrap_or(u32::MAX);
        self.idle_frames = self.idle_frames.saturating_sub(refills);
    }

    fn expect_late(&mut self, removed: &Stream) {
        if removed.recv == Recv::Body || removed.recv == Recv::Head {
            self.late_bytes =
                (self.late_bytes + removed.recv_window.max(0)).min(signed(CONNECTION_WINDOW_BYTES));
        }
    }

    fn spend_late(&mut self, length: u32) -> bool {
        let charge = signed(length).max(signed(PROGRESS_BYTES_MIN));
        if length == 0 || charge > self.late_bytes {
            return false;
        }
        self.late_bytes -= charge;
        true
    }

    pub fn consumed(&mut self, stream: StreamId, bytes: usize, out: &mut Vec<u8>) {
        let bytes = u32::try_from(bytes).unwrap_or(u32::MAX);
        self.credit_stream(stream.0, bytes, true, out);
    }

    fn credit_stream(&mut self, id: u32, bytes: u32, read: bool, out: &mut Vec<u8>) {
        if let Some(at) = self.find(id)
            && let Some(record) = self.streams.get_mut(at)
            && record.recv == Recv::Body
        {
            record.recv_credit = record.recv_credit.saturating_add(bytes);
            if read {
                record.read_credit = record.read_credit.saturating_add(bytes);
            }
            if record.recv_credit >= record.recv_target / 2 {
                let doubles = record.read_credit >= record.recv_target / 2;
                let grown = if doubles {
                    record.read_credit = 0;
                    (record.recv_target * 2).min(STREAM_WINDOW_BYTES_MAX)
                } else {
                    record.recv_target
                };
                let increment = record.recv_credit + (grown - record.recv_target);
                record.recv_target = grown;
                window_update(out, record.id, increment);
                record.recv_window += signed(increment);
                record.recv_credit = 0;
            }
        }
    }

    fn credit_connection(&mut self, bytes: u32, out: &mut Vec<u8>) {
        self.recv_credit = self.recv_credit.saturating_add(bytes);
        if self.recv_credit >= CONNECTION_WINDOW_BYTES / 2 {
            window_update(out, 0, self.recv_credit);
            self.recv_window += signed(self.recv_credit);
            self.recv_credit = 0;
        }
    }

    pub fn ping(&mut self, payload: [u8; PING_BYTES], out: &mut Vec<u8>) -> bool {
        if self.pings_unanswered >= PINGS_UNANSWERED_MAX {
            return false;
        }
        self.pings_unanswered += 1;
        frame::write_header(out, PING_BYTES, PING, 0, 0);
        out.extend_from_slice(&payload);
        true
    }

    pub fn go_away(self, out: &mut Vec<u8>) {
        write_goaway(out, ErrorCode::NO_ERROR);
    }

    pub fn read<F: FnMut(Event<'_>)>(
        mut self,
        input: &[u8],
        out: &mut Vec<u8>,
        on: &mut F,
    ) -> Result<(Connection, usize), Failed> {
        let mut used = 0;
        // Bound: each turn takes one whole frame, at least FRAME_HEADER_BYTES of the input.
        while let Some(header) = FrameHeader::parse(input.get(used..).unwrap_or_default()) {
            if header.length > FRAME_BYTES_DEFAULT {
                return Err(self.fail(Violation::FrameSize, out));
            }
            let start = used + FRAME_HEADER_BYTES;
            let end = start + header.length as usize;
            let Some(payload) = input.get(start..end) else {
                break;
            };
            if let Err(violation) = self.frame(header, payload, out, on) {
                return Err(self.fail(violation, out));
            }
            used = end;
        }
        if let [high, middle, low, ..] = *input.get(used..).unwrap_or_default()
            && u32::from_be_bytes([0, high, middle, low]) > FRAME_BYTES_DEFAULT
        {
            return Err(self.fail(Violation::FrameSize, out));
        }
        assert!(used <= input.len(), "a read takes bytes it was given");
        Ok((self, used))
    }

    fn fail(self, violation: Violation, out: &mut Vec<u8>) -> Failed {
        write_goaway(out, violation.code());
        drop(self);
        Failed { violation }
    }

    fn frame<F: FnMut(Event<'_>)>(
        &mut self,
        header: FrameHeader,
        payload: &[u8],
        out: &mut Vec<u8>,
        on: &mut F,
    ) -> Result<(), Violation> {
        if let Some(block) = &self.block
            && (header.kind != CONTINUATION || header.stream != block.stream)
        {
            return Err(Violation::Continuation);
        }
        if self.preface == PeerPreface::Awaiting && (header.kind != SETTINGS || header.has(ACK)) {
            return Err(Violation::Preface);
        }
        let progressed = match header.kind {
            DATA => self.data(header, payload, out, on)?,
            HEADERS => self.headers(header, payload, out, on)?,
            PRIORITY => Self::priority(header, payload)?,
            RST_STREAM => self.rst_stream(header, payload, on)?,
            SETTINGS => self.settings(header, payload, out, on)?,
            PUSH_PROMISE => return Err(Violation::Push),
            PING => self.ping_frame(header, payload, out, on)?,
            GOAWAY => self.goaway(header, payload, on)?,
            WINDOW_UPDATE => self.window_update_frame(header, payload, out, on)?,
            CONTINUATION => self.continuation(header, payload, out, on)?,
            _ => false,
        };
        if progressed {
            self.idle_frames = 0;
        } else {
            self.idle_frames += 1;
            if self.idle_frames > IDLE_FRAMES_MAX {
                return Err(Violation::IdleFrames);
            }
        }
        Ok(())
    }

    fn stream_error<F: FnMut(Event<'_>)>(
        &mut self,
        at: usize,
        error: StreamError,
        out: &mut Vec<u8>,
        on: &mut F,
    ) {
        let removed = self.streams.remove(at);
        self.expect_late(&removed);
        reset(out, removed.id, error.code());
        on(Event::Failed {
            stream: StreamId(removed.id),
            error,
        });
    }

    fn take_data(
        &mut self,
        header: FrameHeader,
        payload: &[u8],
        out: &mut Vec<u8>,
    ) -> Result<Option<usize>, Violation> {
        if header.stream == 0 {
            return Err(Violation::StreamZero);
        }
        let length = signed(header.length);
        if length > self.recv_window {
            return Err(Violation::FlowControl);
        }
        self.recv_window -= length;
        if frame::unpadded(&header, payload).is_none() {
            return Err(Violation::Padding);
        }
        let Some(at) = self.find(header.stream) else {
            if self.is_idle_id(header.stream) {
                return Err(Violation::IdleStream);
            }
            self.credit_connection(header.length, out);
            return Ok(None);
        };
        Ok(Some(at))
    }

    fn data<F: FnMut(Event<'_>)>(
        &mut self,
        header: FrameHeader,
        payload: &[u8],
        out: &mut Vec<u8>,
        on: &mut F,
    ) -> Result<bool, Violation> {
        let Some(at) = self.take_data(header, payload, out)? else {
            return Ok(self.spend_late(header.length));
        };
        let (start, end) = frame::unpadded(&header, payload).unwrap_or((0, 0));
        let data = payload.get(start..end).unwrap_or_default();
        let padding = header.length - u32::try_from(data.len()).unwrap_or(0);
        let Some(stream) = self.streams.get_mut(at) else {
            return Ok(false);
        };
        let ends = header.has(END_STREAM);
        let length = signed(header.length);
        let failure = if stream.recv != Recv::Body {
            Some(if stream.recv == Recv::Done {
                StreamError::Closed
            } else {
                StreamError::Malformed
            })
        } else if length > stream.recv_window {
            Some(StreamError::FlowControl)
        } else {
            stream.recv_window -= length;
            stream.received = stream.received.saturating_add(data.len() as u64);
            let over = stream
                .length
                .is_some_and(|expected| stream.received > expected);
            let short = ends
                && stream
                    .length
                    .is_some_and(|expected| stream.received != expected);
            (over || short).then_some(StreamError::Malformed)
        };
        if let Some(error) = failure {
            self.credit_connection(header.length, out);
            self.stream_error(at, error, out, on);
            return Ok(true);
        }
        let id = StreamId(stream.id);
        self.credit_connection(header.length, out);
        if padding > 0 {
            self.credit_stream(id.0, padding, false, out);
        }
        if ends {
            self.end_recv(at);
        }
        on(Event::Data {
            stream: id,
            data,
            end: ends,
        });
        Ok(!data.is_empty() || ends)
    }

    fn end_recv(&mut self, at: usize) {
        let Some(stream) = self.streams.get_mut(at) else {
            return;
        };
        stream.recv = Recv::Done;
        if stream.send == Send::Done {
            self.streams.remove(at);
        }
    }

    fn headers<F: FnMut(Event<'_>)>(
        &mut self,
        header: FrameHeader,
        payload: &[u8],
        out: &mut Vec<u8>,
        on: &mut F,
    ) -> Result<bool, Violation> {
        if header.stream == 0 {
            return Err(Violation::StreamZero);
        }
        let (mut start, end) = frame::unpadded(&header, payload).ok_or(Violation::Padding)?;
        if header.has(PRIORITY_FLAG) {
            start += PRIORITY_BYTES;
            if start > end {
                return Err(Violation::FrameSize);
            }
        }
        let fragment = payload.get(start..end).unwrap_or_default();
        let ends = header.has(END_STREAM);
        if header.has(END_HEADERS) {
            return self.block_done(header.stream, fragment, ends, out, on);
        }
        if fragment.len() > HEADER_BLOCK_BYTES_MAX {
            return Err(Violation::HeaderBlockTooLarge);
        }
        self.block = Some(Block {
            stream: header.stream,
            end: ends,
            bytes: fragment.to_vec(),
            continuations: 0,
        });
        Ok(false)
    }

    fn continuation<F: FnMut(Event<'_>)>(
        &mut self,
        header: FrameHeader,
        payload: &[u8],
        out: &mut Vec<u8>,
        on: &mut F,
    ) -> Result<bool, Violation> {
        let Some(mut block) = self.block.take() else {
            return Err(Violation::Continuation);
        };
        block.continuations += 1;
        if block.continuations > CONTINUATIONS_MAX {
            return Err(Violation::HeaderBlockTooLarge);
        }
        if block.bytes.len() + payload.len() > HEADER_BLOCK_BYTES_MAX {
            return Err(Violation::HeaderBlockTooLarge);
        }
        block.bytes.extend_from_slice(payload);
        if !header.has(END_HEADERS) {
            self.block = Some(block);
            return Ok(false);
        }
        self.block_done(block.stream, &block.bytes, block.end, out, on)
    }

    fn block_done<F: FnMut(Event<'_>)>(
        &mut self,
        id: u32,
        block: &[u8],
        ends: bool,
        out: &mut Vec<u8>,
        on: &mut F,
    ) -> Result<bool, Violation> {
        let wants_head = self
            .find(id)
            .and_then(|at| self.streams.get(at))
            .map(|stream| stream.recv);
        let mut fields = if wants_head == Some(Recv::Head) {
            Fields::new()
        } else {
            core::mem::take(&mut self.trailers)
        };
        fields.clear();
        fields.reserve(block.len(), HEADER_LIST_BYTES_MAX as usize);
        let decoded = self
            .decoder
            .decode(block, &mut fields, HEADER_LIST_BYTES_MAX as usize)
            .map_err(Violation::Compression)?;
        let Some(at) = self.find(id) else {
            self.keep_spare(fields);
            if self.is_idle_id(id) {
                return Err(Violation::IdleStream);
            }
            return Ok(false);
        };
        if decoded.oversized {
            self.keep_spare(fields);
            self.stream_error(at, StreamError::HeadersTooLarge, out, on);
            return Ok(true);
        }
        if wants_head == Some(Recv::Head) {
            self.response_head(at, fields, ends, out, on);
        } else {
            self.trailers_done(at, &fields, ends, out, on);
            self.keep_spare(fields);
        }
        Ok(true)
    }

    fn keep_spare(&mut self, mut fields: Fields) {
        fields.clear();
        if fields.capacity_bytes() <= SPARE_FIELDS_BYTES_MAX {
            self.trailers = fields;
        }
    }

    fn response_head<F: FnMut(Event<'_>)>(
        &mut self,
        at: usize,
        mut fields: Fields,
        ends: bool,
        out: &mut Vec<u8>,
        on: &mut F,
    ) {
        let Ok(head) = message::check_response(&mut fields) else {
            self.stream_error(at, StreamError::Malformed, out, on);
            return;
        };
        let Some(stream) = self.streams.get_mut(at) else {
            return;
        };
        if head.status < 200 {
            stream.interims += 1;
            let error = if head.status == 101 || ends {
                Some(StreamError::Malformed)
            } else if stream.interims > INTERIM_HEADS_MAX {
                Some(StreamError::TooManyInterims)
            } else {
                None
            };
            if let Some(error) = error {
                self.stream_error(at, error, out, on);
            }
            return;
        }
        let bodiless = stream.head_request || head.status == 204 || head.status == 304;
        stream.length = if bodiless { Some(0) } else { head.length };
        if ends && stream.length.is_some_and(|expected| expected != 0) {
            self.stream_error(at, StreamError::Malformed, out, on);
            return;
        }
        stream.recv = Recv::Body;
        let id = StreamId(stream.id);
        if ends {
            self.end_recv(at);
        }
        on(Event::Head {
            stream: id,
            status: head.status,
            fields,
            end: ends,
        });
    }

    fn trailers_done<F: FnMut(Event<'_>)>(
        &mut self,
        at: usize,
        fields: &Fields,
        ends: bool,
        out: &mut Vec<u8>,
        on: &mut F,
    ) {
        let Some(stream) = self.streams.get(at) else {
            return;
        };
        let short = stream
            .length
            .is_some_and(|expected| expected != stream.received);
        let error = if stream.recv == Recv::Done {
            Some(StreamError::Closed)
        } else if !ends || short || message::check_trailers(fields).is_err() {
            Some(StreamError::Malformed)
        } else {
            None
        };
        if let Some(error) = error {
            self.stream_error(at, error, out, on);
            return;
        }
        let id = StreamId(stream.id);
        self.end_recv(at);
        on(Event::Data {
            stream: id,
            data: &[],
            end: true,
        });
    }

    fn priority(header: FrameHeader, payload: &[u8]) -> Result<bool, Violation> {
        if header.stream == 0 {
            return Err(Violation::StreamZero);
        }
        if payload.len() != PRIORITY_BYTES {
            return Err(Violation::FrameSize);
        }
        Ok(false)
    }

    fn rst_stream<F: FnMut(Event<'_>)>(
        &mut self,
        header: FrameHeader,
        payload: &[u8],
        on: &mut F,
    ) -> Result<bool, Violation> {
        if header.stream == 0 {
            return Err(Violation::StreamZero);
        }
        if payload.len() != RST_STREAM_BYTES {
            return Err(Violation::FrameSize);
        }
        let Some(at) = self.find(header.stream) else {
            if self.is_idle_id(header.stream) {
                return Err(Violation::IdleStream);
            }
            return Ok(false);
        };
        let removed = self.streams.remove(at);
        let code = ErrorCode(frame::read_u32(payload, 0));
        on(Event::Reset {
            stream: StreamId(removed.id),
            code,
            unprocessed: code == ErrorCode::REFUSED_STREAM,
        });
        Ok(true)
    }

    fn settings<F: FnMut(Event<'_>)>(
        &mut self,
        header: FrameHeader,
        payload: &[u8],
        out: &mut Vec<u8>,
        on: &mut F,
    ) -> Result<bool, Violation> {
        if header.stream != 0 {
            return Err(Violation::StreamZero);
        }
        if header.has(ACK) {
            if !payload.is_empty() {
                return Err(Violation::FrameSize);
            }
            let expected = self.settings_unacked > 0;
            self.settings_unacked = self.settings_unacked.saturating_sub(1);
            return Ok(expected);
        }
        if !payload.len().is_multiple_of(SETTING_BYTES) {
            return Err(Violation::FrameSize);
        }
        let first = self.preface == PeerPreface::Awaiting;
        for setting in payload.as_chunks::<SETTING_BYTES>().0 {
            let [i0, i1, v0, v1, v2, v3] = *setting;
            let id = u16::from_be_bytes([i0, i1]);
            self.setting(id, u32::from_be_bytes([v0, v1, v2, v3]))?;
        }
        frame::write_header(out, 0, SETTINGS, ACK, 0);
        self.answered()?;
        self.preface = PeerPreface::Settled;
        on(Event::Settings);
        on(Event::Writable);
        Ok(first)
    }

    fn setting(&mut self, id: u16, value: u32) -> Result<(), Violation> {
        match id {
            frame::SETTINGS_HEADER_TABLE_SIZE => {
                self.encoder.set_peer_table_bytes(value as usize);
            }
            frame::SETTINGS_ENABLE_PUSH
            | frame::SETTINGS_ENABLE_CONNECT_PROTOCOL
            | frame::SETTINGS_NO_RFC7540_PRIORITIES
                if value > 1 =>
            {
                return Err(Violation::SettingValue);
            }
            frame::SETTINGS_ENABLE_PUSH if value == 1 => return Err(Violation::SettingValue),
            frame::SETTINGS_MAX_CONCURRENT_STREAMS => self.peer.max_streams = value,
            frame::SETTINGS_INITIAL_WINDOW_SIZE => {
                if value > WINDOW_LIMIT {
                    return Err(Violation::FlowControl);
                }
                let delta = signed(value) - self.peer.initial_window;
                for stream in &mut self.streams {
                    stream.send_window += delta;
                    if stream.send_window > signed(WINDOW_LIMIT) {
                        return Err(Violation::FlowControl);
                    }
                }
                self.peer.initial_window = signed(value);
            }
            frame::SETTINGS_MAX_FRAME_SIZE => {
                if !(FRAME_BYTES_DEFAULT..=FRAME_BYTES_LIMIT).contains(&value) {
                    return Err(Violation::SettingValue);
                }
                self.peer.frame_bytes = value;
            }
            frame::SETTINGS_MAX_HEADER_LIST_SIZE => self.peer.header_list_bytes = value,
            _ => {}
        }
        Ok(())
    }

    fn answered(&mut self) -> Result<(), Violation> {
        self.answers_unsent += 1;
        if self.answers_unsent > ANSWERS_UNSENT_MAX {
            return Err(Violation::AnswersUnsent);
        }
        Ok(())
    }

    fn ping_frame<F: FnMut(Event<'_>)>(
        &mut self,
        header: FrameHeader,
        payload: &[u8],
        out: &mut Vec<u8>,
        on: &mut F,
    ) -> Result<bool, Violation> {
        if header.stream != 0 {
            return Err(Violation::StreamZero);
        }
        let Ok(opaque) = <[u8; PING_BYTES]>::try_from(payload) else {
            return Err(Violation::FrameSize);
        };
        if header.has(ACK) {
            let expected = self.pings_unanswered > 0;
            self.pings_unanswered = self.pings_unanswered.saturating_sub(1);
            if expected {
                on(Event::Pong(opaque));
            }
            return Ok(expected);
        }
        frame::write_header(out, PING_BYTES, PING, ACK, 0);
        out.extend_from_slice(&opaque);
        self.answered()?;
        Ok(false)
    }

    fn goaway<F: FnMut(Event<'_>)>(
        &mut self,
        header: FrameHeader,
        payload: &[u8],
        on: &mut F,
    ) -> Result<bool, Violation> {
        if header.stream != 0 {
            return Err(Violation::StreamZero);
        }
        if payload.len() < GOAWAY_BYTES_MIN {
            return Err(Violation::FrameSize);
        }
        let last = frame::read_u32(payload, 0) & STREAM_ID_LIMIT;
        let first = self.away.is_none();
        let last = self.away.map_or(last, |earlier| earlier.min(last));
        let code = ErrorCode(frame::read_u32(payload, 4));
        self.away = Some(last);
        let kept = self.streams.partition_point(|stream| stream.id <= last);
        let refused_any = kept < self.streams.len();
        for refused in self.streams.drain(kept..) {
            on(Event::Reset {
                stream: StreamId(refused.id),
                code,
                unprocessed: true,
            });
        }
        on(Event::Away {
            last_stream: last,
            code,
        });
        Ok(first || refused_any)
    }

    fn window_update_frame<F: FnMut(Event<'_>)>(
        &mut self,
        header: FrameHeader,
        payload: &[u8],
        out: &mut Vec<u8>,
        on: &mut F,
    ) -> Result<bool, Violation> {
        if payload.len() != WINDOW_UPDATE_BYTES {
            return Err(Violation::FrameSize);
        }
        let increment = signed(frame::read_u32(payload, 0) & WINDOW_LIMIT);
        if header.stream == 0 {
            if increment == 0 {
                return Err(Violation::WindowIncrement);
            }
            let credited = self.unreturned > 0;
            let charge = increment.max(signed(PROGRESS_BYTES_MIN));
            self.unreturned = (self.unreturned - charge).max(0);
            self.send_window += increment;
            if self.send_window > signed(WINDOW_LIMIT) {
                return Err(Violation::FlowControl);
            }
            on(Event::Writable);
            return Ok(credited);
        }
        let Some(at) = self.find(header.stream) else {
            if self.is_idle_id(header.stream) {
                return Err(Violation::IdleStream);
            }
            return Ok(false);
        };
        let Some(stream) = self.streams.get_mut(at) else {
            return Ok(false);
        };
        let credited = stream.unreturned > 0;
        let charge = increment.max(signed(PROGRESS_BYTES_MIN));
        stream.unreturned = (stream.unreturned - charge).max(0);
        stream.send_window += increment;
        let error = if increment == 0 {
            Some(StreamError::WindowIncrement)
        } else if stream.send_window > signed(WINDOW_LIMIT) {
            Some(StreamError::FlowControl)
        } else {
            None
        };
        if let Some(error) = error {
            self.stream_error(at, error, out, on);
            return Ok(true);
        }
        on(Event::Writable);
        Ok(credited)
    }
}

fn write_goaway(out: &mut Vec<u8>, code: ErrorCode) {
    frame::write_header(out, GOAWAY_BYTES_MIN, GOAWAY, 0, 0);
    out.extend_from_slice(&0_u32.to_be_bytes());
    out.extend_from_slice(&code.0.to_be_bytes());
}

fn indexing_of(name: &[u8]) -> Indexing {
    match name {
        b"authorization" | b"proxy-authorization" | b"cookie" => Indexing::Never,
        b"content-length" => Indexing::Without,
        _ => Indexing::Incremental,
    }
}

fn request_list_bytes(request: &Request<'_>) -> u64 {
    let pseudo = [
        (":method".len(), request.method.len()),
        (":scheme".len(), request.scheme.len()),
        (":authority".len(), request.authority.len()),
        (":path".len(), request.path.len()),
    ];
    let line =
        |(name, value): (usize, usize)| (name + value + crate::hpack::ENTRY_OVERHEAD_BYTES) as u64;
    let regular = request
        .fields
        .iter()
        .map(|(name, value)| (name.len(), value.len()));
    pseudo.into_iter().chain(regular).map(line).sum()
}
