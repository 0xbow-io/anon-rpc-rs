use std::{
    future::{Future, poll_fn},
    io,
    pin::Pin,
    pin::pin,
    sync::Arc,
    task::{Context, Poll, Waker},
};

use channel::{mpsc, oneshot};
use poll_loop::{BoxFuture, ByteStream, NetError};
use tls_stream::TlsStream;

use crate::{
    Body, Error, ErrorCode, Headers,
    body::Stream,
    fetch::Origin,
    shelf::{Live, Lone, Shelf},
};

pub(crate) const READ_BYTES: usize = 16 * 1024;
pub(crate) const INBOX_BYTES_FIRST: usize = 4 * 1024;
pub(crate) const INBOX_BYTES_MAX: usize = http1::HEAD_BYTES_MAX + READ_BYTES;
pub(crate) const INTERIM_MAX: u32 = 16;
pub(crate) const CHUNKS_MAX: u32 = 8;
pub(crate) const CHUNK_BYTES: usize = 64 * 1024;
const WRITE_BYTES_MAX: usize = 64 * 1024;
const ERROR_STATUS_MIN: u16 = 400;
const HEAD_FIELDS_MAX: usize = http1::REQUEST_HEADERS_MAX + 1;
const LENGTH_DIGITS_MAX: usize = 20;

const _: () = assert!(READ_BYTES <= http1::HEAD_BYTES_MAX && CHUNKS_MAX > 0);
const _: () = assert!(INBOX_BYTES_FIRST < READ_BYTES);

pub(crate) enum Transport {
    Plain(Box<dyn ByteStream>),
    Tls(Box<TlsStream<Box<dyn ByteStream>>>),
}

impl Transport {
    fn rest(&mut self) -> bool {
        match self {
            Transport::Plain(stream) => stream.rest(),
            Transport::Tls(stream) => stream.rest(),
        }
    }

    fn poll_read(&mut self, cx: &mut Context<'_>, buf: &mut [u8]) -> Poll<Result<usize, NetError>> {
        match self {
            Transport::Plain(stream) => stream.poll_read(cx, buf),
            Transport::Tls(stream) => stream.poll_read(cx, buf),
        }
    }

    fn poll_write(&mut self, cx: &mut Context<'_>, buf: &[u8]) -> Poll<Result<usize, NetError>> {
        match self {
            Transport::Plain(stream) => stream.poll_write(cx, buf),
            Transport::Tls(stream) => stream.poll_write(cx, buf),
        }
    }

    fn poll_read_into(
        &mut self,
        cx: &mut Context<'_>,
        chunk: &mut Vec<u8>,
    ) -> Poll<Result<usize, NetError>> {
        match self {
            Transport::Plain(stream) => stream.poll_read(cx, chunk),
            Transport::Tls(stream) => stream.poll_read_into(cx, chunk),
        }
    }
}

pub(crate) struct Conn {
    pub(crate) transport: Transport,
    pub(crate) since_ms: u64,
    pub(crate) inbox: Inbox,
    pub(crate) origin: Origin,
    pub(crate) term: Option<oneshot::Receiver<Error>>,
    pub(crate) reusable: bool,
    pub(crate) lone: Option<Lone>,
    outbox: Vec<u8>,
    _live: Arc<Live>,
}

pub(crate) struct Inbox {
    bytes: Vec<u8>,
    start: usize,
    end: usize,
    widen: bool,
}

impl Inbox {
    pub(crate) fn new() -> Inbox {
        Inbox {
            bytes: Vec::new(),
            start: 0,
            end: 0,
            widen: false,
        }
    }

    fn release(&mut self) {
        assert!(
            self.is_empty(),
            "an idle connection holds no response bytes"
        );
        assert!(self.start == 0, "a drained inbox starts over");
        self.bytes = Vec::new();
        self.widen = false;
        if sim_canary!("inbox-rest-keeps-a-byte") {
            self.bytes = vec![b'x'; INBOX_BYTES_FIRST];
            self.end = 1;
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.start == self.end
    }

    fn held(&self) -> &[u8] {
        self.bytes.get(self.start..self.end).unwrap_or_default()
    }

    fn consume(&mut self, used_bytes: usize) {
        assert!(
            used_bytes <= self.end - self.start,
            "a reader uses held bytes"
        );
        self.start += used_bytes;
        if self.start == self.end {
            self.start = 0;
            self.end = 0;
        }
    }

    fn fill(&mut self, read_bytes: usize) {
        assert!(
            read_bytes <= self.bytes.len() - self.end,
            "a read fills its room"
        );
        self.end += read_bytes;
        self.widen = self.end == self.bytes.len() && self.bytes.len() < READ_BYTES;
    }

    fn room(&mut self) -> &mut [u8] {
        if self.end == self.bytes.len() && self.start > 0 {
            self.bytes.copy_within(self.start..self.end, 0);
            self.end -= self.start;
            self.start = 0;
        }
        if self.bytes.is_empty() {
            self.bytes = vec![0; INBOX_BYTES_FIRST];
        }
        let widen = std::mem::take(&mut self.widen);
        if (widen || self.end == self.bytes.len()) && self.bytes.len() < INBOX_BYTES_MAX {
            let mut grown = vec![0; (self.bytes.len() + READ_BYTES).min(INBOX_BYTES_MAX)];
            if let (Some(to), Some(from)) = (grown.get_mut(..self.end), self.bytes.get(..self.end))
            {
                to.copy_from_slice(from);
            }
            self.bytes = grown;
        }
        self.bytes.get_mut(self.end..).unwrap_or_default()
    }
}

impl Conn {
    pub(crate) fn new(
        transport: Transport,
        since_ms: u64,
        origin: Origin,
        live: Arc<Live>,
    ) -> Box<Conn> {
        Box::new(Conn {
            transport,
            since_ms,
            inbox: Inbox::new(),
            origin,
            term: None,
            reusable: true,
            lone: None,
            outbox: Vec::new(),
            _live: live,
        })
    }

    pub(crate) fn rest(&mut self) {
        self.inbox.release();
        self.outbox = Vec::new();
        self.lone = None;
    }

    pub(crate) fn is_watched(&mut self) -> bool {
        let Some(term) = self.term.as_mut() else {
            return false;
        };
        let mut cx = Context::from_waker(Waker::noop());
        Pin::new(term).poll(&mut cx).is_pending()
    }

    pub(crate) fn shelve(&mut self) -> bool {
        self.rest();
        if sim_canary!("shelf-keeps-the-last-caller") {
            return true;
        }
        let mut cx = Context::from_waker(Waker::noop());
        if let Some(term) = self.term.as_mut()
            && Pin::new(term).poll(&mut cx).is_ready()
        {
            return false;
        }
        let mut probe = [0_u8; 1];
        matches!(self.transport.poll_read(&mut cx, &mut probe), Poll::Pending)
            && (sim_canary!("shelf-hides-idle-connections") || self.transport.rest())
    }

    pub(crate) fn is_open(&mut self) -> bool {
        if sim_canary!("shelf-skips-the-probe") {
            return true;
        }
        let mut cx = Context::from_waker(Waker::noop());
        let mut probe = [0_u8; 1];
        matches!(self.transport.poll_read(&mut cx, &mut probe), Poll::Pending)
    }
}

pub(crate) struct Head<'r> {
    pub(crate) method: &'r str,
    pub(crate) target: &'r str,
    pub(crate) authority: &'r str,
    pub(crate) headers: &'r Headers,
}

pub(crate) async fn send(conn: &mut Conn, head: &Head<'_>, body: &mut Body) -> Result<(), Error> {
    let mut out = std::mem::take(&mut conn.outbox);
    out.clear();
    let sent = match encode_head(&mut out, head, body) {
        Ok(()) => send_encoded(conn, head.method, &mut out, body).await,
        Err(error) => Err(error),
    };
    conn.outbox = out;
    sent
}

async fn send_encoded(
    conn: &mut Conn,
    method: &str,
    out: &mut Vec<u8>,
    body: &mut Body,
) -> Result<(), Error> {
    match body.full() {
        Some(bytes) if bytes.len() <= WRITE_BYTES_MAX - out.len().min(WRITE_BYTES_MAX) => {
            out.extend_from_slice(bytes);
            write_all(conn, out).await
        }
        Some(bytes) => {
            write_all(conn, out).await?;
            let mut kept = false;
            write_body(conn, method, bytes, &mut kept).await.map(drop)
        }
        None => {
            write_all(conn, out).await?;
            send_chunked(conn, method, body).await
        }
    }
}

fn encode_head(out: &mut Vec<u8>, head: &Head<'_>, body: &Body) -> Result<(), Error> {
    let invalid = || Error::new(ErrorCode::Unsupported, "invalid request head");
    let mut digits = [0_u8; LENGTH_DIGITS_MAX];
    let framing: Option<(&str, &[u8])> = match body.exact_len() {
        Some(0) if !needs_length(head.method) => None,
        Some(bytes) => Some(("content-length", decimal(bytes, &mut digits))),
        None => Some(("transfer-encoding", b"chunked")),
    };
    let mut all = std::iter::once(("host", head.authority.as_bytes()))
        .chain(
            head.headers
                .iter()
                .filter(|(name, _)| !http1::set_by_client(name)),
        )
        .chain(framing);
    let mut fields: [(&str, &[u8]); HEAD_FIELDS_MAX] = [("", &[]); HEAD_FIELDS_MAX];
    let mut count = 0;
    for (slot, field) in fields.iter_mut().zip(all.by_ref()) {
        *slot = field;
        count += 1;
    }
    if all.next().is_some() {
        return Err(invalid());
    }
    let fields = fields.get(..count).unwrap_or_default();
    http1::write_request_head(out, head.method, head.target, fields).map_err(|_| invalid())
}

fn decimal(mut value: u64, digits: &mut [u8; LENGTH_DIGITS_MAX]) -> &[u8] {
    let mut start = LENGTH_DIGITS_MAX;
    // Bound: each turn removes one decimal digit, and a u64 has at most LENGTH_DIGITS_MAX.
    loop {
        start -= 1;
        if let Some(digit) = digits.get_mut(start) {
            *digit = b'0' + u8::try_from(value % 10).unwrap_or(0);
        }
        value /= 10;
        if value == 0 || start == 0 {
            break;
        }
    }
    digits.get(start..).unwrap_or_default()
}

fn needs_length(method: &str) -> bool {
    matches!(method, "POST" | "PUT" | "PATCH")
}

async fn send_chunked(conn: &mut Conn, method: &str, body: &mut Body) -> Result<(), Error> {
    let mut out = Vec::new();
    let mut kept = false;
    // Bound: each turn writes one chunk of a stream that its source ends.
    loop {
        let chunk = match next_piece(conn, method, body).await? {
            Piece::Chunk(chunk) => chunk,
            Piece::End => break,
            Piece::Answered => {
                conn.reusable = false;
                return Ok(());
            }
        };
        out.clear();
        http1::write_chunk(&mut out, &chunk);
        if write_body(conn, method, &out, &mut kept).await? == Wrote::Answered {
            return Ok(());
        }
    }
    out.clear();
    http1::write_last_chunk(&mut out);
    write_body(conn, method, &out, &mut kept).await.map(drop)
}

enum Piece {
    Chunk(Vec<u8>),
    End,
    Answered,
}

async fn next_piece(conn: &mut Conn, method: &str, body: &mut Body) -> Result<Piece, Error> {
    let mut chunk = pin!(body.next_chunk());
    poll_fn(|cx| {
        if let Poll::Ready(next) = chunk.as_mut().poll(cx) {
            return Poll::Ready(match next {
                None => Ok(Piece::End),
                Some(Ok(bytes)) => Ok(Piece::Chunk(bytes)),
                Some(Err(_)) => Err(Error::new(
                    ErrorCode::NetworkError,
                    "request body stream failed",
                )),
            });
        }
        early_answer(conn, method, cx).map(|answered| answered.map(|_| Piece::Answered))
    })
    .await
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Wrote {
    All,
    Answered,
}

async fn write_body(
    conn: &mut Conn,
    method: &str,
    mut bytes: &[u8],
    kept: &mut bool,
) -> Result<Wrote, Error> {
    // Bound: each turn writes at least one byte of `bytes`, or ends the send.
    while !bytes.is_empty() {
        let step = poll_fn(|cx| match conn.transport.poll_write(cx, bytes) {
            Poll::Ready(written) => Poll::Ready(Step::Wrote(written)),
            Poll::Pending if *kept || sim_canary!("client-write-ignores-early-answer") => {
                Poll::Pending
            }
            Poll::Pending => match early_answer(conn, method, cx) {
                Poll::Ready(Ok(EarlyHead::KeepsSend))
                    if !sim_canary!("client-write-stops-on-any-early-answer") =>
                {
                    *kept = true;
                    Poll::Pending
                }
                Poll::Ready(Ok(_)) => Poll::Ready(Step::Answered),
                Poll::Ready(Err(error)) => Poll::Ready(Step::Failed(error)),
                Poll::Pending => Poll::Pending,
            },
        })
        .await;
        let failed = match step {
            Step::Wrote(Ok(written)) if written > 0 => {
                bytes = bytes.get(written..).unwrap_or_default();
                continue;
            }
            Step::Wrote(Ok(_)) => Error::new(ErrorCode::NetworkError, "HTTP: connection closed"),
            Step::Wrote(Err(error)) => net_error(error),
            Step::Answered => {
                conn.reusable = false;
                return Ok(Wrote::Answered);
            }
            Step::Failed(error) => return Err(error),
        };
        let mut cx = Context::from_waker(Waker::noop());
        if !sim_canary!("client-write-error-drops-answer")
            && (*kept || matches!(early_answer(conn, method, &mut cx), Poll::Ready(Ok(_))))
        {
            conn.reusable = false;
            return Ok(Wrote::Answered);
        }
        return Err(failed);
    }
    Ok(Wrote::All)
}

enum Step {
    Wrote(Result<usize, NetError>),
    Answered,
    Failed(Error),
}

fn early_answer(
    conn: &mut Conn,
    method: &str,
    cx: &mut Context<'_>,
) -> Poll<Result<EarlyHead, Error>> {
    // Bound: each turn adds one read to the inbox, which holds at most INBOX_BYTES_MAX.
    loop {
        let room = conn.inbox.room();
        if room.is_empty() {
            return Poll::Pending;
        }
        match conn.transport.poll_read(cx, room) {
            Poll::Pending => return Poll::Pending,
            Poll::Ready(Err(error)) => return Poll::Ready(Err(net_error(error))),
            Poll::Ready(Ok(0)) => {
                return Poll::Ready(Err(Error::new(
                    ErrorCode::NetworkError,
                    "HTTP: connection closed before the response head",
                )));
            }
            Poll::Ready(Ok(read)) => {
                conn.inbox.fill(read);
                if let Some(head) = final_head(conn.inbox.held(), method) {
                    return Poll::Ready(Ok(head));
                }
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum EarlyHead {
    EndsSend,
    KeepsSend,
}

fn final_head(mut held: &[u8], method: &str) -> Option<EarlyHead> {
    let mut reader = http1::AwaitingHead::for_method(method);
    // Bound: each turn passes one interim head, and at most INTERIM_MAX may come first.
    for _ in 0..=INTERIM_MAX {
        match reader.read(held) {
            Ok(http1::HeadRead::More(_)) => return None,
            Ok(http1::HeadRead::Interim { next, used_bytes }) => {
                reader = next;
                held = held.get(used_bytes..).unwrap_or_default();
            }
            Ok(http1::HeadRead::Final { head, .. }) if head.status < ERROR_STATUS_MIN => {
                return Some(EarlyHead::KeepsSend);
            }
            Ok(http1::HeadRead::Final { .. }) | Err(_) => return Some(EarlyHead::EndsSend),
        }
    }
    Some(EarlyHead::EndsSend)
}

async fn write_all(conn: &mut Conn, mut bytes: &[u8]) -> Result<(), Error> {
    // Bound: each turn writes at least one byte of `bytes`.
    while !bytes.is_empty() {
        let written = poll_fn(|cx| conn.transport.poll_write(cx, bytes))
            .await
            .map_err(net_error)?;
        if written == 0 {
            return Err(Error::new(
                ErrorCode::NetworkError,
                "HTTP: connection closed",
            ));
        }
        bytes = bytes.get(written..).unwrap_or_default();
    }
    Ok(())
}

pub(crate) struct Answer {
    pub(crate) status: u16,
    pub(crate) headers: Headers,
    pub(crate) body: http1::Body,
}

pub(crate) async fn receive(conn: &mut Conn, method: &str) -> Result<Answer, Error> {
    let mut reader = http1::AwaitingHead::for_method(method);
    let mut interim: u32 = 0;
    // Bound: the head is at most HEAD_BYTES_MAX, and at most INTERIM_MAX interim heads come first.
    loop {
        match reader.read(conn.inbox.held()).map_err(head_error)? {
            http1::HeadRead::More(same) => {
                reader = same;
                if read_more(conn).await? == 0 {
                    return Err(Error::new(
                        ErrorCode::NetworkError,
                        "HTTP: connection closed before the response head",
                    ));
                }
            }
            http1::HeadRead::Interim { next, used_bytes } => {
                interim += 1;
                if interim > INTERIM_MAX {
                    return Err(Error::new(
                        ErrorCode::ProtocolError,
                        "HTTP: too many interim responses",
                    ));
                }
                conn.inbox.consume(used_bytes);
                reader = next;
            }
            http1::HeadRead::Final {
                head,
                body,
                used_bytes,
            } => {
                conn.inbox.consume(used_bytes);
                return Ok(Answer {
                    status: head.status,
                    headers: Headers::from_head(head)?,
                    body,
                });
            }
        }
    }
}

async fn read_more(conn: &mut Conn) -> Result<usize, Error> {
    let read = poll_fn(|cx| conn.transport.poll_read(cx, conn.inbox.room()))
        .await
        .map_err(net_error)?;
    conn.inbox.fill(read);
    Ok(read)
}

pub(crate) struct Settled {
    pub(crate) data: Option<Vec<u8>>,
    pub(crate) keep_alive: bool,
}

pub(crate) fn settled(conn: &mut Conn, body: &http1::Body) -> Option<Settled> {
    let reader = match body {
        http1::Body::Done(end) => {
            return Some(Settled {
                data: None,
                keep_alive: end.keep_alive,
            });
        }
        http1::Body::More(reader) => reader.clone(),
    };
    let mut data = Vec::new();
    let Ok((http1::Body::Done(end), used)) = reader.read(conn.inbox.held(), &mut data) else {
        return None;
    };
    conn.inbox.consume(used);
    Some(Settled {
        data: Some(data),
        keep_alive: end.keep_alive,
    })
}

pub(crate) struct Pump {
    pub(crate) chunks: mpsc::Sender<Result<Vec<u8>, Error>>,
    pub(crate) ended: oneshot::Sender<Error>,
    pub(crate) back: Option<oneshot::Sender<Box<Conn>>>,
}

pub(crate) fn incoming(shelf: Arc<Shelf>) -> (Pump, Incoming) {
    let (chunks, receiver) = mpsc::channel(CHUNKS_MAX);
    let (ended, ending) = oneshot::channel();
    let (back, home) = oneshot::channel();
    let incoming = Incoming {
        chunks: receiver,
        ending: Some(ending),
        home: Some((home, shelf)),
        pumping: None,
    };
    let pump = Pump {
        chunks,
        ended,
        back: Some(back),
    };
    (pump, incoming)
}

pub(crate) struct Incoming {
    chunks: mpsc::Receiver<Result<Vec<u8>, Error>>,
    ending: Option<oneshot::Receiver<Error>>,
    home: Option<(oneshot::Receiver<Box<Conn>>, Arc<Shelf>)>,
    pumping: Option<BoxFuture<()>>,
}

impl Incoming {
    pub(crate) fn pumped_by(mut self, pumping: BoxFuture<()>) -> Body {
        self.pumping = Some(pumping);
        Body::chunks(Box::pin(self))
    }

    fn pump(&mut self, cx: &mut Context<'_>) {
        let Some(pumping) = self.pumping.as_mut() else {
            return;
        };
        if pumping.as_mut().poll(cx).is_ready() {
            self.pumping = None;
        }
    }

    fn shelve(&mut self) {
        let Some((mut back, idle)) = self.home.take() else {
            return;
        };
        let mut quiet = Context::from_waker(Waker::noop());
        if let Poll::Ready(Ok(conn)) = Pin::new(&mut back).poll(&mut quiet) {
            idle.put(conn);
        }
    }
}

impl Stream for Incoming {
    type Item = Result<Vec<u8>, Error>;

    fn poll_next(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Option<Self::Item>> {
        let this = self.get_mut();
        this.pump(cx);
        if let Some(ending) = this.ending.as_mut()
            && let Poll::Ready(ended) = Pin::new(ending).poll(cx)
        {
            this.ending = None;
            if let Ok(error) = ended {
                return Poll::Ready(Some(Err(error)));
            }
        }
        let polled = this.chunks.poll_recv(cx);
        if let Poll::Ready(None) = polled {
            this.shelve();
        }
        polled
    }
}

pub(crate) enum Halt {
    Terminated(Error),
    Dropped,
}

pub(crate) async fn guarded<F: Future>(
    work: F,
    term: &mut oneshot::Receiver<Error>,
    mut dropped: impl FnMut(&mut Context<'_>) -> bool,
) -> Result<F::Output, Halt> {
    let mut work = pin!(work);
    poll_fn(|cx| {
        if let Poll::Ready(ended) = Pin::new(&mut *term).poll(cx) {
            return Poll::Ready(Err(Halt::Terminated(
                ended.unwrap_or_else(|_| Error::closed()),
            )));
        }
        if dropped(cx) {
            return Poll::Ready(Err(Halt::Dropped));
        }
        work.as_mut().poll(cx).map(Ok)
    })
    .await
}

pub(crate) enum Pumped {
    Reusable(Box<Conn>),
    Spent,
}

pub(crate) async fn pump(
    mut conn: Box<Conn>,
    mut body: http1::Body,
    pump: &mut Pump,
    term: &mut oneshot::Receiver<Error>,
) -> Pumped {
    // Bound: each turn takes the bytes of one read, and the body or the peer ends the stream.
    loop {
        let reader = match body {
            http1::Body::Done(end) if end.keep_alive && conn.reusable && conn.inbox.is_empty() => {
                return Pumped::Reusable(conn);
            }
            http1::Body::Done(_) => return Pumped::Spent,
            http1::Body::More(reader) => reader,
        };
        let next = if !conn.inbox.is_empty() {
            decode(&mut conn, reader, pump, term).await
        } else if let Some(left_bytes) = reader.unframed_bytes() {
            direct(&mut conn, reader, left_bytes, pump, term).await
        } else {
            framed(&mut conn, reader, pump, term).await
        };
        let Some(next) = next else {
            return Pumped::Spent;
        };
        body = next;
    }
}

async fn decode(
    conn: &mut Conn,
    reader: http1::BodyReader,
    pump: &mut Pump,
    term: &mut oneshot::Receiver<Error>,
) -> Option<http1::Body> {
    let mut data = Vec::new();
    let (next, used) = match reader.read(conn.inbox.held(), &mut data) {
        Ok(read) => read,
        Err(error) => {
            deliver(pump, Err(body_error(error)), term).await;
            return None;
        }
    };
    conn.inbox.consume(used);
    if !data.is_empty() && !deliver(pump, Ok(data), term).await {
        return None;
    }
    Some(next)
}

async fn direct(
    conn: &mut Conn,
    reader: http1::BodyReader,
    left_bytes: u64,
    pump: &mut Pump,
    term: &mut oneshot::Receiver<Error>,
) -> Option<http1::Body> {
    let limit = usize::try_from(left_bytes)
        .unwrap_or(usize::MAX)
        .min(CHUNK_BYTES);
    assert!(limit > 0, "a body that goes on has bytes left");
    let mut chunk = vec![0; limit];
    let transport = &mut conn.transport;
    let ended = &mut pump.ended;
    let read = guarded(
        poll_fn(|cx| transport.poll_read_into(cx, &mut chunk)),
        term,
        |cx| ended.poll_canceled(cx).is_ready(),
    )
    .await;
    match read {
        Ok(Ok(0)) => Some(close(http1::Body::More(reader), pump, term).await),
        Ok(Ok(count)) => {
            assert!(count <= chunk.len(), "a read fills at most its chunk");
            chunk.truncate(count);
            if count < limit / 4 {
                chunk.shrink_to_fit();
            }
            let next = reader.took(count);
            deliver(pump, Ok(chunk), term).await.then_some(next)
        }
        Ok(Err(error)) => {
            deliver(pump, Err(net_error(error)), term).await;
            None
        }
        Err(halt) => {
            halted(pump, halt);
            None
        }
    }
}

async fn framed(
    conn: &mut Conn,
    reader: http1::BodyReader,
    pump: &mut Pump,
    term: &mut oneshot::Receiver<Error>,
) -> Option<http1::Body> {
    let ended = &mut pump.ended;
    let read = guarded(read_more(conn), term, |cx| {
        ended.poll_canceled(cx).is_ready()
    })
    .await;
    match read {
        Ok(Ok(0)) => Some(close(http1::Body::More(reader), pump, term).await),
        Ok(Ok(_)) => Some(http1::Body::More(reader)),
        Ok(Err(error)) => {
            deliver(pump, Err(error), term).await;
            None
        }
        Err(halt) => {
            halted(pump, halt);
            None
        }
    }
}

fn halted(pump: &mut Pump, halt: Halt) {
    if let Halt::Terminated(error) = halt {
        end_with(pump, error);
    }
}

fn end_with(pump: &mut Pump, error: Error) {
    let (ended, _) = oneshot::channel();
    let ended = std::mem::replace(&mut pump.ended, ended);
    let _ = ended.send(error);
}

async fn close(
    body: http1::Body,
    pump: &mut Pump,
    term: &mut oneshot::Receiver<Error>,
) -> http1::Body {
    let http1::Body::More(reader) = body else {
        return body;
    };
    match reader.close() {
        Ok(end) => http1::Body::Done(end),
        Err(error) => {
            deliver(pump, Err(body_error(error)), term).await;
            http1::Body::Done(http1::BodyEnd { keep_alive: false })
        }
    }
}

async fn deliver(
    pump: &mut Pump,
    item: Result<Vec<u8>, Error>,
    term: &mut oneshot::Receiver<Error>,
) -> bool {
    let mut item = Some(item);
    let chunks = &mut pump.chunks;
    let ended = &mut pump.ended;
    let sent = poll_fn(|cx| {
        if let Poll::Ready(stop) = Pin::new(&mut *term).poll(cx) {
            return Poll::Ready(Err(stop.unwrap_or_else(|_| Error::closed())));
        }
        if ended.poll_canceled(cx).is_ready() {
            return Poll::Ready(Ok(false));
        }
        chunks.poll_send(&mut item, cx).map(|sent| Ok(sent.is_ok()))
    })
    .await;
    match sent {
        Ok(sent) => sent,
        Err(error) => {
            end_with(pump, error);
            false
        }
    }
}

pub(crate) fn net_error(error: NetError) -> Error {
    match error {
        NetError::Io(io::ErrorKind::InvalidData) => {
            Error::new(ErrorCode::ProtocolError, "TLS: the peer broke the protocol")
        }
        NetError::Timeout => Error::new(ErrorCode::NetworkError, "HTTP: the connection timed out"),
        NetError::Reset | NetError::Failed(_) => {
            Error::new(ErrorCode::NetworkError, "HTTP: connection reset")
        }
        NetError::Unsent => Error::unsent(),
        NetError::Shutdown => Error::closed(),
        other => Error::new(ErrorCode::NetworkError, format!("HTTP: {other:?}")),
    }
}

fn head_error(error: http1::HeadError) -> Error {
    let message = match error {
        http1::HeadError::TooLarge => "HTTP: the response head is too large",
        _ => "HTTP: invalid response head",
    };
    Error::new(ErrorCode::ProtocolError, message)
}

fn body_error(error: http1::BodyError) -> Error {
    match error {
        http1::BodyError::Truncated => Error::new(
            ErrorCode::NetworkError,
            "HTTP: connection closed before the body ended",
        ),
        http1::BodyError::Chunked(_) => {
            Error::new(ErrorCode::ProtocolError, "HTTP: invalid chunked body")
        }
    }
}
