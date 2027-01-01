use std::{
    future::{Future, poll_fn},
    pin::Pin,
    sync::Arc,
    task::{Context, Poll, ready},
};

use channel::{mpsc, oneshot};
use http2::{
    BodySent, Connection, ErrorCode as H2Code, Event, Loss, Opened, RequestBody, Sent, StreamId,
};
use poll_loop::{BoxFuture, ByteStream, Net, NetError};
use tls_stream::TlsStream;

use crate::{
    Body, Error, ErrorCode, Headers,
    body::Stream,
    client,
    fetch::{Origin, Trip},
    network::Name,
    shelf::Shelf,
    stall::HANDSHAKE_STALL_MS,
    worker::IDLE_AGE_MS,
};

pub(crate) const OPENS_QUEUED_MAX: u32 = 16;
pub(crate) const MUX_INBOX_BYTES: usize = 32 * 1024;
pub(crate) const MUX_INBOX_FIRST: usize = 4 * 1024;
pub(crate) const MUX_INBOX_IDLE: usize = 512;
pub(crate) const MUX_TURNS_MAX: u32 = 64;
const BODY_CHUNKS_QUEUED: u32 = 1;
const UPLOAD_BYTES_PER_FLUSH: usize = 16 * 1024;
const PIECE_BYTES_FIRST: usize = 64 * 1024;
pub(crate) const PING_QUIET_MS: u64 = HANDSHAKE_STALL_MS / 2;
pub(crate) const INLINE_BODY_BYTES_MAX: usize = 64 * 1024;
pub(crate) const OUT_FIRST_BYTES: usize = 512;
const REQUEST_FIELDS_MAX: usize = http2::REQUEST_FIELDS_MAX;
const LENGTH_DIGITS_MAX: usize = 20;
const PING_PAYLOAD: [u8; 8] = [0; 8];

const _: () = assert!(MUX_INBOX_BYTES >= 2 * http2::FRAME_BYTES_DEFAULT as usize);
const _: () = assert!(MUX_INBOX_IDLE < MUX_INBOX_FIRST && MUX_INBOX_FIRST < MUX_INBOX_BYTES);
const _: () = assert!(PING_QUIET_MS < HANDSHAKE_STALL_MS);
const _: () = assert!((crate::message::HEADERS_MAX as usize) < REQUEST_FIELDS_MAX);

type Tls = TlsStream<Box<dyn ByteStream>>;
type Chunk = Result<Vec<u8>, Error>;

#[derive(Clone)]
pub(crate) struct Mux {
    opens: mpsc::Sender<Open>,
    id: usize,
}

pub(crate) enum Drive {
    Own(Box<Task>),
    Shared(Mux),
}

impl Drive {
    pub(crate) async fn send(self, trip: Trip) -> Reply {
        match self {
            Drive::Own(task) => drive(task, trip).await,
            Drive::Shared(mut mux) => mux.send(trip).await,
        }
    }
}

pub(crate) struct Open {
    held: Option<(Trip, oneshot::Sender<Reply>)>,
}

impl Open {
    fn new(trip: Trip, reply: oneshot::Sender<Reply>) -> Self {
        Self {
            held: Some((trip, reply)),
        }
    }

    fn take(mut self) -> Option<(Trip, oneshot::Sender<Reply>)> {
        self.held.take()
    }

    fn is_dropped(&mut self, cx: &mut Context<'_>) -> bool {
        self.held
            .as_mut()
            .is_some_and(|(_, reply)| reply.poll_canceled(cx).is_ready())
    }

    fn refuse(mut self, error: &Error) {
        if let Some((trip, reply)) = self.held.take() {
            drop(reply.send(Reply::Unsent(trip, error.clone())));
        }
    }
}

impl Drop for Open {
    fn drop(&mut self) {
        if let Some((trip, reply)) = self.held.take() {
            drop(reply.send(Reply::Unsent(trip, gone())));
        }
    }
}

pub(crate) enum Reply {
    Answer {
        trip: Trip,
        status: u16,
        headers: Headers,
        body: Body,
    },
    Unsent(Trip, Error),
    Failed(Error),
}

impl Mux {
    pub(crate) fn drives(&self, task: &Task) -> bool {
        self.id == task.id()
    }

    pub(crate) fn is_open(&self) -> bool {
        !matches!(self.opens.try_send(&mut None), Poll::Ready(Err(_)))
    }

    pub(crate) async fn send(&mut self, trip: Trip) -> Reply {
        let (reply, answer) = oneshot::channel();
        let mut open = Some(Open::new(trip, reply));
        if poll_fn(|cx| self.opens.poll_send(&mut open, cx))
            .await
            .is_err()
        {
            return match open.and_then(Open::take) {
                Some((trip, _)) => Reply::Unsent(trip, gone()),
                None => Reply::Failed(gone()),
            };
        }
        answer.await.unwrap_or_else(|_| Reply::Failed(gone()))
    }
}

pub(crate) struct Started {
    pub(crate) network: Name,
    pub(crate) origin: Origin,
    pub(crate) tls: Box<Tls>,
    pub(crate) terms: mpsc::Sender<oneshot::Sender<Error>>,
    pub(crate) shelf: Arc<Shelf>,
    pub(crate) keyed_epoch: Option<u64>,
}

pub(crate) fn start(net: &Arc<dyn Net>, started: Started) -> (Mux, Box<Task>) {
    let (opens, inbox) = mpsc::channel(OPENS_QUEUED_MAX);
    let mut out = Vec::new();
    ready_out(&mut out);
    let connection = Connection::start(&mut out);
    let now_ms = net.now_ms();
    let (handing, term) = oneshot::channel();
    let task = Box::new(Task {
        net: Arc::clone(net),
        network: started.network,
        origin: started.origin,
        tls: started.tls,
        owner: Owner::Call,
        term,
        handing: Some(handing),
        terms: started.terms,
        shelf: started.shelf,
        keyed_epoch: started.keyed_epoch,
        opens: Some(inbox),
        connection: Some(connection),
        slots: Vec::new(),
        out,
        written: 0,
        calls_end: 0,
        inbox: Vec::new(),
        held: 0,
        landing: Landing::Inbox,
        heard_ms: now_ms,
        busy_ms: now_ms,
        timer: None,
        timer_ms: 0,
        unwritable: None,
        pinged: false,
        writable: false,
        away: false,
    });
    let id = task.id();
    (Mux { opens, id }, task)
}

struct Driving {
    task: Option<Box<Task>>,
    ended: bool,
    answered: bool,
}

impl Drop for Driving {
    fn drop(&mut self) {
        if let Some(task) = self.task.take()
            && (self.answered || !sim_canary!("mux-dies-with-its-leader"))
        {
            home(task, self.ended);
        }
    }
}

async fn drive(mut task: Box<Task>, trip: Trip) -> Reply {
    task.owner = Owner::Call;
    let now_ms = task.net.now_ms();
    let idle_ms = now_ms.saturating_sub(task.busy_ms);
    if (task.slots.is_empty() && idle_ms >= IDLE_AGE_MS)
        || task.is_quiet_at(now_ms)
        || !task.shelf.is_current(task.keyed_epoch)
        || !task.encodable()
    {
        return Reply::Unsent(trip, gone());
    }
    ready_out(&mut task.out);
    let (reply, mut answer) = oneshot::channel();
    if task.open(Open::new(trip, reply), Answers::AtEnd).is_err() {
        return Reply::Failed(gone());
    }
    let mut driving = Driving {
        task: Some(task),
        ended: false,
        answered: false,
    };
    let reply = poll_fn(|cx| {
        if let Poll::Ready(reply) = Pin::new(&mut answer).poll(cx) {
            return Poll::Ready(reply.unwrap_or_else(|_| Reply::Failed(gone())));
        }
        if !driving.ended
            && let Some(task) = driving.task.as_mut()
            && let Poll::Ready(error) = task.poll(cx)
        {
            task.fail_all(&error);
            driving.ended = true;
        }
        match Pin::new(&mut answer).poll(cx) {
            Poll::Ready(reply) => Poll::Ready(reply.unwrap_or_else(|_| Reply::Failed(gone()))),
            Poll::Pending if driving.ended => Poll::Ready(Reply::Failed(gone())),
            Poll::Pending => Poll::Pending,
        }
    })
    .await;
    driving.answered = true;
    reply
}

fn home(mut task: Box<Task>, ended: bool) {
    let net = Arc::clone(&task.net);
    if ended {
        drop(net.spawn(Box::pin(task.close())));
        return;
    }
    if task.take_queued() && task.can_park() && task.rest_stream() {
        task.rest();
        let shelf = Arc::clone(&task.shelf);
        match shelf.park(task) {
            Ok(()) => return,
            Err(back) => task = back,
        }
    }
    task.owner = Owner::Loop;
    drop(net.spawn(Box::pin(task.run())));
}

fn ready_out(out: &mut Vec<u8>) {
    if out.capacity() < OUT_FIRST_BYTES {
        out.reserve(OUT_FIRST_BYTES - out.len());
    }
}

fn gone() -> Error {
    Error::new(ErrorCode::NetworkError, "HTTP/2: the connection closed")
}

fn lost(network: Name, error: NetError) -> Error {
    let kind = match error {
        NetError::Failed(kind) if !sim_canary!("mux-unsent-loss-unnamed") => Some(kind),
        _ => None,
    };
    let error = client::net_error(error);
    match kind {
        Some(kind) => network.with_kind(error, kind),
        None => error,
    }
}

enum Send {
    Full(usize),
    Streamed(Option<(Vec<u8>, usize)>),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Answers {
    AtHead,
    AtEnd,
}

struct Slot {
    id: StreamId,
    answers: Answers,
    trip: Option<Trip>,
    reply: Option<oneshot::Sender<Reply>>,
    sending: Option<(RequestBody, Send)>,
    sent: Sent,
    head: Option<(u16, http2::Fields)>,
    data: Vec<u8>,
    ended: bool,
    outcome: Option<Outcome>,
    chunks: Option<mpsc::Sender<Chunk>>,
    ending: Option<oneshot::Sender<Result<Vec<u8>, Error>>>,
    pending: Option<Chunk>,
    unread: usize,
    #[cfg(feature = "sim")]
    late: Option<Arc<dyn Net>>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Landing {
    Inbox,
    Lent,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Owner {
    Call,
    Loop,
    RestingLoop,
}

impl Owner {
    fn woken(self) -> Owner {
        match self {
            Owner::RestingLoop => Owner::Loop,
            Owner::Call | Owner::Loop => self,
        }
    }
}

#[derive(Clone)]
enum Outcome {
    Reset(H2Code, bool),
    Failed(Error),
}

pub(crate) struct Task {
    network: Name,
    net: Arc<dyn Net>,
    origin: Origin,
    tls: Box<Tls>,
    owner: Owner,
    term: oneshot::Receiver<Error>,
    handing: Option<oneshot::Sender<Error>>,
    terms: mpsc::Sender<oneshot::Sender<Error>>,
    shelf: Arc<Shelf>,
    keyed_epoch: Option<u64>,
    opens: Option<mpsc::Receiver<Open>>,
    connection: Option<Connection>,
    slots: Vec<Slot>,
    out: Vec<u8>,
    written: usize,
    calls_end: usize,
    inbox: Vec<u8>,
    held: usize,
    landing: Landing,
    heard_ms: u64,
    busy_ms: u64,
    timer: Option<BoxFuture<Result<(), NetError>>>,
    timer_ms: u64,
    unwritable: Option<Error>,
    pinged: bool,
    writable: bool,
    away: bool,
}

enum Turn {
    Progress,
    Wait,
    Done,
}

impl Task {
    pub(crate) fn origin(&self) -> &Origin {
        &self.origin
    }

    fn id(&self) -> usize {
        std::ptr::from_ref(self).addr()
    }

    fn is_shared(&self) -> bool {
        self.owner != Owner::Call || self.slots.len() > 1 || self.unwritable.is_some()
    }

    fn can_park(&self) -> bool {
        self.slots.is_empty()
            && self.written == self.out.len()
            && self.held == 0
            && self.opens.is_some()
            && self.accepting()
            && !self.is_quiet()
    }

    pub(crate) fn reopen(&mut self) -> Mux {
        let (opens, inbox) = mpsc::channel(OPENS_QUEUED_MAX);
        drop(self.opens.replace(inbox));
        Mux {
            opens,
            id: self.id(),
        }
    }

    fn rest_if_idle(&mut self) {
        let idle = self.owner == Owner::Loop && self.slots.is_empty();
        let sent = self.written == self.out.len() && self.held == 0;
        if idle && sent && !sim_canary!("shared-connection-never-rests") && self.rest_stream() {
            self.owner = Owner::RestingLoop;
        }
    }

    fn rest_stream(&mut self) -> bool {
        sim_canary!("shelf-hides-idle-connections") || self.tls.rest()
    }

    fn rest(&mut self) {
        self.timer = None;
        self.inbox = Vec::new();
        self.out = Vec::new();
        self.slots = Vec::new();
        self.written = 0;
        self.calls_end = 0;
    }

    async fn run(mut self: Box<Self>) {
        let ended = poll_fn(|cx| self.poll(cx)).await;
        self.fail_all(&ended);
        self.close().await;
    }

    async fn close(mut self: Box<Self>) {
        if let Some(connection) = self.connection.take() {
            connection.go_away(&mut self.out);
        }
        let closing = self.out.get(self.written..).unwrap_or_default();
        let _ = poll_fn(|cx| self.tls.poll_write(cx, closing)).await;
        let _ = poll_fn(|cx| self.tls.poll_close(cx)).await;
    }

    fn poll(&mut self, cx: &mut Context<'_>) -> Poll<Error> {
        // Bound: MUX_TURNS_MAX turns of work per poll, then the task yields.
        for _ in 0..MUX_TURNS_MAX {
            match self.turn(cx) {
                Ok(Turn::Progress) => {}
                Ok(Turn::Wait) => {
                    self.rest_if_idle();
                    if !self.is_shared() || self.poll_timer(cx).is_pending() {
                        return Poll::Pending;
                    }
                    if let Some(error) = self.on_timer() {
                        return Poll::Ready(error);
                    }
                }
                Ok(Turn::Done) => return Poll::Ready(gone()),
                Err(error) => return Poll::Ready(error),
            }
        }
        cx.waker().wake_by_ref();
        Poll::Pending
    }

    fn turn(&mut self, cx: &mut Context<'_>) -> Result<Turn, Error> {
        self.hand_term();
        if self.shelf.is_closed() {
            return Err(Error::closed());
        }
        if let Poll::Ready(ended) = Pin::new(&mut self.term).poll(cx) {
            return Err(ended.unwrap_or_else(|_| Error::closed()));
        }
        let fresh = self.encodable();
        let mut progress = self.take_opens(cx, fresh)?;
        if fresh {
            progress |= self.send_bodies(cx)?;
        }
        progress |= self.deliver(cx);
        progress |= self.flush(cx);
        progress |= self.receive(cx)?;
        progress |= self.flush(cx);
        if self.is_done() {
            return Ok(Turn::Done);
        }
        Ok(if progress { Turn::Progress } else { Turn::Wait })
    }

    fn hand_term(&mut self) {
        let Some(term) = self.handing.take() else {
            return;
        };
        let mut offered = Some(term);
        match self.terms.try_send(&mut offered) {
            Poll::Ready(Ok(())) if offered.is_none() => {}
            Poll::Ready(Err(_)) => {}
            Poll::Ready(Ok(())) | Poll::Pending => self.handing = offered,
        }
    }

    fn is_done(&self) -> bool {
        if self.slots.is_empty() && self.is_unanswered() {
            return true;
        }
        let idle = self.slots.is_empty() && self.out.len() == self.written;
        idle && (self.opens.is_none() || self.away)
    }

    fn is_unanswered(&self) -> bool {
        self.pinged && !sim_canary!("mux-joins-a-quiet-connection")
    }

    fn is_quiet(&self) -> bool {
        self.is_quiet_at(self.net.now_ms())
    }

    fn is_quiet_at(&self, now_ms: u64) -> bool {
        if sim_canary!("mux-joins-a-quiet-connection") {
            return false;
        }
        self.pinged || now_ms.saturating_sub(self.heard_ms) >= PING_QUIET_MS
    }

    fn accepting(&self) -> bool {
        !self.away
            && self.shelf.is_current(self.keyed_epoch)
            && self.connection.as_ref().is_some_and(Connection::can_open)
    }

    fn encodable(&self) -> bool {
        self.written >= self.calls_end || sim_canary!("mux-encodes-behind-a-call")
    }

    fn take_opens(&mut self, cx: &mut Context<'_>, fresh: bool) -> Result<bool, Error> {
        if self.opens.is_none() {
            return Ok(false);
        }
        if !self.accepting() {
            let quiet = self.is_quiet() && !sim_canary!("mux-holds-calls-on-a-full-connection");
            let going = quiet || !self.shelf.is_current(self.keyed_epoch) || self.away;
            if going {
                self.refuse_queued(&gone());
            }
            return Ok(going);
        }
        if sim_canary!("mux-holds-calls-behind-a-ping") && self.is_quiet() {
            return Ok(false);
        }
        if !fresh {
            if !self.is_quiet() {
                return Ok(false);
            }
            self.refuse_queued(&gone());
            return Ok(true);
        }
        let mut progress = false;
        let mut checked = false;
        // Bound: the queue holds at most OPENS_QUEUED_MAX opens.
        for _ in 0..OPENS_QUEUED_MAX {
            if !self.accepting() {
                break;
            }
            let Some(opens) = self.opens.as_mut() else {
                break;
            };
            match opens.poll_recv(cx) {
                Poll::Pending => break,
                Poll::Ready(None) => {
                    self.opens = None;
                    return Ok(true);
                }
                Poll::Ready(Some(mut open)) => {
                    if !std::mem::replace(&mut checked, true) && self.is_quiet() {
                        open.refuse(&gone());
                        self.refuse_queued(&gone());
                        return Ok(true);
                    }
                    let dropped = open.is_dropped(cx);
                    if dropped && !sim_canary!("mux-sends-a-dropped-call") {
                        drop(open.take());
                    } else {
                        self.open(open, Answers::AtHead)?;
                    }
                    progress = true;
                }
            }
        }
        Ok(progress)
    }

    fn take_queued(&mut self) -> bool {
        let mut quiet = Context::from_waker(std::task::Waker::noop());
        let fresh = self.encodable();
        self.take_opens(&mut quiet, fresh).is_ok()
    }

    fn open(&mut self, open: Open, answers: Answers) -> Result<(), Error> {
        let connection = self.connection.as_mut().ok_or_else(gone)?;
        let Some((trip, reply)) = open.take() else {
            return Ok(());
        };
        let mut digits = [0_u8; LENGTH_DIGITS_MAX];
        let mut slots: [(&str, &[u8]); REQUEST_FIELDS_MAX] = [("", &[]); REQUEST_FIELDS_MAX];
        let Some(fields) = request_fields(&trip, &mut digits, &mut slots) else {
            drop(reply.send(Reply::Failed(invalid_head())));
            return Ok(());
        };
        let request = http2::Request {
            method: trip.method.as_str(),
            scheme: "https",
            authority: trip.url.authority(),
            path: trip.url.path_and_query(),
            fields,
        };
        let has_body = !trip.body.is_end();
        let start = self.out.len();
        let opened = connection.open(&request, has_body, &mut self.out);
        self.calls_end = self.out.len();
        let (id, sending) = match opened {
            Ok(Opened::Sent(id)) => (id, None),
            Ok(Opened::Sending(body)) => {
                let id = body.stream();
                let sending = match trip.body.full() {
                    Some(data) if data.len() <= UPLOAD_BYTES_PER_FLUSH => sent(
                        connection.send_body(body, data, true, &mut self.out),
                        Send::Full,
                    ),
                    Some(_) => Some((body, Send::Full(0))),
                    None => Some((body, Send::Streamed(None))),
                };
                (id, sending)
            }
            Err(http2::OpenError::Request(_)) => {
                drop(reply.send(Reply::Failed(invalid_head())));
                return Ok(());
            }
            Err(_) => {
                drop(reply.send(Reply::Unsent(trip, gone())));
                return Ok(());
            }
        };
        self.calls_end = self.out.len();
        self.busy_ms = self.net.now_ms();
        self.ping_if_quiet();
        self.slots.push(Slot {
            id,
            answers,
            trip: Some(trip),
            reply: Some(reply),
            sending,
            sent: Sent::Queued { start },
            head: None,
            data: Vec::new(),
            ended: false,
            outcome: None,
            chunks: None,
            ending: None,
            pending: None,
            unread: 0,
            #[cfg(feature = "sim")]
            late: crate::sim::ends_late(&self.net),
        });
        Ok(())
    }

    fn ping_if_quiet(&mut self) {
        let quiet_ms = self.net.now_ms().saturating_sub(self.heard_ms);
        if quiet_ms < PING_QUIET_MS || self.pinged {
            return;
        }
        if let Some(connection) = self.connection.as_mut() {
            self.pinged = connection.ping(PING_PAYLOAD, &mut self.out);
        }
    }

    fn send_bodies(&mut self, cx: &mut Context<'_>) -> Result<bool, Error> {
        let mut progress = false;
        let writable = std::mem::take(&mut self.writable);
        let connection = self.connection.as_mut().ok_or_else(gone)?;
        let mut budget = if sim_canary!("mux-encodes-behind-a-call") {
            usize::MAX
        } else {
            UPLOAD_BYTES_PER_FLUSH
        };
        for slot in &mut self.slots {
            if budget == 0 {
                break;
            }
            let Some((body, send)) = slot.sending.take() else {
                continue;
            };
            let Some(trip) = slot.trip.as_mut() else {
                continue;
            };
            let before = self.out.len();
            slot.sending = match send {
                Send::Full(at) => {
                    let data = trip.body.full().unwrap_or_default();
                    let rest = data.get(at..).unwrap_or_default();
                    let piece = rest.get(..budget.min(rest.len())).unwrap_or_default();
                    let ends = piece.len() == rest.len();
                    sent(
                        connection.send_body(body, piece, ends, &mut self.out),
                        |taken| Send::Full(at + taken),
                    )
                }
                Send::Streamed(chunk) => {
                    slot.sent = slot.sent.body_taken();
                    let streamed = stream_body(
                        connection,
                        (body, chunk, budget),
                        &mut trip.body,
                        cx,
                        &mut self.out,
                    );
                    streamed.unwrap_or_else(|error| {
                        slot.outcome = Some(Outcome::Failed(error));
                        None
                    })
                }
            };
            let grown = self.out.len() - before;
            budget = budget.saturating_sub(grown);
            if grown > 0 {
                self.calls_end = self.out.len();
            }
            progress |= grown > 0 || (writable && slot.sending.is_none());
        }
        Ok(progress)
    }

    fn deliver(&mut self, cx: &mut Context<'_>) -> bool {
        let mut progress = false;
        let mut at = self.slots.len();
        // Bound: each turn settles one of at most STREAMS_MAX slots.
        while at > 0 {
            at -= 1;
            let Some(slot) = self.slots.get_mut(at) else {
                break;
            };
            let settled = settle(slot, cx);
            progress |= settled.progress;
            if let Some(credit) = settled.credit
                && let Some(connection) = self.connection.as_mut()
            {
                connection.consumed(slot.id, credit, &mut self.out);
            }
            if settled.cancel
                && let Some(connection) = self.connection.as_mut()
            {
                connection.cancel(slot.id, &mut self.out);
            }
            if settled.finished {
                self.slots.swap_remove(at);
                self.busy_ms = self.net.now_ms();
            }
        }
        progress
    }

    fn flush(&mut self, cx: &mut Context<'_>) -> bool {
        let mut progress = false;
        if self.unwritable.is_some() {
            return false;
        }
        // Bound: each turn writes at least one byte of `out`, or waits.
        while self.written < self.out.len() {
            let rest = self.out.get(self.written..).unwrap_or_default();
            match self.tls.poll_write(cx, rest) {
                Poll::Pending => return progress,
                Poll::Ready(Err(error)) => {
                    self.stop_writing(lost(self.network, error));
                    return true;
                }
                Poll::Ready(Ok(0)) => {
                    self.stop_writing(gone());
                    return true;
                }
                Poll::Ready(Ok(written)) => {
                    self.written += written;
                    self.owner = self.owner.woken();
                    progress = true;
                    self.mark_written();
                }
            }
        }
        if !self.out.is_empty() {
            self.out.clear();
            self.written = 0;
            self.calls_end = 0;
            for slot in &mut self.slots {
                if !sim_canary!("mux-resends-written") {
                    slot.sent = Sent::Written;
                }
            }
            if let Some(connection) = self.connection.as_mut() {
                connection.flushed();
            }
        }
        progress
    }

    fn mark_written(&mut self) {
        if sim_canary!("mux-resends-written") {
            return;
        }
        for slot in &mut self.slots {
            slot.sent = slot.sent.after_write(self.written);
        }
    }

    fn size_inbox(&mut self) {
        let idle = self.slots.is_empty() && self.held == 0;
        if idle && self.inbox.len() > MUX_INBOX_IDLE {
            self.inbox = vec![0; MUX_INBOX_IDLE];
            if self.out.is_empty() {
                self.out = Vec::new();
            }
        }
        let wanted = if idle {
            MUX_INBOX_IDLE
        } else if self.held == self.inbox.len() {
            (self.inbox.len() * 2).clamp(MUX_INBOX_FIRST, MUX_INBOX_BYTES)
        } else {
            self.inbox.len().max(MUX_INBOX_FIRST)
        };
        if wanted > self.inbox.len() {
            self.inbox.resize(wanted, 0);
        }
    }

    fn receive(&mut self, cx: &mut Context<'_>) -> Result<bool, Error> {
        if self.landing == Landing::Inbox {
            self.size_inbox();
        }
        self.tls.keep_buffers(!self.slots.is_empty());
        let read = self.tls.poll_read_into_at(cx, &mut self.inbox, self.held);
        self.landing = if read.is_pending() && self.inbox.is_empty() {
            Landing::Lent
        } else {
            Landing::Inbox
        };
        let read = match read {
            Poll::Pending => return Ok(false),
            Poll::Ready(Err(error)) => return Err(lost(self.network, error)),
            Poll::Ready(Ok(0)) => return Err(gone()),
            Poll::Ready(Ok(read)) => read,
        };
        self.held += read;
        if self.unwritable.is_none() || sim_canary!("mux-unwritable-takes-calls") {
            self.heard_ms = self.net.now_ms();
            self.pinged = false;
        }
        let mut connection = self.connection.take().ok_or_else(gone)?;
        connection.advance(self.heard_ms);
        let input = self.inbox.get(..self.held).unwrap_or_default();
        let slots = &mut self.slots;
        let mut writable = false;
        let mut away = false;
        let read = connection.read(input, &mut self.out, &mut |event| {
            on_event(slots, event, &mut writable, &mut away);
        });
        let (connection, used) = read.map_err(|failed| violation(failed.violation))?;
        self.connection = Some(connection);
        self.writable |= writable;
        self.away |= away;
        self.inbox.copy_within(used..self.held, 0);
        self.held -= used;
        Ok(true)
    }

    fn poll_timer(&mut self, cx: &mut Context<'_>) -> Poll<()> {
        let now_ms = self.net.now_ms();
        let due_ms = if self.slots.is_empty() {
            self.busy_ms.saturating_add(IDLE_AGE_MS)
        } else if self.pinged {
            self.heard_ms.saturating_add(HANDSHAKE_STALL_MS)
        } else {
            self.heard_ms.saturating_add(PING_QUIET_MS)
        };
        if due_ms <= now_ms {
            return Poll::Ready(());
        }
        if self.timer.is_none() || self.timer_ms > due_ms {
            self.timer = Some(self.net.sleep_until_ms(due_ms));
            self.timer_ms = due_ms;
        }
        match self.timer.as_mut().map(|timer| timer.as_mut().poll(cx)) {
            Some(Poll::Ready(_)) => {
                self.timer = None;
                cx.waker().wake_by_ref();
                Poll::Pending
            }
            _ => Poll::Pending,
        }
    }

    fn on_timer(&mut self) -> Option<Error> {
        self.timer = None;
        if self.slots.is_empty() {
            return Some(gone());
        }
        if sim_canary!("mux-stall-unbounded") {
            self.heard_ms = self.net.now_ms();
            return None;
        }
        if self.pinged {
            return Some(crate::stall::stalled_connection(self.network));
        }
        if let Some(connection) = self.connection.as_mut() {
            self.pinged = connection.ping(PING_PAYLOAD, &mut self.out);
        }
        None
    }

    fn stop_writing(&mut self, error: Error) {
        if !sim_canary!("mux-unwritable-takes-calls") {
            self.refuse_queued(&error);
            let (queued, kept): (Vec<Slot>, Vec<Slot>) = self
                .slots
                .drain(..)
                .partition(|slot| matches!(slot.sent, Sent::Queued { .. }));
            self.slots = kept;
            for slot in queued {
                if let Some(connection) = self.connection.as_mut() {
                    connection.cancel(slot.id, &mut self.out);
                }
                fail_slot(slot, &error);
            }
        }
        self.unwritable = Some(error);
    }

    fn fail_all(&mut self, error: &Error) {
        for slot in self.slots.drain(..) {
            fail_slot(slot, error);
        }
        self.refuse_queued(error);
    }

    fn refuse_queued(&mut self, error: &Error) {
        if let Some(mut opens) = self.opens.take() {
            let mut quiet = Context::from_waker(std::task::Waker::noop());
            // Bound: the queue holds at most OPENS_QUEUED_MAX opens.
            for _ in 0..OPENS_QUEUED_MAX {
                let Poll::Ready(Some(open)) = opens.poll_recv(&mut quiet) else {
                    break;
                };
                open.refuse(error);
            }
        }
    }
}

fn sent(sent: BodySent, more: impl FnOnce(usize) -> Send) -> Option<(RequestBody, Send)> {
    match sent {
        BodySent::More { body, taken } => Some((body, more(taken))),
        BodySent::Done { .. } | BodySent::Gone(_) => None,
    }
}

fn stream_body(
    connection: &mut Connection,
    (body, chunk, budget): (RequestBody, Option<(Vec<u8>, usize)>, usize),
    source: &mut Body,
    cx: &mut Context<'_>,
    out: &mut Vec<u8>,
) -> Result<Option<(RequestBody, Send)>, Error> {
    let (data, at) = match chunk {
        Some(chunk) => chunk,
        None => match Pin::new(&mut *source).poll_next(cx) {
            Poll::Pending => return Ok(Some((body, Send::Streamed(None)))),
            Poll::Ready(Some(Ok(data))) => (data, 0),
            Poll::Ready(None) => {
                let ended = connection.send_body(body, &[], true, out);
                return Ok(sent(ended, |_| Send::Streamed(None)));
            }
            Poll::Ready(Some(Err(error))) => {
                connection.cancel(body.stream(), out);
                return Err(error);
            }
        },
    };
    let rest = data.get(at..).unwrap_or_default();
    let rest = rest.get(..budget.min(rest.len())).unwrap_or_default();
    Ok(match connection.send_body(body, rest, false, out) {
        BodySent::More { body, taken } if at + taken < data.len() => {
            Some((body, Send::Streamed(Some((data, at + taken)))))
        }
        BodySent::More { body, .. } => Some((body, Send::Streamed(None))),
        BodySent::Done { .. } | BodySent::Gone(_) => None,
    })
}

fn on_event(slots: &mut [Slot], event: Event<'_>, writable: &mut bool, away: &mut bool) {
    match event {
        Event::Head {
            stream,
            status,
            fields,
            end,
        } => {
            if let Some(slot) = slots.iter_mut().find(|slot| slot.id == stream) {
                slot.head = Some((status, fields));
                slot.ended |= end;
            }
        }
        Event::Data { stream, data, end } => {
            if let Some(slot) = slots.iter_mut().find(|slot| slot.id == stream) {
                if slot.data.capacity() == 0 && data.len() == http2::FRAME_BYTES_DEFAULT as usize {
                    slot.data.reserve(PIECE_BYTES_FIRST);
                }
                slot.data.extend_from_slice(data);
                slot.ended |= end;
            }
        }
        Event::Reset {
            stream,
            code,
            unprocessed,
        } => {
            if let Some(slot) = slots.iter_mut().find(|slot| slot.id == stream) {
                let unprocessed = unprocessed && !sim_canary!("mux-goaway-fails-unprocessed");
                slot.outcome = Some(Outcome::Reset(code, unprocessed));
            }
        }
        Event::Failed { stream, .. } => {
            if let Some(slot) = slots.iter_mut().find(|slot| slot.id == stream) {
                slot.outcome = Some(Outcome::Failed(Error::new(
                    ErrorCode::ProtocolError,
                    "HTTP/2: malformed response",
                )));
            }
        }
        Event::Away { .. } => *away = true,
        Event::Writable => *writable = true,
        Event::Settings | Event::Pong(_) => {}
    }
}

#[derive(Default)]
struct Settled {
    progress: bool,
    credit: Option<usize>,
    cancel: bool,
    finished: bool,
}

fn settle(slot: &mut Slot, cx: &mut Context<'_>) -> Settled {
    if let Some(reply) = slot.reply.as_mut()
        && reply.poll_canceled(cx).is_ready()
        && !sim_canary!("mux-sends-a-dropped-call")
    {
        slot.reply = None;
        slot.sending = None;
        return Settled {
            progress: true,
            credit: Some(std::mem::take(&mut slot.data).len()),
            cancel: true,
            finished: true,
        };
    }
    if let Some(outcome) = slot.outcome.take() {
        slot.sending = None;
        if !slot.ended {
            return fail_with(slot, &outcome);
        }
    }
    if slot.reply.is_some() {
        return answer(slot);
    }
    pass_on(slot, cx)
}

fn fail_with(slot: &mut Slot, outcome: &Outcome) -> Settled {
    let error = outcome_error(outcome);
    let resend =
        matches!(outcome, Outcome::Reset(_, true)) && slot.sent.may_send_again(Loss::Unprocessed);
    if resend && let (Some(trip), Some(reply)) = (slot.trip.take(), slot.reply.take()) {
        drop(reply.send(Reply::Unsent(trip, error)));
    } else {
        end_slot(slot, &error);
    }
    Settled {
        progress: true,
        credit: Some(std::mem::take(&mut slot.data).len()),
        cancel: false,
        finished: true,
    }
}

fn answer(slot: &mut Slot) -> Settled {
    if slot.sending.is_some() || slot.head.is_none() {
        return Settled::default();
    }
    if slot.answers == Answers::AtEnd && !slot.ended && slot.data.len() < INLINE_BODY_BYTES_MAX {
        return Settled::default();
    }
    let (Some((status, fields)), Some(trip), Some(reply)) =
        (slot.head.take(), slot.trip.take(), slot.reply.take())
    else {
        return Settled::default();
    };
    let headers = match Headers::from_fields(fields) {
        Ok(headers) => headers,
        Err(error) => {
            drop(reply.send(Reply::Failed(error)));
            return Settled {
                progress: true,
                credit: Some(std::mem::take(&mut slot.data).len()),
                cancel: true,
                finished: true,
            };
        }
    };
    if slot.ended {
        let data = std::mem::take(&mut slot.data);
        let credit = data.len();
        let body = if data.is_empty() {
            Body::empty()
        } else {
            Body::from(data)
        };
        drop(reply.send(Reply::Answer {
            trip,
            status,
            headers,
            body,
        }));
        return Settled {
            progress: true,
            credit: Some(credit),
            cancel: false,
            finished: true,
        };
    }
    let (chunks, receiver) = mpsc::channel(BODY_CHUNKS_QUEUED);
    let (ending, ended) = oneshot::channel();
    slot.chunks = Some(chunks);
    slot.ending = Some(ending);
    let body = Body::chunks(Box::pin(Incoming {
        chunks: receiver,
        end: End::Waiting(ended),
    }));
    let reply_sent = reply.send(Reply::Answer {
        trip,
        status,
        headers,
        body,
    });
    Settled {
        progress: true,
        cancel: reply_sent.is_err(),
        finished: reply_sent.is_err(),
        credit: reply_sent
            .is_err()
            .then(|| std::mem::take(&mut slot.data).len()),
    }
}

fn pass_on(slot: &mut Slot, cx: &mut Context<'_>) -> Settled {
    let drained = slot.data.is_empty() && slot.pending.is_none();
    if slot.ended && slot.chunks.is_some() && (drained || !sim_canary!("mux-drops-a-received-body"))
    {
        return finish_body(slot);
    }
    let Some(chunks) = slot.chunks.as_mut() else {
        return Settled::default();
    };
    let mut progress = false;
    let mut credit = 0;
    if slot.unread > 0 {
        match chunks.poll_send(&mut None, cx) {
            Poll::Ready(Ok(())) => {
                credit = std::mem::take(&mut slot.unread);
                progress = true;
            }
            Poll::Ready(Err(_)) => return reader_gone(),
            Poll::Pending => {}
        }
    }
    if slot.unread == 0 {
        if slot.pending.is_none() && !slot.data.is_empty() {
            slot.pending = Some(Ok(std::mem::take(&mut slot.data)));
        }
        let length = match &slot.pending {
            Some(Ok(data)) => data.len(),
            _ => 0,
        };
        if slot.pending.is_some() {
            match chunks.poll_send(&mut slot.pending, cx) {
                Poll::Ready(Ok(())) => {
                    slot.unread = length;
                    progress = true;
                    let _ = chunks.poll_send(&mut None, cx);
                }
                Poll::Ready(Err(_)) => return reader_gone(),
                Poll::Pending => {}
            }
        }
    }
    let credit = (credit > 0 && !sim_canary!("mux-window-never-returned")).then_some(credit);
    if slot.data.is_empty() && slot.unread == 0 && poll_closed(chunks, cx) {
        return reader_gone();
    }
    Settled {
        progress,
        credit,
        cancel: false,
        finished: false,
    }
}

fn finish_body(slot: &mut Slot) -> Settled {
    let mut tail = match slot.pending.take() {
        Some(Ok(data)) => data,
        Some(Err(_)) | None => Vec::new(),
    };
    if tail.is_empty() {
        tail = std::mem::take(&mut slot.data);
    } else {
        tail.extend_from_slice(&slot.data);
        slot.data = Vec::new();
    }
    send_end(slot, Ok(tail));
    Settled {
        progress: true,
        credit: None,
        cancel: false,
        finished: slot.sending.is_none(),
    }
}

fn reader_gone() -> Settled {
    Settled {
        progress: true,
        credit: None,
        cancel: true,
        finished: true,
    }
}

fn poll_closed(chunks: &mut mpsc::Sender<Chunk>, cx: &mut Context<'_>) -> bool {
    matches!(chunks.poll_send(&mut None, cx), Poll::Ready(Err(_)))
}

fn outcome_error(outcome: &Outcome) -> Error {
    match outcome {
        Outcome::Reset(code, _) => Error::new(
            ErrorCode::NetworkError,
            format!("HTTP/2: the server reset the stream, code {}", code.0),
        ),
        Outcome::Failed(error) => error.clone(),
    }
}

fn end_slot(slot: &mut Slot, error: &Error) {
    if let Some(reply) = slot.reply.take() {
        drop(reply.send(Reply::Failed(error.clone())));
    }
    let end = if sim_canary!("mux-failed-body-reads-complete") {
        Ok(Vec::new())
    } else {
        Err(error.clone())
    };
    send_end(slot, end);
}

fn send_end(slot: &mut Slot, end: Result<Vec<u8>, Error>) {
    let Some(ending) = slot.ending.take() else {
        slot.chunks = None;
        return;
    };
    #[cfg(feature = "sim")]
    if let Some(net) = slot.late.take() {
        slot.chunks = None;
        crate::sim::send_late(&net, Box::new(move || drop(ending.send(end))));
        return;
    }
    drop(ending.send(end));
    slot.chunks = None;
}

fn fail_slot(mut slot: Slot, error: &Error) {
    if slot.sent.may_send_again(Loss::Connection)
        && let (Some(trip), Some(reply)) = (slot.trip.take(), slot.reply.take())
    {
        drop(reply.send(Reply::Unsent(trip, error.clone())));
        return;
    }
    let error = if sim_canary!("mux-stall-invites-a-resend") {
        error.clone()
    } else {
        error.without_network_kind()
    };
    let error = &error;
    if slot.ended && !sim_canary!("mux-drops-a-received-body") {
        slot.sending = None;
        if slot.reply.is_some() {
            let _ = answer(&mut slot);
        }
        if slot.reply.is_none() {
            if slot.chunks.is_some() {
                let _ = finish_body(&mut slot);
            }
            return;
        }
    }
    end_slot(&mut slot, error);
}

fn violation(violation: http2::Violation) -> Error {
    Error::new(
        ErrorCode::ProtocolError,
        format!("HTTP/2: the server broke the protocol ({violation:?})"),
    )
}

fn invalid_head() -> Error {
    Error::new(ErrorCode::Unsupported, "invalid request head")
}

fn request_fields<'t>(
    trip: &'t Trip,
    digits: &'t mut [u8; LENGTH_DIGITS_MAX],
    slots: &'t mut [(&'t str, &'t [u8]); REQUEST_FIELDS_MAX],
) -> Option<&'t [(&'t str, &'t [u8])]> {
    let length = match trip.body.exact_len() {
        Some(0) if !matches!(trip.method.as_str(), "POST" | "PUT" | "PATCH") => None,
        Some(bytes) => Some(("content-length", decimal(bytes, digits))),
        None => None,
    };
    let kept = trip
        .headers
        .iter()
        .filter(|(name, _)| !http1::set_by_client(name));
    let mut all = kept.chain(length);
    let mut count = 0;
    for (slot, field) in slots.iter_mut().zip(all.by_ref()) {
        *slot = field;
        count += 1;
    }
    if all.next().is_some() {
        return None;
    }
    slots.get(..count)
}

fn decimal(mut value: u64, digits: &mut [u8; LENGTH_DIGITS_MAX]) -> &[u8] {
    let mut at = LENGTH_DIGITS_MAX;
    // Bound: a u64 has at most LENGTH_DIGITS_MAX decimal digits.
    loop {
        at -= 1;
        if let Some(digit) = digits.get_mut(at) {
            *digit = b'0' + u8::try_from(value % 10).unwrap_or(0);
        }
        value /= 10;
        if value == 0 || at == 0 {
            break;
        }
    }
    digits.get(at..).unwrap_or_default()
}

struct Incoming {
    chunks: mpsc::Receiver<Chunk>,
    end: End,
}

enum End {
    Waiting(oneshot::Receiver<Result<Vec<u8>, Error>>),
    Tail(Vec<u8>),
    Complete,
    Reported,
}

impl Incoming {
    fn poll_end(&mut self, cx: &mut Context<'_>) -> Option<Error> {
        let End::Waiting(ended) = &mut self.end else {
            return None;
        };
        let Poll::Ready(ended) = Pin::new(ended).poll(cx) else {
            return None;
        };
        match ended {
            Ok(Ok(tail)) => {
                self.end = End::Tail(tail);
                None
            }
            Ok(Err(error)) => {
                self.end = End::Reported;
                Some(error)
            }
            Err(_) => {
                self.end = End::Reported;
                Some(gone())
            }
        }
    }
}

impl Stream for Incoming {
    type Item = Chunk;

    fn poll_next(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Option<Chunk>> {
        let this = self.get_mut();
        if let Some(error) = this.poll_end(cx) {
            return Poll::Ready(Some(Err(error)));
        }
        if let Some(chunk) = ready!(this.chunks.poll_recv(cx)) {
            return Poll::Ready(Some(chunk));
        }
        if matches!(this.end, End::Waiting(_)) {
            if sim_canary!("mux-body-ends-before-its-end") {
                this.end = End::Reported;
                return Poll::Ready(Some(Err(gone())));
            }
            if let Some(error) = this.poll_end(cx) {
                return Poll::Ready(Some(Err(error)));
            }
            if matches!(this.end, End::Waiting(_)) {
                return Poll::Pending;
            }
        }
        match std::mem::replace(&mut this.end, End::Complete) {
            End::Tail(tail) if !tail.is_empty() => Poll::Ready(Some(Ok(tail))),
            End::Waiting(_) => {
                this.end = End::Reported;
                Poll::Ready(Some(Err(gone())))
            }
            End::Tail(_) | End::Complete => Poll::Ready(None),
            End::Reported => {
                this.end = End::Reported;
                Poll::Ready(None)
            }
        }
    }
}
