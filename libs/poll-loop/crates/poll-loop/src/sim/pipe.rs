use std::collections::VecDeque;
use std::future::poll_fn;
use std::io::ErrorKind;
use std::net::SocketAddr;
use std::sync::Arc;
use std::task::{Context, Poll, Waker};

use super::trace::Event;
use super::{BACKLOG_MAX, Inner, PIPE_BYTES_MAX, State, sim_canary};
use crate::bounds::{CONNECT_TIMEOUT_MS, SOCKETS_MAX};
use crate::seam::{Bound, ByteStream, Net, NetError};

const CLIENT: u8 = 0;
const SERVER: u8 = 1;

struct Segment {
    deliver_ms: u64,
    bytes: Vec<u8>,
    at: usize,
}

#[derive(Default)]
struct Pipe {
    segments: VecDeque<Segment>,
    bytes: u64,
    last_deliver_ms: u64,
    reader: Option<Waker>,
    writer: Option<Waker>,
    closed: bool,
}

pub(super) struct Conn {
    pipes: [Pipe; 2],
    alive: [bool; 2],
    reset: bool,
}

pub(super) struct ListenerState {
    backlog: VecDeque<u64>,
    waker: Option<Waker>,
}

pub struct SimListener {
    inner: Arc<Inner>,
    address: SocketAddr,
}

struct SimStream {
    inner: Arc<Inner>,
    conn: u64,
    side: u8,
}

fn wake(slot: &mut Option<Waker>) {
    if let Some(waker) = slot.take() {
        waker.wake();
    }
}

fn other(side: u8) -> u8 {
    1 - side
}

impl Conn {
    fn new() -> Self {
        Self {
            pipes: [Pipe::default(), Pipe::default()],
            alive: [true, true],
            reset: false,
        }
    }

    fn pipe(&mut self, writer: u8) -> &mut Pipe {
        let [client, server] = &mut self.pipes;
        if writer == CLIENT { client } else { server }
    }

    fn alive(&self, side: u8) -> bool {
        let [client, server] = self.alive;
        if side == CLIENT { client } else { server }
    }

    pub(super) fn next_delivery_ms(&self, now_ms: u64) -> Option<u64> {
        self.pipes
            .iter()
            .filter_map(|pipe| pipe.segments.front())
            .map(|segment| segment.deliver_ms)
            .filter(|&deliver_ms| deliver_ms > now_ms)
            .min()
    }

    pub(super) fn wake_delivered(&mut self, before_ms: u64, now_ms: u64) {
        for pipe in &mut self.pipes {
            if pipe.segments.front().is_some_and(|segment| {
                segment.deliver_ms > before_ms && segment.deliver_ms <= now_ms
            }) {
                wake(&mut pipe.reader);
            }
        }
    }

    fn wake_all(&mut self) {
        for pipe in &mut self.pipes {
            wake(&mut pipe.reader);
            wake(&mut pipe.writer);
        }
    }
}

pub(super) fn listen(inner: &Arc<Inner>, address: SocketAddr) -> Result<SimListener, NetError> {
    inner.state.with(|state| {
        if state.listeners.contains_key(&address) {
            return Err(NetError::Io(ErrorKind::AddrInUse));
        }
        let listener = ListenerState {
            backlog: VecDeque::new(),
            waker: None,
        };
        state.listeners.insert(address, listener);
        Ok(())
    })?;
    Ok(SimListener {
        inner: Arc::clone(inner),
        address,
    })
}

pub(super) async fn connect(
    inner: Arc<Inner>,
    address: SocketAddr,
) -> Result<Box<dyn ByteStream>, NetError> {
    let dropped_ms = inner.state.with(|state| {
        state
            .black_holes
            .contains(&address)
            .then_some(state.now_ms + CONNECT_TIMEOUT_MS)
    });
    let unanswered_ms = dropped_ms.or_else(|| inner.state.with(State::unanswered_ms));
    if let Some(deadline_ms) = unanswered_ms {
        let net = super::SimNet {
            inner: Arc::clone(&inner),
        };
        net.sleep_until_ms(deadline_ms).await?;
        inner
            .state
            .with(|state| state.record(&Event::TimedOut { address }));
        return Err(NetError::Timeout);
    }
    let handshake_ms = inner.state.with(|state| {
        let delay_ms_max = state.faults.delay_ms_max;
        (delay_ms_max > 0).then(|| state.now_ms + state.rng.below(delay_ms_max + 1))
    });
    if let Some(deadline_ms) = handshake_ms {
        let net = super::SimNet {
            inner: Arc::clone(&inner),
        };
        net.sleep_until_ms(deadline_ms).await?;
    }
    let conn = inner.state.with(|state| state.open(address))?;
    Ok(Box::new(SimStream {
        inner,
        conn,
        side: CLIENT,
    }))
}

impl State {
    fn unanswered_ms(&mut self) -> Option<u64> {
        if !self.rng.roll(self.timeouts_per_mille) {
            return None;
        }
        self.injected.timeouts += 1;
        let timeout_ms = if sim_canary!(self, "connect-times-out-early") {
            CONNECT_TIMEOUT_MS / 2
        } else {
            CONNECT_TIMEOUT_MS
        };
        Some(self.now_ms + timeout_ms)
    }

    fn open(&mut self, address: SocketAddr) -> Result<u64, NetError> {
        let refuse = self.rng.roll(self.faults.connect_refused_per_mille)
            && !sim_canary!(self, "faults-ignore-their-setting");
        let full = u32::try_from(self.conns.len()).map_or(true, |open| open >= SOCKETS_MAX);
        let conn = self.conn_seq + 1;
        let Some(listener) = self.listeners.get_mut(&address) else {
            self.record(&Event::Refused { address });
            return Err(NetError::Refused);
        };
        if full {
            return Err(NetError::Full(Bound::Sockets));
        }
        let backlog_full =
            u32::try_from(listener.backlog.len()).map_or(true, |queued| queued >= BACKLOG_MAX);
        if refuse || backlog_full {
            if refuse {
                self.injected.refused += 1;
            }
            self.record(&Event::Refused { address });
            return Err(NetError::Refused);
        }
        listener.backlog.push_back(conn);
        wake(&mut listener.waker);
        self.conn_seq = conn;
        self.conns.insert(conn, Conn::new());
        self.record(&Event::Connect {
            address,
            conn: Some(conn),
        });
        Ok(conn)
    }

    fn accept(&mut self, address: SocketAddr, waker: &Waker) -> Poll<Result<u64, NetError>> {
        let Some(listener) = self.listeners.get_mut(&address) else {
            return Poll::Ready(Err(NetError::Shutdown));
        };
        let Some(conn) = listener.backlog.pop_front() else {
            listener.waker = Some(waker.clone());
            return Poll::Pending;
        };
        self.record(&Event::Accept { conn });
        Poll::Ready(Ok(conn))
    }

    fn read(
        &mut self,
        conn: u64,
        side: u8,
        waker: &Waker,
        buf: &mut [u8],
    ) -> Poll<Result<usize, NetError>> {
        let now_ms = self.now_ms;
        let Some(entry) = self.conns.get_mut(&conn) else {
            return Poll::Ready(Err(NetError::Reset));
        };
        if entry.reset {
            return Poll::Ready(Err(NetError::Reset));
        }
        if buf.is_empty() {
            return Poll::Ready(Ok(0));
        }
        let peer_alive = entry.alive(other(side));
        let pipe = entry.pipe(other(side));
        let Some(segment) = pipe
            .segments
            .front_mut()
            .filter(|front| front.deliver_ms <= now_ms)
        else {
            if pipe.segments.is_empty() && (pipe.closed || !peer_alive) {
                return Poll::Ready(Ok(0));
            }
            pipe.reader = Some(waker.clone());
            return Poll::Pending;
        };
        let rest = segment.bytes.get(segment.at..).unwrap_or_default();
        let count = rest.len().min(buf.len());
        for (to, from) in buf.iter_mut().zip(rest) {
            *to = *from;
        }
        segment.at += count;
        if segment.at >= segment.bytes.len() {
            pipe.segments.pop_front();
        }
        let bytes = u64::try_from(count).unwrap_or(u64::MAX);
        assert!(pipe.bytes >= bytes, "a pipe holds what it delivers");
        pipe.bytes -= bytes;
        wake(&mut pipe.writer);
        self.record(&Event::Read { conn, side, bytes });
        Poll::Ready(Ok(count))
    }

    fn write(
        &mut self,
        conn: u64,
        side: u8,
        waker: &Waker,
        buf: &[u8],
    ) -> Poll<Result<usize, NetError>> {
        let reset = self.rng.roll(self.faults.reset_per_mille)
            && !sim_canary!(self, "faults-ignore-their-setting");
        let Some(entry) = self.conns.get_mut(&conn) else {
            return Poll::Ready(Err(NetError::Reset));
        };
        if entry.reset || !entry.alive(other(side)) {
            return Poll::Ready(Err(NetError::Reset));
        }
        if buf.is_empty() {
            return Poll::Ready(Ok(0));
        }
        if entry.pipe(side).closed {
            return Poll::Ready(Err(NetError::Io(ErrorKind::BrokenPipe)));
        }
        if reset {
            entry.reset = true;
            entry.wake_all();
            self.injected.resets += 1;
            self.record(&Event::Reset { conn });
            return Poll::Ready(Err(NetError::Reset));
        }
        let pipe = entry.pipe(side);
        let room = PIPE_BYTES_MAX.saturating_sub(pipe.bytes);
        if room == 0 {
            pipe.writer = Some(waker.clone());
            return Poll::Pending;
        }
        let count = buf.len().min(usize::try_from(room).unwrap_or(usize::MAX));
        self.deliver(conn, side, buf.get(..count).unwrap_or_default());
        Poll::Ready(Ok(count))
    }

    fn deliver(&mut self, conn: u64, side: u8, bytes: &[u8]) {
        let kept = if sim_canary!(self, "pipe-drops-a-byte") && bytes.len() > 1 {
            bytes.get(1..).unwrap_or_default()
        } else {
            bytes
        };
        let delay_ms = match self.faults.delay_ms_max {
            0 => 0,
            delay_ms_max => self.rng.below(delay_ms_max + 1),
        };
        if delay_ms > 0 {
            self.injected.delayed += 1;
        }
        let now_ms = self.now_ms;
        let lose_wake = sim_canary!(self, "reader-wake-lost");
        let Some(pipe) = self.conns.get_mut(&conn).map(|entry| entry.pipe(side)) else {
            return;
        };
        let deliver_ms = (now_ms + delay_ms).max(pipe.last_deliver_ms);
        pipe.last_deliver_ms = deliver_ms;
        let length = u64::try_from(kept.len()).unwrap_or(u64::MAX);
        pipe.bytes += length;
        assert!(
            pipe.bytes <= PIPE_BYTES_MAX,
            "a pipe holds at most its bound"
        );
        pipe.segments.push_back(Segment {
            deliver_ms,
            bytes: kept.to_vec(),
            at: 0,
        });
        if deliver_ms <= now_ms && !lose_wake {
            wake(&mut pipe.reader);
        }
        let event = Event::Write {
            conn,
            side,
            bytes: length,
            deliver_ms,
        };
        self.record(&event);
    }

    fn close(&mut self, conn: u64, side: u8) -> Result<(), NetError> {
        let Some(entry) = self.conns.get_mut(&conn) else {
            return Err(NetError::Reset);
        };
        let pipe = entry.pipe(side);
        pipe.closed = true;
        wake(&mut pipe.reader);
        self.record(&Event::Close { conn, side });
        Ok(())
    }

    fn gone(&mut self, conn: u64, side: u8) {
        let Some(entry) = self.conns.get_mut(&conn) else {
            return;
        };
        let [client, server] = &mut entry.alive;
        *(if side == CLIENT { client } else { server }) = false;
        entry.pipe(side).closed = true;
        wake(&mut entry.pipe(side).reader);
        wake(&mut entry.pipe(other(side)).writer);
        let ended = !entry.alive(CLIENT) && !entry.alive(SERVER);
        if ended {
            self.conns.remove(&conn);
        }
        self.record(&Event::Gone { conn, side });
    }
}

impl SimListener {
    pub fn address(&self) -> SocketAddr {
        self.address
    }

    pub fn poll_accept(
        &self,
        context: &mut Context<'_>,
    ) -> Poll<Result<Box<dyn ByteStream>, NetError>> {
        let waker = super::home::route(&self.inner, context.waker());
        let accepted = self
            .inner
            .state
            .with(|state| state.accept(self.address, &waker));
        accepted.map(|conn| {
            conn.map(|conn| {
                Box::new(SimStream {
                    inner: Arc::clone(&self.inner),
                    conn,
                    side: SERVER,
                }) as Box<dyn ByteStream>
            })
        })
    }

    pub async fn accept(&self) -> Result<Box<dyn ByteStream>, NetError> {
        poll_fn(|context| self.poll_accept(context)).await
    }
}

impl Drop for SimListener {
    fn drop(&mut self) {
        self.inner.state.with(|state| {
            let Some(listener) = state.listeners.remove(&self.address) else {
                return;
            };
            for conn in listener.backlog {
                state.gone(conn, SERVER);
            }
        });
    }
}

impl ByteStream for SimStream {
    fn poll_read(
        &mut self,
        context: &mut Context<'_>,
        buf: &mut [u8],
    ) -> Poll<Result<usize, NetError>> {
        let (conn, side) = (self.conn, self.side);
        let waker = super::home::route(&self.inner, context.waker());
        self.inner
            .state
            .with(|state| state.read(conn, side, &waker, buf))
    }

    fn poll_write(
        &mut self,
        context: &mut Context<'_>,
        buf: &[u8],
    ) -> Poll<Result<usize, NetError>> {
        let (conn, side) = (self.conn, self.side);
        let waker = super::home::route(&self.inner, context.waker());
        self.inner
            .state
            .with(|state| state.write(conn, side, &waker, buf))
    }

    fn poll_close(&mut self, _context: &mut Context<'_>) -> Poll<Result<(), NetError>> {
        let (conn, side) = (self.conn, self.side);
        Poll::Ready(self.inner.state.with(|state| state.close(conn, side)))
    }
}

impl Drop for SimStream {
    fn drop(&mut self) {
        let (conn, side) = (self.conn, self.side);
        self.inner.state.with(|state| state.gone(conn, side));
    }
}
