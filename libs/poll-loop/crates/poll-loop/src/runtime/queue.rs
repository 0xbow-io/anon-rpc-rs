use core::sync::atomic::{Ordering, fence};
use std::collections::BTreeMap;
use std::future::{Future, poll_fn};
use std::io::ErrorKind;
use std::net::{SocketAddr, TcpStream};
use std::pin::Pin;
use std::sync::{Arc, Weak};
use std::task::{Context, Poll, Waker};

use channel::mpsc;

use super::shared::{Edges, Flag, Locked, Pending, Sequence};
use super::sleep::Sleep;
use super::stream::net_error;
use super::{Direction, Handle, MAILBOX_MAX, wake_socket};
use crate::bounds::{CONNECT_TIMEOUT_MS, SOCKETS_MAX};
use crate::seam::NetError;
use crate::sys;

pub(crate) struct Token {
    id: usize,
    edges: Edges,
}

pub(crate) struct Adopt {
    id: usize,
    socket: Weak<Socket>,
}

pub(crate) type Mailbox = mpsc::Sender<Adopt>;

pub(crate) struct Socket {
    pub(crate) stream: TcpStream,
    raw: sys::Raw,
    token: Token,
    pub(crate) watch: Locked<Watch>,
}

#[derive(Default)]
pub(crate) struct Watch {
    read: Option<Waker>,
    write: Option<Waker>,
    writes_watched: bool,
}

impl Watch {
    pub(crate) fn take_all(&mut self) -> [Option<Waker>; 2] {
        [self.read.take(), self.write.take()]
    }
}

pub(crate) struct WakeSignal {
    poller: sys::Poller,
    armed: Flag,
    tokens: Sequence,
}

pub(crate) struct Waiter {
    commands: mpsc::Receiver<Adopt>,
    commands_open: bool,
    sockets: BTreeMap<usize, Weak<Socket>>,
    events: sys::Events,
    woken: Vec<Waker>,
}

fn bound(count: u32) -> usize {
    usize::try_from(count).unwrap_or(usize::MAX)
}

fn is_write(direction: Direction) -> bool {
    matches!(direction, Direction::Write)
}

pub(crate) fn open() -> Result<(Waiter, WakeSignal, Mailbox), NetError> {
    let poller = sys::Poller::new().map_err(NetError::Io)?;
    let (mailbox, commands) = mpsc::channel(MAILBOX_MAX);
    let waiter = Waiter {
        commands,
        commands_open: true,
        sockets: BTreeMap::new(),
        events: sys::Events::new(),
        woken: Vec::new(),
    };
    let signal = WakeSignal {
        poller,
        armed: Flag::new(false),
        tokens: Sequence::new(),
    };
    Ok((waiter, signal, mailbox))
}

impl WakeSignal {
    pub(crate) fn arm(&self) {
        self.armed.set();
        fence(Ordering::SeqCst);
    }

    pub(crate) fn disarm(&self) {
        self.armed.clear();
    }

    pub(crate) fn signal(&self) {
        fence(Ordering::SeqCst);
        if self.armed.take() {
            self.poller.wake().unwrap_or(());
        }
    }
}

pub(crate) async fn connect(
    handle: &Arc<Handle>,
    address: SocketAddr,
) -> Result<Arc<Socket>, NetError> {
    let (stream, connecting) = sys::open_stream(address).map_err(|error| net_error(&error))?;
    let raw = sys::raw(&stream).ok_or(NetError::Io(ErrorKind::InvalidInput))?;
    let signal = &handle.shared.signal;
    let socket = Arc::new(Socket {
        stream,
        raw,
        token: Token {
            id: signal.tokens.next(sys::WAKE_TOKEN),
            edges: Edges::new(),
        },
        watch: Locked::new(Watch::default()),
    });
    let adopt = Adopt {
        id: socket.token.id,
        socket: Arc::downgrade(&socket),
    };
    handle
        .mailbox
        .send(adopt)
        .await
        .map_err(|_| NetError::Shutdown)?;
    handle.shared.pending.mark(Pending::MAILBOX);
    signal
        .poller
        .register(raw, socket.token.id, connecting)
        .map_err(NetError::Io)?;
    if connecting {
        established(handle, &socket).await?;
    }
    socket
        .stream
        .set_nodelay(true)
        .map_err(|error| net_error(&error))?;
    Ok(socket)
}

async fn established(handle: &Arc<Handle>, socket: &Socket) -> Result<(), NetError> {
    let deadline_ms = handle.shared.clock.now_ms().saturating_add(CONNECT_TIMEOUT_MS);
    let mut timeout = Sleep::new(Arc::clone(handle), deadline_ms);
    poll_fn(|context| {
        if let Poll::Ready(done) = poll_established(socket, context) {
            return Poll::Ready(done);
        }
        match Pin::new(&mut timeout).poll(context) {
            Poll::Ready(Ok(())) => Poll::Ready(Err(NetError::Timeout)),
            Poll::Ready(Err(error)) => Poll::Ready(Err(error)),
            Poll::Pending => Poll::Pending,
        }
    })
    .await
}

fn poll_established(socket: &Socket, context: &Context<'_>) -> Poll<Result<(), NetError>> {
    let seen = seen(socket, Direction::Write);
    if seen == 0
        && let Parked::Waiting { .. } = park(socket, Direction::Write, seen, false, context)
    {
        return Poll::Pending;
    }
    match socket.stream.take_error() {
        Ok(None) => Poll::Ready(Ok(())),
        Ok(Some(error)) | Err(error) => Poll::Ready(Err(net_error(&error))),
    }
}

pub(crate) fn release(_socket: &Socket) {}

enum Parked {
    Retry,
    Waiting { watch_writes: bool },
}

pub(crate) type Seen = u32;

pub(crate) fn unchanged(blocked: Option<Seen>, seen: Seen) -> bool {
    blocked == Some(seen)
}

pub(crate) fn drained_by_short_read(socket: &Socket) -> bool {
    !socket.token.edges.ended()
}

pub(crate) fn seen(socket: &Socket, direction: Direction) -> Seen {
    socket.token.edges.seen(is_write(direction))
}

fn park(
    socket: &Socket,
    direction: Direction,
    seen: u32,
    watch: bool,
    context: &Context<'_>,
) -> Parked {
    let write = is_write(direction);
    socket.watch.with(|kept| {
        if socket.token.edges.seen(write) != seen {
            return Parked::Retry;
        }
        let slot = if write { &mut kept.write } else { &mut kept.read };
        match slot {
            Some(waker) => waker.clone_from(context.waker()),
            None => *slot = Some(context.waker().clone()),
        }
        let watch_writes = watch && write && !std::mem::replace(&mut kept.writes_watched, true);
        Parked::Waiting { watch_writes }
    })
}

pub(crate) fn interest(
    handle: &Handle,
    socket: &Arc<Socket>,
    direction: Direction,
    seen: u32,
    context: &Context<'_>,
) -> Poll<Result<(), NetError>> {
    match park(socket, direction, seen, true, context) {
        Parked::Retry => return Poll::Ready(Ok(())),
        Parked::Waiting { watch_writes: true } => {
            let poller = &handle.shared.signal.poller;
            if let Err(kind) = poller.watch_writes(socket.raw, socket.token.id) {
                return Poll::Ready(Err(NetError::Io(kind)));
            }
        }
        Parked::Waiting { watch_writes: false } => {}
    }
    if handle.shared.closed.is_set() {
        return Poll::Ready(Err(NetError::Shutdown));
    }
    Poll::Pending
}

impl Waiter {
    pub(crate) fn is_open(&self) -> bool {
        self.commands_open
    }

    pub(crate) fn receive(&mut self) -> bool {
        if !self.commands_open {
            return false;
        }
        let mut context = Context::from_waker(Waker::noop());
        for _ in 0..MAILBOX_MAX {
            match self.commands.poll_recv(&mut context) {
                Poll::Ready(Some(adopt)) => self.adopt(adopt),
                Poll::Ready(None) => {
                    self.commands_open = false;
                    return false;
                }
                Poll::Pending => return false,
            }
        }
        true
    }

    fn adopt(&mut self, adopt: Adopt) {
        if adopt.socket.strong_count() == 0 {
            return;
        }
        if self.sockets.len() >= bound(SOCKETS_MAX) {
            self.sockets.retain(|_, kept| kept.strong_count() > 0);
        }
        assert!(
            self.sockets.len() < bound(SOCKETS_MAX),
            "every live socket holds a permit"
        );
        let replaced = self.sockets.insert(adopt.id, adopt.socket);
        assert!(
            replaced.is_none_or(|old| old.strong_count() == 0),
            "a token names one live socket"
        );
    }

    pub(crate) fn wait(&mut self, signal: &WakeSignal, timeout_ms: i32) {
        let polled = signal.poller.wait(&mut self.events, timeout_ms);
        signal.disarm();
        if polled.is_err() {
            return;
        }
        for index in 0..self.events.len() {
            if let Some(ready) = self.events.get(index) {
                self.dispatch(ready);
            }
        }
        for waker in self.woken.drain(..) {
            waker.wake();
        }
    }

    fn find(&mut self, token: usize) -> Option<Arc<Socket>> {
        let socket = if let Some(kept) = self.sockets.get(&token) {
            kept.upgrade()
        } else {
            self.receive();
            self.sockets.get(&token)?.upgrade()
        };
        if socket.is_none() {
            self.sockets.remove(&token);
        }
        socket
    }

    fn dispatch(&mut self, ready: sys::Readiness) {
        if ready.wake {
            return;
        }
        let Some(socket) = self.find(ready.token) else {
            return;
        };
        let woken = &mut self.woken;
        if ready.ended {
            socket.token.edges.end();
        }
        socket.watch.with(|watch| {
            if ready.read {
                socket.token.edges.bump(false);
                woken.extend(watch.read.take());
            }
            if ready.write {
                socket.token.edges.bump(true);
                woken.extend(watch.write.take());
            }
        });
    }

    pub(crate) fn close(&mut self) {
        let mut context = Context::from_waker(Waker::noop());
        for _ in 0..MAILBOX_MAX {
            let Poll::Ready(Some(adopt)) = self.commands.poll_recv(&mut context) else {
                break;
            };
            if let Some(socket) = adopt.socket.upgrade() {
                wake_socket(&socket);
            }
        }
        for kept in std::mem::take(&mut self.sockets).into_values() {
            if let Some(socket) = kept.upgrade() {
                wake_socket(&socket);
            }
        }
    }
}
