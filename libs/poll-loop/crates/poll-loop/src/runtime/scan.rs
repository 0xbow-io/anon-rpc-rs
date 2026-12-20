#[path = "scan/wake.rs"]
mod wake;

use std::collections::BTreeMap;
use std::io::ErrorKind;
use std::net::{Shutdown, SocketAddr, TcpStream};
use std::sync::Arc;
use std::sync::mpsc::{Receiver, Sender, TryRecvError, channel};
use std::task::{Context, Poll, Waker};
use std::time::Duration;

use super::shared::{Locked, Pending};
use super::stream::net_error;
use super::{Direction, Handle, MAILBOX_MAX, helpers};
use crate::bounds::{CONNECT_TIMEOUT_MS, SOCKETS_MAX};
use crate::seam::NetError;
use crate::sys;
pub(crate) use wake::WakeSignal;
use wake::{WakePair, WakeReader};

pub(crate) type Mailbox = Sender<Arc<Socket>>;

pub(crate) struct Socket {
    pub(crate) stream: TcpStream,
    raw: sys::Raw,
    pub(crate) watch: Locked<Watch>,
}

#[derive(Default)]
pub(crate) struct Watch {
    read: Option<Waker>,
    write: Option<Waker>,
    queued: bool,
}

impl Watch {
    pub(crate) fn take_all(&mut self) -> [Option<Waker>; 2] {
        [self.read.take(), self.write.take()]
    }
}

struct SocketEntry {
    socket: Arc<Socket>,
    read: bool,
    write: bool,
}

pub(crate) struct Waiter {
    reader: WakeReader,
    commands: Receiver<Arc<Socket>>,
    commands_open: bool,
    sockets: BTreeMap<sys::Raw, SocketEntry>,
    entries: Vec<sys::PollEntry>,
    keys: Vec<sys::Raw>,
}

fn bound(count: u32) -> usize {
    usize::try_from(count).unwrap_or(usize::MAX)
}

pub(crate) fn open() -> Result<(Waiter, WakeSignal, Mailbox), NetError> {
    let (reader, signal) = WakePair::open()?.split()?;
    let (mailbox, commands) = channel();
    let waiter = Waiter {
        reader,
        commands,
        commands_open: true,
        sockets: BTreeMap::new(),
        entries: Vec::new(),
        keys: Vec::new(),
    };
    Ok((waiter, signal, mailbox))
}

pub(crate) struct Watched {
    socket: Arc<Socket>,
}

fn wake_socket(socket: &Socket) {
    let wakers = socket.watch.with(Watch::take_all);
    for waker in wakers.into_iter().flatten() {
        waker.wake();
    }
}

pub(crate) async fn connect(handle: &Arc<Handle>, address: SocketAddr) -> Result<Watched, NetError> {
    let stream = helpers::run(&handle.shared, move || open_stream(address)).await?;
    let raw = sys::raw(&stream).ok_or(NetError::Io(ErrorKind::InvalidInput))?;
    let socket = Arc::new(Socket {
        stream,
        raw,
        watch: Locked::new(Watch::default()),
    });
    Ok(Watched { socket })
}

fn open_stream(address: SocketAddr) -> Result<TcpStream, NetError> {
    let timeout = Duration::from_millis(CONNECT_TIMEOUT_MS);
    let stream =
        TcpStream::connect_timeout(&address, timeout).map_err(|error| net_error(&error))?;
    stream
        .set_nonblocking(true)
        .and_then(|()| stream.set_nodelay(true))
        .map_err(|error| net_error(&error))?;
    Ok(stream)
}

pub(crate) type Seen = u32;

pub(crate) fn unchanged(_blocked: Option<Seen>, _seen: Seen) -> bool {
    false
}

impl Watched {
    pub(crate) fn stream(&self) -> &TcpStream {
        &self.socket.stream
    }

    pub(crate) fn release(&self) {
        drop(self.socket.stream.shutdown(Shutdown::Both));
    }

    #[expect(
        clippy::unused_self,
        reason = "one signature for both queues: without a kernel queue no edge is counted"
    )]
    pub(crate) fn drained_by_short_read(&self) -> bool {
        false
    }

    #[expect(
        clippy::unused_self,
        reason = "one signature for both queues: without a kernel queue no edge is counted"
    )]
    pub(crate) fn seen(&self, _direction: Direction) -> Seen {
        0
    }

    pub(crate) fn park(
        &mut self,
        handle: &Handle,
        direction: Direction,
        seen: Seen,
        context: &Context<'_>,
    ) -> Poll<Result<(), NetError>> {
        interest(handle, &self.socket, direction, seen, context)
    }
}

fn interest(
    handle: &Handle,
    socket: &Arc<Socket>,
    direction: Direction,
    _seen: Seen,
    context: &Context<'_>,
) -> Poll<Result<(), NetError>> {
    let queue = socket.watch.with(|watch| {
        let slot = match direction {
            Direction::Read => &mut watch.read,
            Direction::Write => &mut watch.write,
        };
        match slot {
            Some(kept) => kept.clone_from(context.waker()),
            None => *slot = Some(context.waker().clone()),
        }
        !std::mem::replace(&mut watch.queued, true)
    });
    if !queue {
        return Poll::Pending;
    }
    if handle.mailbox.send(Arc::clone(socket)).is_err() {
        return Poll::Ready(Err(NetError::Shutdown));
    }
    handle.shared.queued(Pending::MAILBOX);
    if handle.shared.closed.is_set() {
        return Poll::Ready(Err(NetError::Shutdown));
    }
    Poll::Pending
}

impl Waiter {
    pub(crate) fn start(self, _runtime: usize) -> Self {
        self
    }

    #[expect(
        clippy::unused_self,
        reason = "one signature for both queues: without a kernel queue no poll parks on the thread"
    )]
    pub(crate) fn enter(&self) -> bool {
        true
    }

    #[expect(
        clippy::unused_self,
        reason = "one signature for both queues: without a kernel queue no poll parks on the thread"
    )]
    pub(crate) fn leave(&self) {}

    pub(crate) fn is_open(&self) -> bool {
        self.commands_open
    }

    pub(crate) fn receive(&mut self) -> bool {
        if !self.commands_open {
            return false;
        }
        for _ in 0..MAILBOX_MAX {
            match self.commands.try_recv() {
                Ok(socket) => self.watch(socket),
                Err(TryRecvError::Empty) => return false,
                Err(TryRecvError::Disconnected) => {
                    self.commands_open = false;
                    return false;
                }
            }
        }
        true
    }

    fn watch(&mut self, socket: Arc<Socket>) {
        let wakers = socket.watch.with(|watch| {
            watch.queued = false;
            [watch.read.is_some(), watch.write.is_some()]
        });
        let [read, write] = wakers;
        if let Some(entry) = self.sockets.get_mut(&socket.raw) {
            entry.read |= read;
            entry.write |= write;
            return;
        }
        if !read && !write {
            return;
        }
        if self.sockets.len() >= bound(SOCKETS_MAX) {
            self.sockets
                .retain(|_, kept| Arc::strong_count(&kept.socket) > 1);
        }
        assert!(
            self.sockets.len() < bound(SOCKETS_MAX),
            "every live socket holds a permit"
        );
        let raw = socket.raw;
        self.sockets.insert(
            raw,
            SocketEntry {
                socket,
                read,
                write,
            },
        );
    }

    pub(crate) fn wait(&mut self, signal: &WakeSignal, timeout_ms: i32) {
        self.sockets
            .retain(|_, entry| Arc::strong_count(&entry.socket) > 1);
        self.entries.clear();
        self.keys.clear();
        self.entries
            .push(sys::PollEntry::new(self.reader.raw(), true, false));
        for (key, entry) in &self.sockets {
            if entry.read || entry.write {
                self.entries
                    .push(sys::PollEntry::new(*key, entry.read, entry.write));
                self.keys.push(*key);
            }
        }
        let polled = sys::wait(&mut self.entries, timeout_ms);
        signal.disarm();
        if !matches!(polled, Ok(1..)) {
            return;
        }
        if self
            .entries
            .first()
            .copied()
            .is_some_and(sys::PollEntry::readable)
        {
            self.reader.drain();
        }
        self.dispatch();
    }

    fn dispatch(&mut self) {
        for (entry, key) in self.entries.iter().skip(1).zip(&self.keys) {
            let Some(kept) = self.sockets.get_mut(key) else {
                continue;
            };
            let read = kept.read && entry.readable();
            let write = kept.write && entry.writable();
            if !read && !write {
                continue;
            }
            kept.read &= !read;
            kept.write &= !write;
            let wakers = kept
                .socket
                .watch
                .with(|watch| [watch.read.take_if(|_| read), watch.write.take_if(|_| write)]);
            for waker in wakers.into_iter().flatten() {
                waker.wake();
            }
        }
    }

    pub(crate) fn close(&mut self) {
        for _ in 0..MAILBOX_MAX {
            let Ok(socket) = self.commands.try_recv() else {
                break;
            };
            wake_socket(&socket);
        }
        for entry in std::mem::take(&mut self.sockets).into_values() {
            wake_socket(&entry.socket);
        }
    }
}
