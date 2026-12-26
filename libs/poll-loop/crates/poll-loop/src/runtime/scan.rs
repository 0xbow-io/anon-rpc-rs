#[path = "scan/wake.rs"]
mod wake;

use std::collections::BTreeMap;
use std::io::ErrorKind;
use std::net::{Shutdown, SocketAddr, TcpStream};
use std::sync::Arc;
use std::sync::mpsc::{Receiver, Sender, TryRecvError, channel};
use std::task::{Context, Poll, Waker};
use std::time::Duration;

use super::shared::{Parked, Pending};
use super::stream::net_error;
use super::{Direction, Handle, MAILBOX_MAX, helpers};
use crate::bounds::{CONNECT_TIMEOUT_MS, SOCKETS_MAX};
use crate::seam::NetError;
use crate::sys;
pub(crate) use wake::WakeSignal;
use wake::{WakePair, WakeReader};

pub(crate) type Mailbox = Sender<Park>;

pub(crate) struct Socket {
    pub(crate) stream: TcpStream,
    raw: sys::Raw,
    parked: Parked,
}

pub(crate) struct Park {
    socket: Arc<Socket>,
    write: bool,
    waker: Waker,
}

struct SocketEntry {
    socket: Arc<Socket>,
    wakers: [Option<Waker>; 2],
}

fn slot(write: bool) -> usize {
    usize::from(write)
}

impl SocketEntry {
    fn wake_all(&mut self) {
        for (index, waker) in self.wakers.iter_mut().enumerate() {
            self.socket.parked.clear(index == 1);
            if let Some(waker) = waker.take() {
                waker.wake();
            }
        }
    }
}

pub(crate) type Unstarted = Waiter;

pub(crate) struct Waiter {
    reader: WakeReader,
    commands: Receiver<Park>,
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
    parked_with: [Option<Waker>; 2],
}

pub(crate) async fn connect(handle: &Arc<Handle>, address: SocketAddr) -> Result<Watched, NetError> {
    let stream = helpers::run(&handle.shared, move || open_stream(address)).await?;
    let raw = sys::raw(&stream).ok_or(NetError::Io(ErrorKind::InvalidInput))?;
    let socket = Arc::new(Socket {
        stream,
        raw,
        parked: Parked::new(),
    });
    Ok(Watched {
        socket,
        parked_with: [None, None],
    })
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

    pub(crate) fn release(&self, _handle: &Handle) {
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
        _seen: Seen,
        context: &Context<'_>,
    ) -> Poll<Result<(), NetError>> {
        let write = matches!(direction, Direction::Write);
        let kept = self.parked_with.get_mut(slot(write));
        let Some(kept) = kept else {
            return Poll::Ready(Err(NetError::Shutdown));
        };
        let parked = self.socket.parked.is_set(write)
            && kept
                .as_ref()
                .is_some_and(|waker| waker.will_wake(context.waker()));
        if parked {
            return Poll::Pending;
        }
        self.socket.parked.set(write);
        let park = Park {
            socket: Arc::clone(&self.socket),
            write,
            waker: context.waker().clone(),
        };
        if handle.mailbox.send(park).is_err() {
            return Poll::Ready(Err(NetError::Shutdown));
        }
        *kept = Some(context.waker().clone());
        handle.shared.queued(Pending::MAILBOX);
        if handle.shared.closed.is_set() {
            return Poll::Ready(Err(NetError::Shutdown));
        }
        Poll::Pending
    }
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
                Ok(park) => self.watch(park),
                Err(TryRecvError::Empty) => return false,
                Err(TryRecvError::Disconnected) => {
                    self.commands_open = false;
                    return false;
                }
            }
        }
        true
    }

    fn watch(&mut self, park: Park) {
        let raw = park.socket.raw;
        if !self.sockets.contains_key(&raw) {
            if self.sockets.len() >= bound(SOCKETS_MAX) {
                self.sockets
                    .retain(|_, kept| Arc::strong_count(&kept.socket) > 1);
            }
            assert!(
                self.sockets.len() < bound(SOCKETS_MAX),
                "every live socket holds a permit"
            );
            let entry = SocketEntry {
                socket: Arc::clone(&park.socket),
                wakers: [None, None],
            };
            self.sockets.insert(raw, entry);
        }
        let kept = self
            .sockets
            .get_mut(&raw)
            .and_then(|entry| entry.wakers.get_mut(slot(park.write)));
        if let Some(kept) = kept {
            *kept = Some(park.waker);
        }
    }

    pub(crate) fn wait(&mut self, signal: &WakeSignal, timeout_ms: i32) {
        self.sockets
            .retain(|_, entry| Arc::strong_count(&entry.socket) > 1);
        self.entries.clear();
        self.keys.clear();
        self.entries
            .push(sys::PollEntry::new(self.reader.raw(), true, false));
        for (key, entry) in &self.sockets {
            let [read, write] = &entry.wakers;
            let (read, write) = (read.is_some(), write.is_some());
            if read || write {
                self.entries.push(sys::PollEntry::new(*key, read, write));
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
            let ready = [entry.readable(), entry.writable()];
            for (index, (waker, ready)) in kept.wakers.iter_mut().zip(ready).enumerate() {
                if !ready {
                    continue;
                }
                let Some(waker) = waker.take() else {
                    continue;
                };
                kept.socket.parked.clear(index == 1);
                waker.wake();
            }
        }
    }

    pub(crate) fn close(&mut self) {
        for _ in 0..MAILBOX_MAX {
            let Ok(park) = self.commands.try_recv() else {
                break;
            };
            park.socket.parked.clear(park.write);
            park.waker.wake();
        }
        for mut entry in std::mem::take(&mut self.sockets).into_values() {
            entry.wake_all();
        }
    }
}
