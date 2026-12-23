use core::sync::atomic::{Ordering, fence};
use std::future::{Future, poll_fn};
use std::io::ErrorKind;
use std::net::{SocketAddr, TcpStream};
use std::pin::Pin;
use std::rc::Rc;
use std::sync::{Arc, Weak};
use std::task::{Context, Poll, Waker};

use channel::mpsc;

use super::local::{self, LOOP_HOME, Local};
use super::shared::{Edges, Flag, Pending, Sequence};
use super::sleep::Sleep;
use super::stream::net_error;
use super::{Direction, Handle, MAILBOX_MAX};
use crate::bounds::CONNECT_TIMEOUT_MS;
use crate::seam::NetError;
use crate::sys::{self, Writes};

pub(crate) struct Socket {
    stream: TcpStream,
    raw: sys::Raw,
    id: usize,
    edges: Edges,
}

impl Socket {
    pub(crate) fn edges(&self) -> &Edges {
        &self.edges
    }
}

pub(crate) enum Command {
    Adopt {
        id: usize,
        socket: Weak<Socket>,
    },
    Park {
        id: usize,
        write: bool,
        seen: u32,
        waker: Waker,
    },
    Forget {
        id: usize,
    },
}

pub(crate) type Mailbox = mpsc::Sender<Command>;

pub(crate) struct WakeSignal {
    pub(crate) poller: Arc<sys::Poller>,
    armed: Flag,
    tokens: Sequence,
    pub(crate) homes: Sequence,
}

pub(crate) struct Waiter {
    commands: mpsc::Receiver<Command>,
    commands_open: bool,
    local: Rc<Local>,
    events: sys::Events,
    woken: Vec<Waker>,
}

struct Home {
    id: usize,
    poller: Arc<sys::Poller>,
    writes: Writes,
}

pub(crate) struct Watched {
    socket: Arc<Socket>,
    home: Option<Home>,
    writes: Writes,
}

fn is_write(direction: Direction) -> bool {
    matches!(direction, Direction::Write)
}

pub(crate) struct Seed {
    commands: mpsc::Receiver<Command>,
    poller: Arc<sys::Poller>,
}

impl Seed {
    pub(crate) fn start(self, runtime: usize) -> Waiter {
        Waiter {
            commands: self.commands,
            commands_open: true,
            local: Rc::new(Local::new(runtime, LOOP_HOME, self.poller)),
            events: sys::Events::new(),
            woken: Vec::new(),
        }
    }
}

pub(crate) fn open() -> Result<(Seed, WakeSignal, Mailbox), NetError> {
    let poller = Arc::new(sys::Poller::new().map_err(NetError::Io)?);
    let (mailbox, commands) = mpsc::channel(MAILBOX_MAX);
    let waiter = Seed {
        commands,
        poller: Arc::clone(&poller),
    };
    let signal = WakeSignal {
        poller,
        armed: Flag::new(false),
        tokens: Sequence::new(),
        homes: Sequence::new(),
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

pub(crate) async fn connect(handle: &Arc<Handle>, address: SocketAddr) -> Result<Watched, NetError> {
    let (stream, connecting) = sys::open_stream(address).map_err(|error| net_error(&error))?;
    let raw = sys::raw(&stream).ok_or(NetError::Io(ErrorKind::InvalidInput))?;
    let socket = Arc::new(Socket {
        stream,
        raw,
        id: handle.shared.signal.tokens.next(sys::WAKE_TOKEN),
        edges: Edges::new(),
    });
    let mut watched = Watched {
        socket,
        home: None,
        writes: if connecting {
            Writes::Once
        } else {
            Writes::Unwatched
        },
    };
    poll_fn(|context| watched.settle(handle, context)).await?;
    if connecting {
        established(handle, &mut watched).await?;
        watched.writes = Writes::Unwatched;
        if let Some(home) = watched.home.as_mut() {
            home.writes = Writes::Unwatched;
        }
    }
    watched
        .socket
        .stream
        .set_nodelay(true)
        .map_err(|error| net_error(&error))?;
    Ok(watched)
}

async fn established(handle: &Arc<Handle>, watched: &mut Watched) -> Result<(), NetError> {
    let deadline_ms = handle.shared.clock.now_ms().saturating_add(CONNECT_TIMEOUT_MS);
    let mut timeout = Sleep::new(Arc::clone(handle), deadline_ms);
    poll_fn(|context| {
        if let Poll::Ready(done) = watched.poll_established(handle, context) {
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

pub(crate) type Seen = u32;

pub(crate) fn runtime_of(handle: &Handle) -> usize {
    Arc::as_ptr(&handle.shared).addr()
}

fn post(handle: &Handle, command: Command, context: &Context<'_>) -> Poll<Result<(), NetError>> {
    let mut command = Some(command);
    let mut quiet = Context::from_waker(Waker::noop());
    match handle.mailbox.poll_send(&mut command, &mut quiet) {
        Poll::Ready(Ok(())) => {
            handle.shared.pending.mark(Pending::MAILBOX);
            Poll::Ready(Ok(()))
        }
        Poll::Ready(Err(_)) => Poll::Ready(Err(NetError::Shutdown)),
        Poll::Pending => {
            handle.shared.queued(Pending::MAILBOX);
            context.waker().wake_by_ref();
            Poll::Pending
        }
    }
}

pub(crate) fn unchanged(blocked: Option<Seen>, seen: Seen) -> bool {
    blocked == Some(seen)
}

impl Watched {
    pub(crate) fn stream(&self) -> &TcpStream {
        &self.socket.stream
    }

    pub(crate) fn seen(&self, direction: Direction) -> Seen {
        self.socket.edges.seen(is_write(direction))
    }

    pub(crate) fn drained_by_short_read(&self) -> bool {
        !self.socket.edges.ended()
    }

    pub(crate) fn release(&self, handle: &Handle) {
        let Some(home) = self.home.as_ref() else {
            return;
        };
        if local::forget(&home.poller, self.socket.id) || home.id != LOOP_HOME {
            return;
        }
        let mut forget = Some(Command::Forget { id: self.socket.id });
        let mut quiet = Context::from_waker(Waker::noop());
        if let Poll::Ready(Ok(())) = handle.mailbox.poll_send(&mut forget, &mut quiet) {
            handle.shared.pending.mark(Pending::MAILBOX);
        }
    }

    fn poll_established(
        &mut self,
        handle: &Handle,
        context: &Context<'_>,
    ) -> Poll<Result<(), NetError>> {
        let seen = self.seen(Direction::Write);
        if seen == 0 {
            match self.park(handle, Direction::Write, seen, context) {
                Poll::Pending => return Poll::Pending,
                Poll::Ready(Err(error)) => return Poll::Ready(Err(error)),
                Poll::Ready(Ok(())) => {}
            }
        }
        match self.socket.stream.take_error() {
            Ok(None) => Poll::Ready(Ok(())),
            Ok(Some(error)) | Err(error) => Poll::Ready(Err(net_error(&error))),
        }
    }

    fn settle(&mut self, handle: &Handle, context: &Context<'_>) -> Poll<Result<Option<Rc<Local>>, NetError>> {
        let local = local::current(runtime_of(handle));
        let target = local.as_ref().map_or(LOOP_HOME, |kept| kept.home);
        let wanted = self.writes;
        if let Some(home) = self.home.as_mut().filter(|home| home.id == target) {
            if home.writes == Writes::Unwatched && wanted == Writes::Watched {
                home.poller
                    .watch_writes(self.socket.raw, self.socket.id)
                    .map_err(NetError::Io)?;
                home.writes = Writes::Watched;
            }
            return Poll::Ready(Ok(local));
        }
        let socket = Arc::downgrade(&self.socket);
        let poller = if let Some(kept) = &local {
            kept.adopt(self.socket.id, socket);
            Arc::clone(&kept.poller)
        } else {
            let adopt = Command::Adopt {
                id: self.socket.id,
                socket,
            };
            match post(handle, adopt, context) {
                Poll::Ready(Ok(())) => {}
                Poll::Ready(Err(error)) => return Poll::Ready(Err(error)),
                Poll::Pending => return Poll::Pending,
            }
            Arc::clone(&handle.shared.signal.poller)
        };
        if let Some(old) = self.home.take() {
            old.poller.deregister(self.socket.raw, self.socket.id, old.writes);
        }
        poller
            .register(self.socket.raw, self.socket.id, wanted)
            .map_err(NetError::Io)?;
        self.home = Some(Home {
            id: target,
            poller,
            writes: wanted,
        });
        Poll::Ready(Ok(local))
    }

    pub(crate) fn park(
        &mut self,
        handle: &Handle,
        direction: Direction,
        seen: Seen,
        context: &Context<'_>,
    ) -> Poll<Result<(), NetError>> {
        if handle.shared.closed.is_set() {
            return Poll::Ready(Err(NetError::Shutdown));
        }
        if context.waker().will_wake(Waker::noop()) {
            return Poll::Pending;
        }
        let write = is_write(direction);
        if write && self.writes == Writes::Unwatched {
            self.writes = Writes::Watched;
        }
        let local = match self.settle(handle, context) {
            Poll::Ready(Ok(local)) => local,
            Poll::Ready(Err(error)) => return Poll::Ready(Err(error)),
            Poll::Pending => return Poll::Pending,
        };
        if let Some(local) = local {
            if !local.park(self.socket.id, write, context.waker()) {
                return Poll::Ready(Ok(()));
            }
            return Poll::Pending;
        }
        self.park_on_loop(handle, write, seen, context)
    }

    fn park_on_loop(
        &self,
        handle: &Handle,
        write: bool,
        seen: Seen,
        context: &Context<'_>,
    ) -> Poll<Result<(), NetError>> {
        let park = Command::Park {
            id: self.socket.id,
            write,
            seen,
            waker: context.waker().clone(),
        };
        match post(handle, park, context) {
            Poll::Ready(Ok(())) => {}
            Poll::Ready(Err(error)) => return Poll::Ready(Err(error)),
            Poll::Pending => return Poll::Pending,
        }
        if self.socket.edges.seen(write) != seen {
            return Poll::Ready(Ok(()));
        }
        if handle.shared.closed.is_set() {
            return Poll::Ready(Err(NetError::Shutdown));
        }
        Poll::Pending
    }
}

impl Waiter {
    pub(crate) fn is_open(&self) -> bool {
        self.commands_open
    }

    pub(crate) fn enter(&self) -> bool {
        local::install(&self.local)
    }

    pub(crate) fn leave(&self) {
        local::uninstall(&self.local);
    }

    pub(crate) fn receive(&mut self) -> bool {
        if !self.commands_open {
            return false;
        }
        let mut context = Context::from_waker(Waker::noop());
        for _ in 0..MAILBOX_MAX {
            match self.commands.poll_recv(&mut context) {
                Poll::Ready(Some(command)) => self.command(command),
                Poll::Ready(None) => {
                    self.commands_open = false;
                    return false;
                }
                Poll::Pending => return false,
            }
        }
        true
    }

    fn command(&mut self, command: Command) {
        match command {
            Command::Adopt { id, socket } => self.local.adopt(id, socket),
            Command::Forget { id } => self.local.remove(id),
            Command::Park {
                id,
                write,
                seen,
                waker,
            } => {
                if let Some(waker) = self.local.park_seen(id, write, seen, waker) {
                    waker.wake();
                }
            }
        }
    }

    pub(crate) fn wait(&mut self, signal: &WakeSignal, timeout_ms: i32) {
        let polled = signal.poller.wait(&mut self.events, timeout_ms);
        signal.disarm();
        if polled.is_err() {
            return;
        }
        for index in 0..self.events.len() {
            let Some(ready) = self.events.get(index).filter(|ready| !ready.wake) else {
                continue;
            };
            if !self.local.dispatch(ready, &mut self.woken) {
                self.receive();
                self.local.dispatch(ready, &mut self.woken);
            }
        }
        for waker in self.woken.drain(..) {
            waker.wake();
        }
    }

    pub(crate) fn close(&mut self) {
        let mut context = Context::from_waker(Waker::noop());
        for _ in 0..MAILBOX_MAX {
            let Poll::Ready(Some(command)) = self.commands.poll_recv(&mut context) else {
                break;
            };
            if let Command::Park { waker, .. } = command {
                waker.wake();
            }
        }
        self.local.wake_all();
    }
}

pub(crate) fn turn(
    local: &Local,
    events: &mut sys::Events,
    timeout_ms: i32,
    woken: &mut Vec<Waker>,
    armed: Option<&Flag>,
) -> usize {
    let polled = local.poller.wait(events, timeout_ms);
    if let Some(armed) = armed {
        armed.clear();
    }
    if polled.is_err() {
        return 0;
    }
    let mut found = 0;
    for index in 0..events.len() {
        let Some(ready) = events.get(index).filter(|ready| !ready.wake) else {
            continue;
        };
        found += usize::from(local.dispatch(ready, woken));
    }
    for waker in woken.drain(..) {
        waker.wake();
    }
    found
}
