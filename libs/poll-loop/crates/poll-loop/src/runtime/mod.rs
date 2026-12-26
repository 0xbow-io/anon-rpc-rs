#[expect(
    unsafe_code,
    reason = "timer generations live in chunks that the first claim in each word installs; each `unsafe` block is under its SAFETY note"
)]
mod claims;
mod executor;
mod helpers;
kernel_queue! {
    mod driver;
    mod local;
    #[path = "queue.rs"]
    mod readiness;
}
no_kernel_queue! {
    mod no_driver;
    #[path = "scan.rs"]
    mod readiness;
}
mod reactor;
mod shared;
mod sleep;
mod start;
mod storage;
mod stream;
mod timers;
mod turn;

use std::fmt;
use std::net::{IpAddr, SocketAddr};
use std::path::PathBuf;
use std::sync::{Arc, Weak};
use std::task::{Context, Poll, Waker};

use crate::bounds::{HELPER_WAITERS_MAX, SOCKETS_MAX, TASKS_MAX};
use crate::seam::{Bound, BoxFuture, ByteStream, Net, NetError};
use reactor::Reactor;
use readiness::{Mailbox, Unstarted, WakeSignal};
use start::{Start, Started};
kernel_queue! {
    pub use driver::Driver;
}
pub use sleep::Sleep;
no_kernel_queue! {
    pub use no_driver::Driver;
}
use channel::mpsc;
use shared::{Clock, Counters, Flag, Pending, Permit, Rounds};
use timers::{TimerKey, Timers};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuntimeConfig {
    pub name: String,
    pub storage_dir: Option<PathBuf>,
}

#[derive(Clone)]
pub struct Runtime(Arc<Handle>);

pub(crate) struct Handle {
    shared: Arc<Shared>,
    mailbox: Mailbox,
}

pub(crate) struct Shared {
    start: Start<Seat>,
    closed: Flag,
    released: Flag,
    pending: Pending,
    counters: Arc<Counters>,
    timers: Timers,
    clock: Clock,
    signal: Arc<WakeSignal>,
    spawns: mpsc::Sender<Spawned>,
    helper_waiters: mpsc::Sender<Waker>,
    helper_rounds: Rounds,
    storage_dir: Option<PathBuf>,
    name: String,
}

pub(crate) struct Spawned {
    task: BoxFuture<()>,
    permit: Permit,
    host: Option<Permit>,
}

pub(crate) struct Seat {
    waiter: Unstarted,
    loose: Loose,
    shared: Weak<Shared>,
}

pub(crate) struct Loose {
    spawns: mpsc::Receiver<Spawned>,
    helper_waiters: mpsc::Receiver<Waker>,
    armed: timers::Armed,
}

#[derive(Clone, Copy)]
pub(crate) enum Direction {
    Read,
    Write,
}

impl Shared {
    fn queued(&self, bits: u32) {
        drop(self.demand());
        self.pending.mark(bits);
        self.signal.signal();
    }

    fn demand(&self) -> Result<(), NetError> {
        if self.start.is_started() {
            return Ok(());
        }
        match self.start.ensure(launch) {
            Started::Running => Ok(()),
            Started::Ended => Err(NetError::Shutdown),
            Started::Refused(error) => {
                self.closed.set();
                Err(error)
            }
        }
    }
}

fn launch(seat: Seat) -> Result<(), NetError> {
    let looped = seat.shared.upgrade().ok_or(NetError::Shutdown)?;
    let name = looped.name.clone();
    shared::start_thread(&name, move || {
        let runtime = Arc::as_ptr(&looped).addr();
        turn::enter(runtime);
        Reactor::new(looped, seat.waiter.start(runtime), seat.loose).run();
        turn::leave();
    })
}

impl Drop for Handle {
    fn drop(&mut self) {
        self.shared.released.set();
        self.shared.signal.signal();
    }
}

pub(crate) const MAILBOX_MAX: u32 = SOCKETS_MAX;
pub(crate) const INTERRUPTS_MAX: u32 = 64;

const _: () = assert!(MAILBOX_MAX > 0 && INTERRUPTS_MAX > 0);

impl Runtime {
    fn send_task(&self, task: BoxFuture<()>, host: Option<Permit>) -> Result<(), NetError> {
        let shared = &self.0.shared;
        if shared.closed.is_set() {
            return Err(NetError::Shutdown);
        }
        shared.demand()?;
        let permit = Permit::take(&shared.counters, Bound::Tasks)?;
        let mut spawned = Some(Spawned { task, permit, host });
        let sent = shared.spawns.try_send(&mut spawned);
        assert!(
            sent.is_ready(),
            "every queued task holds one of TASKS_MAX permits"
        );
        if !matches!(sent, Poll::Ready(Ok(()))) {
            return Err(NetError::Shutdown);
        }
        shared.queued(Pending::SPAWNS);
        Ok(())
    }

    pub fn start(config: RuntimeConfig) -> Result<Self, NetError> {
        let (waiter, signal, mailbox) = readiness::open()?;
        let (timers, armed) = Timers::open();
        let (spawns, spawned) = mpsc::channel(TASKS_MAX);
        let (helper_waiters, waiting) = mpsc::channel(HELPER_WAITERS_MAX);
        let loose = Loose {
            spawns: spawned,
            helper_waiters: waiting,
            armed,
        };
        let shared = Arc::new_cyclic(|shared| Shared {
            start: Start::new(Seat {
                waiter,
                loose,
                shared: shared.clone(),
            }),
            closed: Flag::new(false),
            released: Flag::new(false),
            pending: Pending::new(),
            counters: Arc::new(Counters::new()),
            timers,
            clock: Clock::start(),
            signal: Arc::new(signal),
            spawns,
            helper_waiters,
            helper_rounds: Rounds::new(),
            storage_dir: config.storage_dir,
            name: config.name,
        });
        Ok(Self(Arc::new(Handle { shared, mailbox })))
    }

    pub fn unboxed_sleep_until_ms(&self, deadline_ms: u64) -> Sleep {
        Sleep::new(Arc::clone(&self.0), deadline_ms)
    }

    pub fn shutdown(&self) {
        let shared = &self.0.shared;
        if !shared.closed.set() {
            drop(shared.start.retire());
            shared.signal.signal();
        }
    }
}

pub fn on_loop_thread() -> bool {
    turn::on_loop()
}

impl fmt::Debug for Runtime {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("Runtime")
            .field("name", &self.0.shared.name)
            .field("closed", &self.0.shared.closed.is_set())
            .finish_non_exhaustive()
    }
}

impl Net for Runtime {
    fn now_ms(&self) -> u64 {
        self.0.shared.clock.now_ms()
    }

    fn unix_time_s(&self) -> u64 {
        shared::unix_time_s()
    }

    fn fill_entropy(&self, out: &mut [u8]) -> Result<(), NetError> {
        shared::fill_entropy(out)
    }

    fn sleep_until_ms(&self, deadline_ms: u64) -> BoxFuture<Result<(), NetError>> {
        Box::pin(self.unboxed_sleep_until_ms(deadline_ms))
    }

    fn spawn(&self, task: BoxFuture<()>) -> Result<(), NetError> {
        self.send_task(task, None)
    }

    fn spawn_host(&self, task: BoxFuture<()>) -> Result<(), NetError> {
        let host = Permit::take(&self.0.shared.counters, Bound::HostTasks)?;
        self.send_task(task, Some(host))
    }

    fn poll_heavy(&self, cx: &mut Context<'_>) -> Poll<()> {
        turn::poll_heavy(Arc::as_ptr(&self.0.shared).addr(), cx)
    }

    fn resolve(&self, host: &str, port: u16) -> BoxFuture<Result<Vec<SocketAddr>, NetError>> {
        if let Ok(literal) = host.parse::<IpAddr>() {
            return Box::pin(core::future::ready(Ok(vec![SocketAddr::new(
                literal, port,
            )])));
        }
        let host = host.to_owned();
        let handle = Arc::clone(&self.0);
        Box::pin(async move {
            helpers::run(&handle.shared, move || helpers::resolve(&host, port)).await
        })
    }

    fn connect(&self, address: SocketAddr) -> BoxFuture<Result<Box<dyn ByteStream>, NetError>> {
        Box::pin(stream::connect(Arc::clone(&self.0), address))
    }

    fn load(&self, key: &str) -> BoxFuture<Result<Option<Vec<u8>>, NetError>> {
        Box::pin(storage::load(Arc::clone(&self.0.shared), key.to_owned()))
    }

    fn store(&self, key: &str, bytes: Vec<u8>) -> BoxFuture<Result<(), NetError>> {
        Box::pin(storage::store(
            Arc::clone(&self.0.shared),
            key.to_owned(),
            bytes,
        ))
    }
}
