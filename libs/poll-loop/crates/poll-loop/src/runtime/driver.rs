use core::sync::atomic::{Ordering, fence};
use std::future::Future;
use std::io::ErrorKind;
use std::os::fd::{AsRawFd, RawFd};
use std::pin::pin;
use std::rc::Rc;
use std::sync::Arc;
use std::task::{Context, Poll, Wake, Waker};

use super::local::{self, LOOP_HOME, Local};
use super::readiness;
use super::shared::Flag;
use super::{Handle, Runtime};
use crate::SOCKETS_MAX;
use crate::seam::NetError;
use crate::sys;

const WAIT_FOREVER_MS: i32 = -1;
const EDGES_MAX: usize = 2 * SOCKETS_MAX as usize + 1;
const TURN_WAITS_MAX: usize = EDGES_MAX / sys::EVENTS_MAX + 1;

const _: () = assert!(TURN_WAITS_MAX * sys::EVENTS_MAX > EDGES_MAX);

pub struct Driver {
    local: Rc<Local>,
    _handle: Arc<Handle>,
    nudge: Arc<Nudge>,
    events: sys::Events,
    woken: Vec<Waker>,
}

struct Nudge {
    poller: Arc<sys::Poller>,
    armed: Flag,
    nudged: Flag,
}

impl Wake for Nudge {
    fn wake(self: Arc<Self>) {
        self.wake_by_ref();
    }

    fn wake_by_ref(self: &Arc<Self>) {
        self.nudged.set();
        fence(Ordering::SeqCst);
        if self.armed.take() {
            self.poller.wake().unwrap_or(());
        }
    }
}

impl Runtime {
    pub fn driver(&self) -> Result<Driver, NetError> {
        Driver::new(Arc::clone(&self.0))
    }
}

impl Driver {
    fn new(handle: Arc<Handle>) -> Result<Self, NetError> {
        if handle.shared.closed.is_set() {
            return Err(NetError::Shutdown);
        }
        let poller = Arc::new(sys::Poller::new().map_err(NetError::Io)?);
        let home = handle.shared.signal.homes.next(LOOP_HOME);
        let local = Rc::new(Local::new(readiness::runtime_of(&handle), home, Arc::clone(&poller)));
        if !local::install(&local) {
            return Err(NetError::Io(ErrorKind::AlreadyExists));
        }
        Ok(Self {
            local,
            _handle: handle,
            nudge: Arc::new(Nudge {
                poller,
                armed: Flag::new(false),
                nudged: Flag::new(false),
            }),
            events: sys::Events::new(),
            woken: Vec::new(),
        })
    }

    pub fn turn(&mut self) -> usize {
        let mut found = 0;
        // Bound: a queue holds at most EDGES_MAX edges, and each wait takes up to EVENTS_MAX.
        for _ in 0..TURN_WAITS_MAX {
            found += readiness::turn(&self.local, &mut self.events, 0, &mut self.woken, None);
            if !self.events.is_full() {
                return found;
            }
        }
        self.nudge.poller.wake().unwrap_or(());
        found
    }

    pub fn block_on<F: Future>(&mut self, future: F) -> F::Output {
        let waker = Waker::from(Arc::clone(&self.nudge));
        let mut context = Context::from_waker(&waker);
        let mut future = pin!(future);
        // Bound: ends when the future is ready; each pass first waits for an edge or a wake.
        loop {
            if let Poll::Ready(output) = future.as_mut().poll(&mut context) {
                return output;
            }
            self.nudge.armed.set();
            fence(Ordering::SeqCst);
            if self.nudge.nudged.take() {
                self.nudge.armed.clear();
                continue;
            }
            let armed = Some(&self.nudge.armed);
            readiness::turn(
                &self.local,
                &mut self.events,
                WAIT_FOREVER_MS,
                &mut self.woken,
                armed,
            );
            self.nudge.nudged.take();
        }
    }
}

impl AsRawFd for Driver {
    fn as_raw_fd(&self) -> RawFd {
        self.local.poller.raw_fd()
    }
}

impl Drop for Driver {
    fn drop(&mut self) {
        local::uninstall(&self.local);
        self.local.wake_all();
    }
}
