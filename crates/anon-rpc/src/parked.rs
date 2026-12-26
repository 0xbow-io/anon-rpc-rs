#![expect(
    clippy::disallowed_types,
    reason = "a direct worker parks its actor until the first call from any host thread spawns it; hosts call through the C ABI, Node-API and Rust from threads they own, so the parked tasks wait behind a lock that the first call takes once, and a state word lets every later call skip it"
)]

use std::sync::{
    Mutex, PoisonError,
    atomic::{AtomicU8, Ordering},
};

use poll_loop::{BoxFuture, Net, NetError};

use crate::{Error, ErrorCode};

const RUNNING: u8 = 0;
const PARKED: u8 = 1;
const FAILED: u8 = 2;

pub(crate) struct Parked {
    state: AtomicU8,
    tasks: Mutex<Option<[BoxFuture<()>; 2]>>,
}

impl Parked {
    pub(crate) fn running() -> Parked {
        Parked {
            state: AtomicU8::new(RUNNING),
            tasks: Mutex::new(None),
        }
    }

    pub(crate) fn holding(tasks: [BoxFuture<()>; 2]) -> Parked {
        Parked {
            state: AtomicU8::new(PARKED),
            tasks: Mutex::new(Some(tasks)),
        }
    }

    pub(crate) fn start(&self, net: &dyn Net) -> Result<(), Error> {
        if self.state.load(Ordering::Acquire) == RUNNING {
            return Ok(());
        }
        if sim_canary!("worker-never-spawns-its-parked-actor") {
            return Ok(());
        }
        let mut tasks = self.tasks.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(parked) = tasks.take() {
            let spawned = parked.into_iter().try_for_each(|task| net.spawn(task));
            let state = if spawned.is_ok() { RUNNING } else { FAILED };
            self.state.store(state, Ordering::Release);
        }
        drop(tasks);
        self.failed()
    }

    pub(crate) fn failed(&self) -> Result<(), Error> {
        if self.state.load(Ordering::Acquire) == FAILED {
            return Err(start_error(&NetError::Shutdown));
        }
        Ok(())
    }

    pub(crate) fn close(&self) {
        let parked = self
            .tasks
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .take();
        if parked.is_some() {
            self.state.store(RUNNING, Ordering::Release);
        }
        drop(parked);
    }
}

pub(crate) fn start_error(error: &NetError) -> Error {
    match error {
        NetError::Io(_) | NetError::Shutdown => Error::new(
            ErrorCode::InternalError,
            "cannot start the worker's network thread",
        ),
        _ => Error::new(ErrorCode::QueueFull, "the network loop is full"),
    }
}
