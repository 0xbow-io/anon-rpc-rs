#![cfg_attr(
    not(loom),
    expect(
        clippy::disallowed_types,
        reason = "the first spawn on any thread starts the loop's OS thread: the state is one word, and the lock holds the loop's parts only until that spawn hands them to the new thread or a close drops them"
    )
)]

#[cfg(not(loom))]
use core::sync::atomic::{AtomicU8, Ordering};
#[cfg(loom)]
use loom::sync::Mutex;
#[cfg(loom)]
use loom::sync::atomic::{AtomicU8, Ordering};
#[cfg(not(loom))]
use std::sync::Mutex;
use std::sync::PoisonError;

const IDLE: u8 = 0;
const STARTED: u8 = 1;
const ENDED: u8 = 2;

pub(crate) enum Started<E> {
    Running,
    Ended,
    Refused(E),
}

pub(crate) struct Start<S> {
    state: AtomicU8,
    seat: Mutex<Option<S>>,
}

impl<S> Start<S> {
    pub(crate) fn new(seat: S) -> Self {
        Self {
            state: AtomicU8::new(IDLE),
            seat: Mutex::new(Some(seat)),
        }
    }

    pub(crate) fn is_started(&self) -> bool {
        self.state.load(Ordering::Acquire) == STARTED
    }

    pub(crate) fn ensure<E>(&self, start: impl FnOnce(S) -> Result<(), E>) -> Started<E> {
        if let Some(known) = self.known() {
            return known;
        }
        let mut seat = self.seat.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(known) = self.known() {
            return known;
        }
        let Some(parts) = seat.take() else {
            return Started::Ended;
        };
        let early = loom_canary!("start-reports-running-early");
        if early {
            self.state.store(STARTED, Ordering::Release);
            drop(seat);
        }
        let (state, outcome) = match start(parts) {
            Ok(()) => (STARTED, Started::Running),
            Err(error) if loom_canary!("start-marks-a-failure-started") => {
                (STARTED, Started::Refused(error))
            }
            Err(error) => (ENDED, Started::Refused(error)),
        };
        self.state.store(state, Ordering::Release);
        outcome
    }

    pub(crate) fn retire(&self) -> Option<S> {
        let mut seat = self.seat.lock().unwrap_or_else(PoisonError::into_inner);
        if self.state.load(Ordering::Acquire) != IDLE || loom_canary!("retire-leaves-the-seat") {
            return None;
        }
        self.state.store(ENDED, Ordering::Release);
        seat.take()
    }

    fn known<E>(&self) -> Option<Started<E>> {
        match self.state.load(Ordering::Acquire) {
            STARTED => Some(Started::Running),
            ENDED => Some(Started::Ended),
            _ => None,
        }
    }
}
