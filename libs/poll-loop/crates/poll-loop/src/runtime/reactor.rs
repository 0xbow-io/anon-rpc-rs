use std::sync::Arc;
use std::task::{Context, Poll, Waker};

use super::executor::Executor;
use super::readiness::Waiter;
use super::shared::Pending;
use super::{Loose, Shared};
use crate::bounds::{HELPER_WAITERS_MAX, TASKS_MAX};

const WAIT_FOREVER: i32 = -1;
pub(crate) const BUSY_TURNS_MAX: u32 = 16;

pub(super) struct Reactor {
    shared: Arc<Shared>,
    waiter: Waiter,
    executor: Executor,
    loose: Option<Loose>,
    due: Vec<Waker>,
    busy_turns: u32,
}

impl Reactor {
    pub(super) fn new(shared: Arc<Shared>, waiter: Waiter, loose: Loose) -> Self {
        let executor = Executor::new(Arc::clone(&shared.signal));
        Self {
            shared,
            waiter,
            executor,
            loose: Some(loose),
            due: Vec::new(),
            busy_turns: 0,
        }
    }

    pub(super) fn run(mut self) {
        let entered = self.waiter.enter();
        assert!(entered, "the loop thread runs one loop");
        self.turns();
        self.release_loose();
        self.waiter.leave();
    }

    fn turns(&mut self) {
        // Bound: ends on shutdown or once no handle, stream, timer or task is left; a busy loop polls every BUSY_TURNS_MAX turns.
        loop {
            if self.shared.closed.is_set() {
                self.close();
                return;
            }
            let signal = &self.shared.signal;
            signal.arm();
            let more = self.gather();
            if self.finished() {
                return;
            }
            if more || self.shared.closed.is_set() {
                self.shared.signal.disarm();
                if self.busy_turns < BUSY_TURNS_MAX {
                    self.busy_turns += 1;
                } else {
                    self.waiter.wait(&self.shared.signal, 0);
                    self.busy_turns = 0;
                }
            } else {
                if let Some(loose) = self.loose.as_mut() {
                    loose.armed.drop_released(&self.shared.timers);
                }
                let timeout_ms = self.timeout_ms();
                self.waiter.wait(&self.shared.signal, timeout_ms);
                self.busy_turns = 0;
            }
            self.fire_timers();
            self.executor.run();
            if super::turn::next() {
                self.busy_turns = BUSY_TURNS_MAX;
            }
        }
    }

    fn finished(&self) -> bool {
        let released = self.shared.released.is_set() || !self.waiter.is_open();
        released && self.executor.is_empty()
    }

    fn gather(&mut self) -> bool {
        let pending = self.shared.pending.take();
        let mut more = false;
        if pending & Pending::TIMERS != 0 && self.receive_arms() {
            self.shared.pending.mark(Pending::TIMERS);
            more = true;
        }
        if pending & Pending::HELPERS != 0 {
            self.wake_helper_waiters();
        }
        if pending & Pending::MAILBOX != 0 && self.waiter.receive() {
            self.shared.pending.mark(Pending::MAILBOX);
            more = true;
        }
        if pending & Pending::SPAWNS != 0 {
            self.adopt();
        }
        self.executor.collect();
        more || self.executor.has_ready()
    }

    fn receive_arms(&mut self) -> bool {
        let Some(loose) = self.loose.as_mut() else {
            return false;
        };
        loose.armed.receive(&self.shared.timers)
    }

    fn wake_helper_waiters(&mut self) {
        let Some(loose) = self.loose.as_mut() else {
            return;
        };
        let mut quiet = Context::from_waker(Waker::noop());
        // Bound: one waker a turn, at most HELPER_WAITERS_MAX, the queue's capacity.
        for _ in 0..HELPER_WAITERS_MAX {
            let Poll::Ready(Some(waker)) = loose.helper_waiters.poll_recv(&mut quiet) else {
                break;
            };
            self.due.push(waker);
        }
        self.shared.helper_rounds.end();
        for waker in self.due.drain(..) {
            waker.wake();
        }
    }

    fn adopt(&mut self) {
        let Some(loose) = self.loose.as_mut() else {
            return;
        };
        let mut quiet = Context::from_waker(Waker::noop());
        // Bound: one task a turn, at most TASKS_MAX, since each queued task holds a permit.
        for _ in 0..TASKS_MAX {
            let Poll::Ready(Some(spawned)) = loose.spawns.poll_recv(&mut quiet) else {
                break;
            };
            self.executor.adopt(spawned);
        }
    }

    fn timeout_ms(&self) -> i32 {
        let first_ms = self.loose.as_ref().and_then(|loose| loose.armed.first_ms());
        let Some(deadline_ms) = first_ms else {
            return WAIT_FOREVER;
        };
        let wait_ms = deadline_ms.saturating_sub(self.shared.clock.tick_ms());
        i32::try_from(wait_ms).unwrap_or(i32::MAX)
    }

    fn fire_timers(&mut self) {
        let Some(loose) = self.loose.as_mut() else {
            return;
        };
        let Some(first_ms) = loose.armed.first_ms() else {
            return;
        };
        let now_ms = self.shared.clock.tick_ms();
        if first_ms > now_ms {
            return;
        }
        loose.armed.fire(&self.shared.timers, now_ms, &mut self.due);
        for waker in self.due.drain(..) {
            waker.wake();
        }
    }

    fn release_loose(&mut self) {
        self.wake_helper_waiters();
        let Some(mut loose) = self.loose.take() else {
            return;
        };
        loose.armed.close(&mut self.due);
        drop(loose);
        for waker in self.due.drain(..) {
            waker.wake();
        }
    }

    fn close(&mut self) {
        self.waiter.close();
        self.release_loose();
        self.executor.close();
    }
}
