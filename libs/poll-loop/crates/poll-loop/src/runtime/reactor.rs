use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::sync::Arc;
use std::task::Waker;

use super::executor::Executor;
use super::readiness::Waiter;
use super::shared::Pending;
use super::{Shared, TimerKey};
use crate::bounds::TIMERS_MAX;

const WAIT_FOREVER: i32 = -1;
pub(crate) const BUSY_TURNS_MAX: u32 = 16;

pub(super) struct Reactor {
    shared: Arc<Shared>,
    waiter: Waiter,
    executor: Executor,
    timers: BinaryHeap<Reverse<(u64, TimerKey)>>,
    due: Vec<Waker>,
    busy_turns: u32,
}

impl Reactor {
    pub(super) fn new(shared: Arc<Shared>, waiter: Waiter) -> Self {
        let executor = Executor::new(Arc::clone(&shared.signal));
        Self {
            shared,
            waiter,
            executor,
            timers: BinaryHeap::new(),
            due: Vec::new(),
            busy_turns: 0,
        }
    }

    pub(super) fn run(mut self) {
        let entered = self.waiter.enter();
        assert!(entered, "the loop thread runs one loop");
        self.turns();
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
                let timeout_ms = self.timeout_ms();
                self.waiter.wait(&self.shared.signal, timeout_ms);
                self.busy_turns = 0;
            }
            self.fire_timers();
            self.executor.run();
        }
    }

    fn finished(&self) -> bool {
        let released = self.shared.released.is_set() || !self.waiter.is_open();
        released && self.executor.is_empty()
    }

    fn gather(&mut self) -> bool {
        let pending = self.shared.pending.take();
        let mut more = false;
        if pending & Pending::TIMERS != 0 {
            self.shared.timers.move_armed(&mut self.timers);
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

    fn adopt(&mut self) {
        let executor = &mut self.executor;
        self.shared.spawns.with(|spawns| {
            for spawned in spawns.queue.drain(..) {
                executor.adopt(spawned);
            }
        });
    }

    fn timeout_ms(&self) -> i32 {
        let Some(Reverse((deadline_ms, _))) = self.timers.peek() else {
            return WAIT_FOREVER;
        };
        let wait_ms = deadline_ms.saturating_sub(self.shared.clock.tick_ms());
        i32::try_from(wait_ms).unwrap_or(i32::MAX)
    }

    fn fire_timers(&mut self) {
        let Some(Reverse((first_ms, _))) = self.timers.peek() else {
            return;
        };
        let now_ms = self.shared.clock.tick_ms();
        if *first_ms > now_ms {
            return;
        }
        let timers = &mut self.timers;
        let due = (0..TIMERS_MAX).map_while(|_| {
            let Reverse((deadline_ms, _)) = timers.peek()?;
            if *deadline_ms > now_ms {
                return None;
            }
            timers.pop().map(|Reverse((_, key))| key)
        });
        self.shared.timers.fire(due, &mut self.due);
        for waker in self.due.drain(..) {
            waker.wake();
        }
    }

    fn close(&mut self) {
        self.waiter.close();
        super::helpers::wake_waiters(&self.shared);
        self.timers.clear();
        self.shared.timers.wake_all(&mut self.due);
        for waker in self.due.drain(..) {
            waker.wake();
        }
        self.executor.close();
        let queued = self.shared.spawns.with(|spawns| {
            spawns.sealed = true;
            std::mem::take(&mut spawns.queue)
        });
        drop(queued);
    }
}
