use std::collections::VecDeque;
use std::panic::AssertUnwindSafe;
use std::sync::Arc;
use std::task::{Context, Poll, Wake, Waker};

use super::Spawned;
use super::readiness::WakeSignal;
use super::shared::{Permit, ReadySet};
use crate::bounds::TASKS_MAX;
use crate::seam::BoxFuture;

const ROUNDS_PER_TURN_MAX: u32 = 16;

const _: () = assert!(ROUNDS_PER_TURN_MAX > 0);

pub(super) struct Wakeup {
    ready: ReadySet,
    signal: Arc<WakeSignal>,
}

struct TaskHeader {
    slot: u32,
    wakeup: Arc<Wakeup>,
}

impl Wake for TaskHeader {
    fn wake(self: Arc<Self>) {
        self.wake_by_ref();
    }

    fn wake_by_ref(self: &Arc<Self>) {
        if self.wakeup.ready.mark(self.slot) {
            self.wakeup.signal.signal();
        }
    }
}

struct Slot {
    waker: Waker,
    running: Option<Running>,
}

struct Running {
    task: BoxFuture<()>,
    _permit: Permit,
    _host: Option<Permit>,
}

pub(super) struct Executor {
    slots: Vec<Slot>,
    free: Vec<u32>,
    live: u32,
    wakeup: Arc<Wakeup>,
    queue: VecDeque<u32>,
}

fn index(slot: u32) -> usize {
    usize::try_from(slot).unwrap_or(usize::MAX)
}

impl Executor {
    pub(super) fn new(signal: Arc<WakeSignal>) -> Self {
        Self {
            slots: Vec::new(),
            free: Vec::new(),
            live: 0,
            wakeup: Arc::new(Wakeup {
                ready: ReadySet::new(),
                signal,
            }),
            queue: VecDeque::new(),
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.live == 0
    }

    pub(super) fn has_ready(&self) -> bool {
        !self.queue.is_empty()
    }

    pub(super) fn adopt(&mut self, spawned: Spawned) {
        let slot = self.free.pop().unwrap_or_else(|| self.grow());
        let Some(place) = self.slots.get_mut(index(slot)) else {
            return;
        };
        assert!(place.running.is_none(), "a free slot is free");
        place.running = Some(Running {
            task: spawned.task,
            _permit: spawned.permit,
            _host: spawned.host,
        });
        self.live += 1;
        assert!(self.live <= TASKS_MAX);
        self.queue.push_back(slot);
    }

    fn grow(&mut self) -> u32 {
        let slot = u32::try_from(self.slots.len()).unwrap_or(u32::MAX);
        assert!(slot < TASKS_MAX, "a task permit stands for a slot");
        let header = Arc::new(TaskHeader {
            slot,
            wakeup: Arc::clone(&self.wakeup),
        });
        self.slots.push(Slot {
            waker: Waker::from(header),
            running: None,
        });
        slot
    }

    pub(super) fn collect(&mut self) {
        self.wakeup.ready.drain_into(&mut self.queue);
    }

    pub(super) fn run(&mut self) {
        for _ in 0..ROUNDS_PER_TURN_MAX {
            self.collect();
            let round = self.queue.len();
            if round == 0 {
                return;
            }
            for _ in 0..round {
                let Some(slot) = self.queue.pop_front() else {
                    break;
                };
                self.run_one(slot);
            }
        }
    }

    fn run_one(&mut self, slot: u32) {
        let Some(place) = self.slots.get_mut(index(slot)) else {
            return;
        };
        let Some(running) = place.running.as_mut() else {
            return;
        };
        let mut context = Context::from_waker(&place.waker);
        let polled = std::panic::catch_unwind(AssertUnwindSafe(|| {
            running.task.as_mut().poll(&mut context)
        }));
        if matches!(polled, Ok(Poll::Pending)) {
            return;
        }
        let finished = place.running.take();
        drop(finished);
        self.free.push(slot);
        assert!(self.live > 0, "a finished task was live");
        self.live -= 1;
    }

    pub(super) fn close(&mut self) {
        self.queue.clear();
        let slots = std::mem::take(&mut self.slots);
        drop(slots);
        self.free.clear();
        self.live = 0;
    }
}
