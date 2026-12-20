use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::task::{Context, Poll, Waker};

use channel::mpsc;

use super::shared::Claims;
use crate::bounds::TIMERS_MAX;
use crate::seam::{Bound, NetError};

const HEAP_SLACK: usize = 32;
pub(crate) const ARMS_MAX: u32 = TIMERS_MAX;

const _: () = assert!(ARMS_MAX > 0);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct TimerKey {
    slot: u32,
    generation: u64,
}

pub(crate) struct Arm {
    key: TimerKey,
    deadline_ms: u64,
    waker: Waker,
}

pub(crate) struct Timers {
    claims: Claims,
    arms: mpsc::Sender<Arm>,
}

pub(crate) struct Armed {
    arms: Option<mpsc::Receiver<Arm>>,
    wakers: Vec<Option<(u64, Waker)>>,
    heap: BinaryHeap<Reverse<(u64, TimerKey)>>,
}

pub(crate) enum Sent {
    Armed,
    Full,
    Closed,
}

impl Timers {
    pub(crate) fn open() -> (Timers, Armed) {
        let (arms, receiver) = mpsc::channel(ARMS_MAX);
        let timers = Timers {
            claims: Claims::new(),
            arms,
        };
        let armed = Armed {
            arms: Some(receiver),
            wakers: Vec::new(),
            heap: BinaryHeap::new(),
        };
        (timers, armed)
    }

    pub(crate) fn claim(&self) -> Result<TimerKey, NetError> {
        let (slot, generation) = self.claims.claim().ok_or(NetError::Full(Bound::Timers))?;
        Ok(TimerKey { slot, generation })
    }

    pub(crate) fn arm(&self, key: TimerKey, deadline_ms: u64, context: &Context<'_>) -> Sent {
        let mut arm = Some(Arm {
            key,
            deadline_ms,
            waker: context.waker().clone(),
        });
        let mut quiet = Context::from_waker(Waker::noop());
        match self.arms.poll_send(&mut arm, &mut quiet) {
            Poll::Ready(Ok(())) => Sent::Armed,
            Poll::Ready(Err(_)) => Sent::Closed,
            Poll::Pending => Sent::Full,
        }
    }

    pub(crate) fn release(&self, key: TimerKey) {
        self.claims.release(key.slot, key.generation);
    }

    fn live(&self, key: TimerKey) -> bool {
        self.claims.live(key.slot, key.generation)
    }
}

impl Armed {
    pub(crate) fn receive(&mut self, timers: &Timers) -> bool {
        let Some(mut arms) = self.arms.take() else {
            return false;
        };
        let mut quiet = Context::from_waker(Waker::noop());
        let mut more = true;
        // Bound: one arm a turn, at most ARMS_MAX, the queue's capacity; the rest wait for the next pass.
        for _ in 0..ARMS_MAX {
            let Poll::Ready(Some(arm)) = arms.poll_recv(&mut quiet) else {
                more = false;
                break;
            };
            self.take(timers, arm);
        }
        self.arms = Some(arms);
        more
    }

    fn take(&mut self, timers: &Timers, arm: Arm) {
        if !timers.live(arm.key) {
            return;
        }
        let Ok(index) = usize::try_from(arm.key.slot) else {
            return;
        };
        if self.wakers.len() <= index {
            self.wakers.resize_with(index + 1, || None);
        }
        let Some(kept) = self.wakers.get_mut(index) else {
            return;
        };
        let rearmed = kept
            .as_ref()
            .is_some_and(|(generation, _)| *generation == arm.key.generation);
        *kept = Some((arm.key.generation, arm.waker));
        if !rearmed {
            self.push(timers, arm.deadline_ms, arm.key);
        }
    }

    fn push(&mut self, timers: &Timers, deadline_ms: u64, key: TimerKey) {
        let max = usize::try_from(TIMERS_MAX).unwrap_or(usize::MAX);
        let live_count = usize::try_from(timers.claims.live_count()).unwrap_or(usize::MAX);
        if self.heap.len() >= max || self.heap.len() >= HEAP_SLACK.max(2 * live_count) {
            self.heap.retain(|Reverse((_, kept))| timers.live(*kept));
        }
        assert!(self.heap.len() < max, "every live timer holds a slot");
        self.heap.push(Reverse((deadline_ms, key)));
    }

    pub(crate) fn first_ms(&self) -> Option<u64> {
        self.heap
            .peek()
            .map(|Reverse((deadline_ms, _))| *deadline_ms)
    }

    pub(crate) fn fire(&mut self, timers: &Timers, now_ms: u64, wakers: &mut Vec<Waker>) {
        // Bound: one timer a turn, at most TIMERS_MAX, the heap's bound.
        for _ in 0..TIMERS_MAX {
            match self.heap.peek() {
                Some(Reverse((deadline_ms, _))) if *deadline_ms <= now_ms => {}
                _ => return,
            }
            let Some(Reverse((_, key))) = self.heap.pop() else {
                return;
            };
            let kept = usize::try_from(key.slot)
                .ok()
                .and_then(|index| self.wakers.get_mut(index));
            let Some(kept) = kept else {
                continue;
            };
            if kept
                .as_ref()
                .is_some_and(|(generation, _)| *generation == key.generation)
                && let Some((_, waker)) = kept.take()
                && timers.live(key)
            {
                wakers.push(waker);
            }
        }
    }

    pub(crate) fn drop_released(&mut self, timers: &Timers) {
        // Bound: pops each entry at most once, and TIMERS_MAX bounds the heap.
        for _ in 0..self.heap.len() {
            let Some(Reverse((_, key))) = self.heap.peek() else {
                return;
            };
            let key = *key;
            if timers.live(key) {
                return;
            }
            self.heap.pop();
            let kept = usize::try_from(key.slot)
                .ok()
                .and_then(|index| self.wakers.get_mut(index));
            if let Some(kept) = kept
                && kept
                    .as_ref()
                    .is_some_and(|(generation, _)| *generation == key.generation)
            {
                *kept = None;
            }
        }
    }

    pub(crate) fn close(&mut self, wakers: &mut Vec<Waker>) {
        if let Some(mut arms) = self.arms.take() {
            let mut quiet = Context::from_waker(Waker::noop());
            // Bound: one arm a turn, at most ARMS_MAX, the queue's capacity.
            for _ in 0..ARMS_MAX {
                let Poll::Ready(Some(arm)) = arms.poll_recv(&mut quiet) else {
                    break;
                };
                wakers.push(arm.waker);
            }
        }
        self.heap.clear();
        wakers.extend(self.wakers.drain(..).flatten().map(|(_, waker)| waker));
    }
}
