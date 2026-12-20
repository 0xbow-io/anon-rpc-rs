use std::future::Future;
use std::pin::Pin;
use std::sync::Arc;
use std::task::{Context, Poll, Waker};

use super::trace::Event;
use super::{Inner, State};
use crate::bounds::TIMERS_MAX;
use crate::seam::{Bound, NetError};

pub(super) struct SimSleep {
    inner: Arc<Inner>,
    deadline_ms: u64,
    key: Option<(u64, u64)>,
}

impl SimSleep {
    pub(super) fn new(inner: Arc<Inner>, deadline_ms: u64) -> Self {
        Self {
            inner,
            deadline_ms,
            key: None,
        }
    }
}

impl Future for SimSleep {
    type Output = Result<(), NetError>;

    fn poll(self: Pin<&mut Self>, context: &mut Context<'_>) -> Poll<Self::Output> {
        let this = self.get_mut();
        let (deadline_ms, key) = (this.deadline_ms, &mut this.key);
        this.inner
            .state
            .with(|state| state.poll_sleep(deadline_ms, key, context.waker()))
    }
}

impl Drop for SimSleep {
    fn drop(&mut self) {
        if let Some(key) = self.key.take() {
            self.inner.state.with(|state| state.timers.remove(&key));
        }
    }
}

impl State {
    fn poll_sleep(
        &mut self,
        deadline_ms: u64,
        key: &mut Option<(u64, u64)>,
        waker: &Waker,
    ) -> Poll<Result<(), NetError>> {
        if self.now_ms >= deadline_ms {
            if let Some(fired) = key.take() {
                self.timers.remove(&fired);
            }
            return Poll::Ready(Ok(()));
        }
        if let Some(armed) = *key {
            self.timers.insert(armed, waker.clone());
            return Poll::Pending;
        }
        if u32::try_from(self.timers.len()).map_or(true, |count| count >= TIMERS_MAX) {
            return Poll::Ready(Err(NetError::Full(Bound::Timers)));
        }
        self.timer_seq += 1;
        let armed = (deadline_ms, self.timer_seq);
        self.timers.insert(armed, waker.clone());
        self.record(&Event::Arm { deadline_ms });
        *key = Some(armed);
        Poll::Pending
    }

    pub(super) fn next_event_ms(&self) -> Option<u64> {
        let timer = self
            .timers
            .keys()
            .next()
            .map(|&(deadline_ms, _)| deadline_ms);
        let delivery = self
            .conns
            .values()
            .filter_map(|conn| conn.next_delivery_ms(self.now_ms))
            .min();
        match (timer, delivery) {
            (Some(timer), Some(delivery)) => Some(timer.min(delivery)),
            (found, None) | (None, found) => found,
        }
    }

    pub(super) fn advance(&mut self) -> bool {
        let Some(next_ms) = self.next_event_ms() else {
            return false;
        };
        let target_ms = if super::sim_canary!(self, "clock-overshoots-a-timer") {
            self.timers
                .keys()
                .next_back()
                .map_or(next_ms, |&(last_ms, _)| last_ms.max(next_ms))
        } else {
            next_ms
        };
        let before_ms = self.now_ms;
        self.now_ms = before_ms.max(target_ms);
        self.record(&Event::Advance);
        self.fire_due();
        let now_ms = self.now_ms;
        for conn in self.conns.values_mut() {
            conn.wake_delivered(before_ms, now_ms);
        }
        true
    }

    fn fire_due(&mut self) {
        for _ in 0..TIMERS_MAX {
            let Some(entry) = self.timers.first_entry() else {
                return;
            };
            let deadline_ms = entry.key().0;
            if deadline_ms > self.now_ms {
                return;
            }
            entry.remove().wake();
            self.record(&Event::Fire { deadline_ms });
        }
    }
}
