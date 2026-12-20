use std::future::Future;
use std::pin::Pin;
use std::sync::Arc;
use std::task::{Context, Poll, Waker};

use super::shared::Pending;
use super::timers::Sent;
use super::{Handle, TimerKey};
use crate::seam::NetError;

pub(super) struct Sleep {
    handle: Arc<Handle>,
    deadline_ms: u64,
    key: Option<TimerKey>,
    armed_with: Option<Waker>,
}

impl Sleep {
    pub(super) fn new(handle: Arc<Handle>, deadline_ms: u64) -> Self {
        Self {
            handle,
            deadline_ms,
            key: None,
            armed_with: None,
        }
    }

    fn release(&mut self) {
        self.armed_with = None;
        if let Some(key) = self.key.take() {
            self.handle.shared.timers.release(key);
        }
    }

    fn register(&mut self, context: &Context<'_>) -> Poll<Result<(), NetError>> {
        let shared = &self.handle.shared;
        let key = match self.key {
            Some(key) => key,
            None if shared.clock.tick_ms() >= self.deadline_ms => return Poll::Ready(Ok(())),
            None => match shared.timers.claim() {
                Ok(key) => *self.key.insert(key),
                Err(error) => return Poll::Ready(Err(error)),
            },
        };
        let armed = self
            .armed_with
            .as_ref()
            .is_some_and(|kept| kept.will_wake(context.waker()));
        if !armed {
            match shared.timers.arm(key, self.deadline_ms, context) {
                Sent::Armed => self.armed_with = Some(context.waker().clone()),
                Sent::Closed => return Poll::Ready(Err(NetError::Shutdown)),
                Sent::Full => {
                    shared.queued(Pending::TIMERS);
                    context.waker().wake_by_ref();
                    return Poll::Pending;
                }
            }
            shared.queued(Pending::TIMERS);
        }
        if shared.closed.is_set() {
            return Poll::Ready(Err(NetError::Shutdown));
        }
        Poll::Pending
    }
}

impl Future for Sleep {
    type Output = Result<(), NetError>;

    fn poll(self: Pin<&mut Self>, context: &mut Context<'_>) -> Poll<Self::Output> {
        let this = self.get_mut();
        if this.handle.shared.closed.is_set() {
            return Poll::Ready(Err(NetError::Shutdown));
        }
        if this.handle.shared.clock.seen_ms() >= this.deadline_ms {
            this.release();
            return Poll::Ready(Ok(()));
        }
        this.register(context)
    }
}

impl Drop for Sleep {
    fn drop(&mut self) {
        self.release();
    }
}
