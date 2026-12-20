use std::future::Future;
use std::pin::Pin;
use std::sync::Arc;
use std::task::{Context, Poll};

use super::shared::Pending;
use super::{Handle, TimerKey};
use crate::seam::NetError;

pub(super) struct Sleep {
    handle: Arc<Handle>,
    deadline_ms: u64,
    key: Option<TimerKey>,
}

impl Sleep {
    pub(super) fn new(handle: Arc<Handle>, deadline_ms: u64) -> Self {
        Self {
            handle,
            deadline_ms,
            key: None,
        }
    }

    fn release(&mut self) {
        if let Some(key) = self.key.take() {
            self.handle.shared.timers.release(key);
        }
    }

    fn register(&mut self, context: &Context<'_>) -> Poll<Result<(), NetError>> {
        let timers = &self.handle.shared.timers;
        if let Some(key) = self.key {
            if !timers.wait(key, context) {
                return Poll::Pending;
            }
            self.release();
            return Poll::Ready(Ok(()));
        }
        if self.handle.shared.clock.tick_ms() >= self.deadline_ms {
            return Poll::Ready(Ok(()));
        }
        match timers.claim(self.deadline_ms, context) {
            Ok(key) => self.key = Some(key),
            Err(error) => return Poll::Ready(Err(error)),
        }
        let shared = &self.handle.shared;
        shared.queued(Pending::TIMERS);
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
