#![expect(
    clippy::disallowed_types,
    reason = "the seam's trait is Send + Sync, so the world sits behind a lock; it runs on the calling thread alone, so the lock is never contended"
)]

use std::sync::{Mutex, PoisonError};

pub(super) struct Locked<T>(Mutex<T>);

impl<T> Locked<T> {
    pub(super) fn new(value: T) -> Self {
        Self(Mutex::new(value))
    }

    pub(super) fn with<R>(&self, body: impl FnOnce(&mut T) -> R) -> R {
        let mut guard = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        body(&mut guard)
    }
}
