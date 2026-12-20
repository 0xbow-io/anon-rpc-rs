#![expect(
    clippy::disallowed_types,
    reason = "group() answers at once whether the pool is closed and names its handle, so the pool handle keeps a closed flag and a counter beside the actor"
)]

use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

pub(super) struct Flags {
    closed: AtomicBool,
    next_handle: AtomicU64,
}

impl Flags {
    pub(super) fn new() -> Flags {
        Flags {
            closed: AtomicBool::new(false),
            next_handle: AtomicU64::new(0),
        }
    }

    pub(super) fn close(&self) -> bool {
        !self.closed.swap(true, Ordering::AcqRel)
    }

    pub(super) fn is_closed(&self) -> bool {
        self.closed.load(Ordering::Acquire)
    }

    pub(super) fn next_handle(&self) -> u64 {
        self.next_handle.fetch_add(1, Ordering::Relaxed)
    }
}
