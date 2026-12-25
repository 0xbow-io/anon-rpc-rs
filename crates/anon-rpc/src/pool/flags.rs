#![expect(
    clippy::disallowed_types,
    reason = "group() answers at once whether the pool is closed, so the pool handle keeps a closed flag beside the actor; a handle keeps the group it is bound to, and a call's guards count its end, and a group's close is noted, where no full queue can drop it"
)]

use std::sync::{
    Arc, Mutex, PoisonError,
    atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering},
};

pub(super) struct Flags {
    closed: AtomicBool,
}

impl Flags {
    pub(super) fn new() -> Flags {
        Flags {
            closed: AtomicBool::new(false),
        }
    }

    pub(super) fn close(&self) -> bool {
        !self.closed.swap(true, Ordering::AcqRel)
    }

    pub(super) fn is_closed(&self) -> bool {
        self.closed.load(Ordering::Acquire)
    }
}

const UNBOUND: u64 = 0;

pub(crate) struct Binding {
    bound: AtomicU64,
    closed: AtomicBool,
}

impl Binding {
    pub(super) fn new() -> Binding {
        Binding {
            bound: AtomicU64::new(UNBOUND),
            closed: AtomicBool::new(false),
        }
    }

    pub(super) fn close(&self) -> bool {
        !self.closed.swap(true, Ordering::AcqRel)
    }

    pub(super) fn group(&self) -> Option<u64> {
        let group = self.bound.load(Ordering::Relaxed);
        (group != UNBOUND).then_some(group)
    }

    pub(super) fn bind(&self, group: u64) {
        assert!(group != UNBOUND && self.group().is_none());
        self.bound.store(group, Ordering::Relaxed);
    }
}

#[derive(Clone, Copy)]
pub(super) enum End {
    Busy,
    Answered,
    Reading,
}

#[derive(Clone, Copy, Default)]
pub(super) struct Ended {
    pub(super) busy: u32,
    pub(super) answered: u32,
    pub(super) reading: u32,
}

impl Ended {
    pub(super) fn is_empty(self) -> bool {
        self.busy == 0 && self.answered == 0 && self.reading == 0
    }
}

pub(crate) struct Tally {
    busy: AtomicU32,
    answered: AtomicU32,
    reading: AtomicU32,
}

impl Tally {
    pub(super) fn new() -> Tally {
        Tally {
            busy: AtomicU32::new(0),
            answered: AtomicU32::new(0),
            reading: AtomicU32::new(0),
        }
    }

    pub(super) fn add(&self, end: End) {
        let counter = match end {
            End::Busy => &self.busy,
            End::Answered => &self.answered,
            End::Reading => &self.reading,
        };
        counter.fetch_add(1, Ordering::AcqRel);
    }

    pub(super) fn take(&self) -> Ended {
        let reading = self.reading.swap(0, Ordering::AcqRel);
        let answered = self.answered.swap(0, Ordering::AcqRel);
        let busy = self.busy.swap(0, Ordering::AcqRel);
        Ended {
            busy,
            answered,
            reading,
        }
    }
}

pub(crate) struct Closing {
    any: AtomicBool,
    // Bound: one entry per group handle, which notes its close once.
    groups: Mutex<Vec<(String, Arc<Binding>)>>,
}

impl Closing {
    pub(super) fn new() -> Closing {
        Closing {
            any: AtomicBool::new(false),
            groups: Mutex::new(Vec::new()),
        }
    }

    pub(super) fn note(&self, key: &str, binding: &Arc<Binding>) {
        self.groups
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .push((key.to_owned(), binding.clone()));
        self.any.store(true, Ordering::Release);
    }

    pub(super) fn take(&self) -> Vec<(String, Arc<Binding>)> {
        if !self.any.load(Ordering::Acquire) {
            return Vec::new();
        }
        self.any.store(false, Ordering::Release);
        std::mem::take(&mut *self.groups.lock().unwrap_or_else(PoisonError::into_inner))
    }
}

pub(crate) struct Dirty(AtomicBool);

impl Dirty {
    pub(super) fn new() -> Dirty {
        Dirty(AtomicBool::new(false))
    }

    pub(super) fn raise(&self) -> bool {
        !self.0.swap(true, Ordering::AcqRel)
    }

    pub(super) fn clear(&self) {
        self.0.swap(false, Ordering::AcqRel);
    }
}
