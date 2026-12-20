#![expect(
    clippy::disallowed_types,
    reason = "the runtime's handles, streams and wakers run on any thread; these counters, flags and the ready set are the only state they share with the loop, and each is made of single words; a waker slot is written by a handle on any thread and taken by the loop, so each socket has one lock and the timers share one, held only to swap wakers"
)]
#![expect(
    clippy::disallowed_methods,
    reason = "the real seam reads the system clock, draws OS entropy and starts the loop and helper threads here, and nowhere else"
)]

use core::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};
use std::collections::VecDeque;
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use crate::bounds::{HELPERS_MAX, SOCKETS_MAX, TASKS_MAX};
use crate::seam::{Bound, NetError};

pub(crate) struct Locked<T>(Mutex<T>);

impl<T> Locked<T> {
    pub(crate) fn new(value: T) -> Self {
        Self(Mutex::new(value))
    }

    pub(crate) fn with<R>(&self, body: impl FnOnce(&mut T) -> R) -> R {
        let mut guard = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        body(&mut guard)
    }
}

pub(crate) struct Flag(AtomicBool);

impl Flag {
    pub(crate) fn new(set: bool) -> Self {
        Self(AtomicBool::new(set))
    }

    pub(crate) fn is_set(&self) -> bool {
        self.0.load(Ordering::SeqCst)
    }

    pub(crate) fn set(&self) -> bool {
        self.0.swap(true, Ordering::SeqCst)
    }

    pub(crate) fn take(&self) -> bool {
        self.0.load(Ordering::SeqCst) && self.0.swap(false, Ordering::SeqCst)
    }

    pub(crate) fn clear(&self) {
        self.0.store(false, Ordering::SeqCst);
    }
}

const READY_WORDS: usize = TASKS_MAX.div_ceil(u64::BITS) as usize;

pub(crate) struct ReadySet([AtomicU64; READY_WORDS]);

impl ReadySet {
    pub(crate) fn new() -> Self {
        Self(core::array::from_fn(|_| AtomicU64::new(0)))
    }

    pub(crate) fn mark(&self, slot: u32) -> bool {
        let bit = 1_u64 << (slot % u64::BITS);
        let word = usize::try_from(slot / u64::BITS).unwrap_or(usize::MAX);
        let Some(word) = self.0.get(word) else {
            return false;
        };
        word.fetch_or(bit, Ordering::SeqCst) & bit == 0
    }

    pub(crate) fn drain_into(&self, slots: &mut VecDeque<u32>) {
        for (index, word) in (0_u32..).zip(&self.0) {
            let mut bits = word.swap(0, Ordering::SeqCst);
            // Bound: one pass per set bit, at most 64 a word.
            while bits != 0 {
                slots.push_back(index * u64::BITS + bits.trailing_zeros());
                bits &= bits - 1;
            }
        }
    }
}

pub(crate) struct Counter {
    live: AtomicU32,
    max: u32,
}

impl Counter {
    fn new(max: u32) -> Self {
        Self {
            live: AtomicU32::new(0),
            max,
        }
    }

    fn take(&self) -> bool {
        let before = self.live.fetch_add(1, Ordering::AcqRel);
        assert!(before < u32::MAX, "a counter never wraps");
        if before < self.max {
            return true;
        }
        self.give();
        false
    }

    fn give(&self) {
        let before = self.live.fetch_sub(1, Ordering::AcqRel);
        assert!(before > 0, "a counter gives back only what it took");
    }
}

pub(crate) struct Counters {
    tasks: Counter,
    sockets: Counter,
    helpers: Counter,
}

impl Counters {
    pub(crate) fn new() -> Self {
        Self {
            tasks: Counter::new(TASKS_MAX),
            sockets: Counter::new(SOCKETS_MAX),
            helpers: Counter::new(HELPERS_MAX),
        }
    }

    pub(crate) fn get(&self, bound: Bound) -> Option<&Counter> {
        match bound {
            Bound::Tasks => Some(&self.tasks),
            Bound::Sockets => Some(&self.sockets),
            Bound::Helpers => Some(&self.helpers),
            Bound::Timers | Bound::Addresses | Bound::StoredBytes => None,
        }
    }
}

pub(crate) struct Permit {
    counters: Arc<Counters>,
    bound: Bound,
}

impl Permit {
    pub(crate) fn take(counters: &Arc<Counters>, bound: Bound) -> Result<Self, NetError> {
        let counter = counters.get(bound);
        assert!(counter.is_some(), "a permit counts a counted bound");
        if !counter.is_some_and(Counter::take) {
            return Err(NetError::Full(bound));
        }
        Ok(Self {
            counters: Arc::clone(counters),
            bound,
        })
    }
}

impl Drop for Permit {
    fn drop(&mut self) {
        if let Some(counter) = self.counters.get(self.bound) {
            counter.give();
        }
    }
}

pub(crate) struct Clock {
    start: Instant,
    seen_ms: AtomicU64,
}

impl Clock {
    pub(crate) fn start() -> Self {
        Self {
            start: Instant::now(),
            seen_ms: AtomicU64::new(0),
        }
    }

    pub(crate) fn now_ms(&self) -> u64 {
        u64::try_from(self.start.elapsed().as_millis()).unwrap_or(u64::MAX)
    }

    pub(crate) fn tick_ms(&self) -> u64 {
        let now_ms = self.now_ms();
        self.seen_ms.fetch_max(now_ms, Ordering::AcqRel);
        now_ms
    }

    pub(crate) fn seen_ms(&self) -> u64 {
        self.seen_ms.load(Ordering::Acquire)
    }
}

pub(crate) fn unix_time_s() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |since| since.as_secs())
}

pub(crate) fn fill_entropy(out: &mut [u8]) -> Result<(), NetError> {
    os_entropy::fill_entropy(out).map_err(|_| NetError::Io(std::io::ErrorKind::Other))
}

pub(crate) fn start_thread(
    name: String,
    body: impl FnOnce() + Send + 'static,
) -> Result<(), NetError> {
    std::thread::Builder::new()
        .name(name)
        .spawn(body)
        .map(drop)
        .map_err(|error| NetError::Io(error.kind()))
}
