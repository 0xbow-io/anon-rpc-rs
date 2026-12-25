#![expect(
    clippy::disallowed_types,
    reason = "the runtime's handles, streams and wakers run on any thread; these counters, flags, timer claims and the ready set are the only state they share with the loop, and each is made of single words; wakers, tasks and arms cross to the loop through channels, never through shared slots"
)]
#![expect(
    clippy::disallowed_methods,
    reason = "the real seam reads the system clock, draws OS entropy and starts the loop and helper threads here, and nowhere else"
)]

use core::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};
use std::collections::VecDeque;
use std::sync::Arc;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use crate::bounds::{HELPERS_MAX, HOST_TASKS_MAX, SOCKETS_MAX, TASKS_MAX};
use crate::seam::{Bound, NetError};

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

kernel_queue! {
mod queue {
    use core::sync::atomic::{AtomicBool, AtomicU32, AtomicUsize, Ordering};

    pub(crate) struct Sequence(AtomicUsize);

    impl Sequence {
        pub(crate) fn new() -> Self {
            Self(AtomicUsize::new(0))
        }

        pub(crate) fn next(&self, skip: usize) -> usize {
            let taken = self.0.fetch_add(1, Ordering::Relaxed);
            if taken == skip {
                return self.0.fetch_add(1, Ordering::Relaxed);
            }
            taken
        }
    }

    pub(crate) struct Edges([AtomicU32; 2], AtomicBool);

    impl Edges {
        pub(crate) fn new() -> Self {
            Self([AtomicU32::new(0), AtomicU32::new(0)], AtomicBool::new(false))
        }

        fn get(&self, write: bool) -> &AtomicU32 {
            let [read_edges, write_edges] = &self.0;
            if write { write_edges } else { read_edges }
        }

        pub(crate) fn end(&self) {
            self.1.store(true, Ordering::Release);
        }

        pub(crate) fn ended(&self) -> bool {
            self.1.load(Ordering::Acquire)
        }

        pub(crate) fn seen(&self, write: bool) -> u32 {
            self.get(write).load(Ordering::Acquire)
        }

        pub(crate) fn bump(&self, write: bool) {
            self.get(write).fetch_add(1, Ordering::AcqRel);
        }
    }
}

    pub(crate) use queue::{Edges, Sequence};
}

no_kernel_queue! {
mod scan {
    use core::sync::atomic::{AtomicU8, Ordering};

    pub(crate) struct Parked(AtomicU8);

    fn bit(write: bool) -> u8 {
        if write { 2 } else { 1 }
    }

    impl Parked {
        pub(crate) fn new() -> Self {
            Self(AtomicU8::new(0))
        }

        pub(crate) fn is_set(&self, write: bool) -> bool {
            self.0.load(Ordering::SeqCst) & bit(write) != 0
        }

        pub(crate) fn set(&self, write: bool) {
            self.0.fetch_or(bit(write), Ordering::SeqCst);
        }

        pub(crate) fn clear(&self, write: bool) {
            self.0.fetch_and(!bit(write), Ordering::SeqCst);
        }
    }
}

    pub(crate) use scan::Parked;
}

pub(crate) struct Pending(AtomicU32);

impl Pending {
    pub(crate) const SPAWNS: u32 = 1;
    pub(crate) const TIMERS: u32 = 1 << 1;
    pub(crate) const MAILBOX: u32 = 1 << 2;
    pub(crate) const HELPERS: u32 = 1 << 3;

    pub(crate) fn new() -> Self {
        Self(AtomicU32::new(0))
    }

    pub(crate) fn mark(&self, bits: u32) {
        self.0.fetch_or(bits, Ordering::SeqCst);
    }

    pub(crate) fn take(&self) -> u32 {
        if self.0.load(Ordering::SeqCst) == 0 {
            return 0;
        }
        self.0.swap(0, Ordering::SeqCst)
    }
}

const READY_WORDS: usize = TASKS_MAX.div_ceil(u64::BITS) as usize;

const _: () = assert!(READY_WORDS <= u64::BITS as usize);

pub(crate) struct ReadySet {
    summary: AtomicU64,
    words: [AtomicU64; READY_WORDS],
}

impl ReadySet {
    pub(crate) fn new() -> Self {
        Self {
            summary: AtomicU64::new(0),
            words: core::array::from_fn(|_| AtomicU64::new(0)),
        }
    }

    pub(crate) fn mark(&self, slot: u32) -> bool {
        let bit = 1_u64 << (slot % u64::BITS);
        let index = slot / u64::BITS;
        let Some(word) = self.words.get(usize::try_from(index).unwrap_or(usize::MAX)) else {
            return false;
        };
        if word.fetch_or(bit, Ordering::SeqCst) & bit != 0 {
            return false;
        }
        self.summary.fetch_or(1_u64 << index, Ordering::SeqCst);
        true
    }

    pub(crate) fn drain_into(&self, slots: &mut VecDeque<u32>) {
        if self.summary.load(Ordering::SeqCst) == 0 {
            return;
        }
        let mut words = self.summary.swap(0, Ordering::SeqCst);
        // Bound: one pass per set bit of the summary, at most READY_WORDS.
        while words != 0 {
            let index = words.trailing_zeros();
            words &= words - 1;
            let Some(word) = self.words.get(usize::try_from(index).unwrap_or(usize::MAX)) else {
                continue;
            };
            let mut bits = word.swap(0, Ordering::SeqCst);
            // Bound: one pass per set bit, at most 64 a word.
            while bits != 0 {
                slots.push_back(index * u64::BITS + bits.trailing_zeros());
                bits &= bits - 1;
            }
        }
    }
}

pub(crate) struct Rounds(AtomicU32);

impl Rounds {
    pub(crate) fn new() -> Self {
        Self(AtomicU32::new(0))
    }

    pub(crate) fn read(&self) -> u32 {
        self.0.load(Ordering::Acquire)
    }

    pub(crate) fn end(&self) {
        self.0.fetch_add(1, Ordering::Release);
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
    host_tasks: Counter,
    sockets: Counter,
    helpers: Counter,
}

impl Counters {
    pub(crate) fn new() -> Self {
        Self {
            tasks: Counter::new(TASKS_MAX),
            host_tasks: Counter::new(HOST_TASKS_MAX),
            sockets: Counter::new(SOCKETS_MAX),
            helpers: Counter::new(HELPERS_MAX),
        }
    }

    pub(crate) fn get(&self, bound: Bound) -> Option<&Counter> {
        match bound {
            Bound::Tasks => Some(&self.tasks),
            Bound::HostTasks => Some(&self.host_tasks),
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

#[cfg(all(
    any(target_vendor = "apple", target_os = "linux", target_os = "android"),
    not(kani),
    not(miri)
))]
pub(crate) fn start_thread(
    name: &str,
    body: impl FnOnce() + Send + 'static,
) -> Result<(), NetError> {
    crate::sys::thread::start(name, Box::new(body)).map_err(NetError::Io)
}

#[cfg(not(all(
    any(target_vendor = "apple", target_os = "linux", target_os = "android"),
    not(kani),
    not(miri)
)))]
pub(crate) fn start_thread(
    name: &str,
    body: impl FnOnce() + Send + 'static,
) -> Result<(), NetError> {
    std::thread::Builder::new()
        .name(name.to_owned())
        .spawn(body)
        .map(drop)
        .map_err(|error| NetError::Io(error.kind()))
}
