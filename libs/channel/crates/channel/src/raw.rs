use std::marker::PhantomData;
use std::mem::MaybeUninit;
use std::panic::RefUnwindSafe;
use std::ptr;
use std::task::{Poll, Waker};

#[cfg(loom)]
use loom::cell::UnsafeCell;
#[cfg(loom)]
pub(crate) use loom::sync::Arc;
#[cfg(loom)]
use loom::sync::atomic::{AtomicBool, AtomicPtr, AtomicU8, AtomicU32, AtomicUsize, Ordering};
#[cfg(not(loom))]
pub(crate) use std::sync::Arc;
#[cfg(not(loom))]
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicU8, AtomicU32, AtomicUsize, Ordering};

#[cfg(kani)]
mod proofs;

#[cfg(not(any(kani, loom)))]
const TRIES_MAX: u32 = 64;
#[cfg(any(kani, loom))]
const TRIES_MAX: u32 = 2;

const QUEUE_CAPACITY_MAX: u32 = 1 << 30;
const BLOCK_SLOTS_MAX: u32 = u32::BITS;
const SPARES_MAX: usize = 2;
const DRAINS_OPEN: u32 = 1 << 31;
const DRAIN_PASSES_MAX: u32 = 1 << 16;

const _: () = assert!(BLOCK_SLOTS_MAX.is_power_of_two());
const _: () = assert!(QUEUE_CAPACITY_MAX < DRAINS_OPEN);

#[cfg(not(loom))]
struct UnsafeCell<T>(std::cell::UnsafeCell<T>);

#[cfg(not(loom))]
impl<T> UnsafeCell<T> {
    const fn new(value: T) -> Self {
        Self(std::cell::UnsafeCell::new(value))
    }

    fn with<R>(&self, read: impl FnOnce(*const T) -> R) -> R {
        read(self.0.get())
    }

    fn with_mut<R>(&self, write: impl FnOnce(*mut T) -> R) -> R {
        write(self.0.get())
    }
}

#[cfg(not(loom))]
fn pause() {
    std::hint::spin_loop();
}

#[cfg(loom)]
fn pause() {
    loom::thread::yield_now();
}

pub(crate) fn same(kept: &Waker, waker: &Waker) -> bool {
    kept.will_wake(waker) || (kept.data() == waker.data() && kept.vtable() == waker.vtable())
}

pub(crate) struct Flags(AtomicU8);

impl Flags {
    pub(crate) fn new() -> Self {
        Self(AtomicU8::new(0))
    }

    pub(crate) fn read(&self) -> u8 {
        self.0.load(Ordering::Acquire)
    }

    pub(crate) fn raise(&self, bits: u8) -> u8 {
        self.0.fetch_or(bits, Ordering::AcqRel)
    }

    pub(crate) fn lower(&self, bits: u8) -> u8 {
        self.0.fetch_and(!bits, Ordering::AcqRel)
    }
}

pub(crate) struct Tally(AtomicU32);

impl Tally {
    pub(crate) fn new(count: u32) -> Self {
        Self(AtomicU32::new(count))
    }

    pub(crate) fn read(&self) -> u32 {
        self.0.load(Ordering::Acquire)
    }

    pub(crate) fn add(&self, count: u32) -> u32 {
        let prior = self.0.fetch_add(count, Ordering::AcqRel);
        assert!(
            prior.checked_add(count).is_some(),
            "a tally stays below 2^32"
        );
        prior
    }

    pub(crate) fn take(&self, count: u32) -> u32 {
        let prior = self.0.fetch_sub(count, Ordering::AcqRel);
        assert!(prior >= count, "a tally takes back only what it added");
        prior
    }
}

const WAITING: u8 = 0;
const REGISTERING: u8 = 1;
const WAKING: u8 = 1 << 1;

pub(crate) struct AtomicWaker {
    state: AtomicU8,
    waker: UnsafeCell<Option<Waker>>,
}

// SAFETY: the waker cell is reached only by a thread that moved `state` out of WAITING, a register
// into REGISTERING or a take into WAKING, and that thread alone touches the cell until it moves
// `state` back. A `Waker` is `Send` and `Sync`.
unsafe impl Sync for AtomicWaker {}

impl RefUnwindSafe for AtomicWaker {}

impl AtomicWaker {
    pub(crate) fn new() -> Self {
        Self {
            state: AtomicU8::new(WAITING),
            waker: UnsafeCell::new(None),
        }
    }

    pub(crate) fn register(&self, waker: &Waker) {
        let held =
            self.state
                .compare_exchange(WAITING, REGISTERING, Ordering::Acquire, Ordering::Acquire);
        if held.is_ok() {
            self.hold(waker);
        } else {
            waker.wake_by_ref();
            pause();
        }
    }

    fn hold(&self, waker: &Waker) {
        let kept = self.waker.with(|cell| {
            // SAFETY: this thread moved `state` from WAITING to REGISTERING, so it alone reaches
            // the cell until it moves `state` back.
            let kept = unsafe { &*cell };
            kept.as_ref().is_some_and(|kept| same(kept, waker))
        });
        if !kept {
            let fresh = waker.clone();
            self.waker.with_mut(|cell| {
                // SAFETY: as above, this thread holds REGISTERING.
                unsafe { *cell = Some(fresh) };
            });
        }
        let settled =
            self.state
                .compare_exchange(REGISTERING, WAITING, Ordering::AcqRel, Ordering::Acquire);
        if settled.is_err() {
            let taken = self.waker.with_mut(|cell| {
                // SAFETY: a take raised WAKING while this thread held REGISTERING, saw REGISTERING
                // and left the cell alone, so this thread still alone reaches it.
                unsafe { (*cell).take() }
            });
            self.state.swap(WAITING, Ordering::AcqRel);
            if let Some(taken) = taken {
                taken.wake();
            }
        }
    }

    pub(crate) fn wake(&self) {
        if let Some(waker) = self.take() {
            waker.wake();
        }
    }

    fn take(&self) -> Option<Waker> {
        if self.state.fetch_or(WAKING, Ordering::AcqRel) != WAITING {
            return None;
        }
        let taken = self.waker.with_mut(|cell| {
            // SAFETY: this thread moved `state` from WAITING to WAKING, so it alone reaches the
            // cell until it lowers WAKING.
            unsafe { (*cell).take() }
        });
        self.state.fetch_and(!WAKING, Ordering::Release);
        taken
    }
}

const RX_TASK: u8 = 1;
const SENT: u8 = 1 << 1;
const CLOSED: u8 = 1 << 2;
const TX_TASK: u8 = 1 << 3;
const PRESENT: u8 = 1 << 4;

struct Oneshot<T> {
    state: AtomicU8,
    value: UnsafeCell<MaybeUninit<T>>,
    rx_task: UnsafeCell<Option<Waker>>,
    tx_task: UnsafeCell<Option<Waker>>,
}

// SAFETY: the value cell is written by the sender before it raises SENT and read by the receiver
// only after it sees SENT; each waker cell is written by its own side only while its TASK bit is
// down and read by the other side only after that side saw the bit up. So `&Oneshot` moves a `T`
// between threads but never shares one, which needs `T: Send` alone.
unsafe impl<T: Send> Sync for Oneshot<T> {}

impl<T> RefUnwindSafe for Oneshot<T> {}

impl<T> Drop for Oneshot<T> {
    fn drop(&mut self) {
        if self.state.load(Ordering::Acquire) & PRESENT == 0 {
            return;
        }
        self.value.with_mut(|cell| {
            // SAFETY: `&mut self` says no handle is left, so nothing else reaches the cell.
            let value = unsafe { &mut *cell };
            // SAFETY: PRESENT says the sender wrote the value and nobody took it.
            unsafe { value.assume_init_drop() };
        });
    }
}

impl<T> Oneshot<T> {
    fn wake_receiver(&self) {
        self.rx_task.with(|cell| {
            // SAFETY: the caller saw RX_TASK up as it raised SENT, and the receiver writes the
            // cell only after it lowers RX_TASK and sees SENT down, so the cell holds still.
            let kept = unsafe { &*cell };
            if let Some(waker) = kept {
                waker.wake_by_ref();
            }
        });
    }

    fn wake_sender(&self) {
        self.tx_task.with(|cell| {
            // SAFETY: the caller saw TX_TASK up as it raised CLOSED, and the sender writes the
            // cell only after it lowers TX_TASK and sees CLOSED down, so the cell holds still.
            let kept = unsafe { &*cell };
            if let Some(waker) = kept {
                waker.wake_by_ref();
            }
        });
    }
}

pub(crate) struct OneshotTx<T> {
    inner: Option<Arc<Oneshot<T>>>,
}

pub(crate) struct OneshotRx<T> {
    inner: Arc<Oneshot<T>>,
    done: bool,
}

pub(crate) fn oneshot<T>() -> (OneshotTx<T>, OneshotRx<T>) {
    let inner = Arc::new(Oneshot {
        state: AtomicU8::new(0),
        value: UnsafeCell::new(MaybeUninit::uninit()),
        rx_task: UnsafeCell::new(None),
        tx_task: UnsafeCell::new(None),
    });
    (
        OneshotTx {
            inner: Some(Arc::clone(&inner)),
        },
        OneshotRx { inner, done: false },
    )
}

impl<T> OneshotTx<T> {
    pub(crate) fn send(mut self, value: T) -> Result<(), T> {
        let Some(inner) = self.inner.take() else {
            return Err(value);
        };
        inner.value.with_mut(|cell| {
            // SAFETY: the receiver reads the cell only after it sees SENT, which this sender
            // raises below, once, because `send` takes the sender.
            unsafe { (*cell).write(value) };
        });
        let prior = inner.state.fetch_or(SENT | PRESENT, Ordering::AcqRel);
        assert!(prior & SENT == 0, "a sender finishes once");
        if prior & CLOSED != 0 {
            let back = inner.value.with_mut(|cell| {
                // SAFETY: CLOSED came before SENT, so the receiver is gone without reaching the
                // cell.
                let slot = unsafe { &mut *cell };
                // SAFETY: this sender wrote the value above and nobody read it.
                unsafe { slot.assume_init_read() }
            });
            inner.state.fetch_and(!PRESENT, Ordering::AcqRel);
            return Err(back);
        }
        if prior & RX_TASK != 0 {
            inner.wake_receiver();
        }
        Ok(())
    }

    pub(crate) fn poll_closed(&mut self, waker: &Waker) -> Poll<()> {
        let Some(inner) = &self.inner else {
            return Poll::Ready(());
        };
        let state = inner.state.load(Ordering::Acquire);
        if state & CLOSED != 0 {
            return Poll::Ready(());
        }
        if state & TX_TASK != 0 {
            let kept = inner.tx_task.with(|cell| {
                // SAFETY: TX_TASK is up, so the receiver at most reads the cell, and only this
                // sender writes it.
                let kept = unsafe { &*cell };
                kept.as_ref().is_some_and(|kept| same(kept, waker))
            });
            if kept {
                return Poll::Pending;
            }
            if inner.state.fetch_and(!TX_TASK, Ordering::AcqRel) & CLOSED != 0 {
                return Poll::Ready(());
            }
        }
        let fresh = waker.clone();
        inner.tx_task.with_mut(|cell| {
            // SAFETY: TX_TASK is down and CLOSED was down when it went down, so the receiver
            // didn't and won't read the cell until this sender raises TX_TASK again.
            unsafe { *cell = Some(fresh) };
        });
        if inner.state.fetch_or(TX_TASK, Ordering::AcqRel) & CLOSED != 0 {
            return Poll::Ready(());
        }
        Poll::Pending
    }
}

impl<T> Drop for OneshotTx<T> {
    fn drop(&mut self) {
        let Some(inner) = self.inner.take() else {
            return;
        };
        let prior = inner.state.fetch_or(SENT, Ordering::AcqRel);
        assert!(prior & SENT == 0, "a sender finishes once");
        if prior & (RX_TASK | CLOSED) == RX_TASK {
            inner.wake_receiver();
        }
    }
}

impl<T> OneshotRx<T> {
    pub(crate) fn poll(&mut self, waker: &Waker) -> Poll<Option<T>> {
        if self.done {
            return Poll::Ready(None);
        }
        let state = self.inner.state.load(Ordering::Acquire);
        if state & SENT != 0 {
            return Poll::Ready(self.take(state));
        }
        if state & RX_TASK != 0 {
            let kept = self.inner.rx_task.with(|cell| {
                // SAFETY: RX_TASK is up, so the sender at most reads the cell, and only this
                // receiver writes it.
                let kept = unsafe { &*cell };
                kept.as_ref().is_some_and(|kept| same(kept, waker))
            });
            if kept {
                return Poll::Pending;
            }
            let prior = self.inner.state.fetch_and(!RX_TASK, Ordering::AcqRel);
            if prior & SENT != 0 {
                return Poll::Ready(self.take(prior));
            }
        }
        let fresh = waker.clone();
        self.inner.rx_task.with_mut(|cell| {
            // SAFETY: RX_TASK is down and SENT was down when it went down, so the sender didn't
            // and won't read the cell until this receiver raises RX_TASK again.
            unsafe { *cell = Some(fresh) };
        });
        let prior = self.inner.state.fetch_or(RX_TASK, Ordering::AcqRel);
        if prior & SENT != 0 {
            return Poll::Ready(self.take(prior));
        }
        Poll::Pending
    }

    fn take(&mut self, state: u8) -> Option<T> {
        assert!(
            state & SENT != 0,
            "a receiver takes after the sender finished"
        );
        self.done = true;
        if state & PRESENT == 0 {
            return None;
        }
        let value = self.inner.value.with_mut(|cell| {
            // SAFETY: SENT is up, so the sender let go of the cell.
            let slot = unsafe { &mut *cell };
            // SAFETY: PRESENT says the sender wrote the value, and `done` keeps this receiver
            // from reading it twice.
            unsafe { slot.assume_init_read() }
        });
        self.inner.state.store(state & !PRESENT, Ordering::Release);
        Some(value)
    }
}

impl<T> Drop for OneshotRx<T> {
    fn drop(&mut self) {
        if self.done {
            return;
        }
        let prior = self.inner.state.fetch_or(CLOSED, Ordering::AcqRel);
        if prior & (TX_TASK | SENT) == TX_TASK {
            self.inner.wake_sender();
        }
    }
}

type Cell<T> = UnsafeCell<MaybeUninit<T>>;

struct Entry<T> {
    block: AtomicPtr<Cell<T>>,
    ready: AtomicU32,
}

impl<T> Entry<T> {
    fn new() -> Self {
        Self {
            block: AtomicPtr::new(ptr::null_mut()),
            ready: AtomicU32::new(0),
        }
    }
}

pub(crate) struct Queue<T> {
    tail: AtomicUsize,
    head: AtomicUsize,
    spares: [AtomicPtr<Cell<T>>; SPARES_MAX],
    drains: AtomicU32,
    capacity: u32,
    block_shift: u32,
    last: u32,
    entries: Box<[Entry<T>]>,
    values: PhantomData<T>,
}

pub(crate) struct Taker {
    queue: usize,
    head: usize,
}

// SAFETY: a cell is written by the one push that claimed its position and read by the one taker or
// drainer at that position after the ready bit showed the write; the ready bits order the two, and
// `head` keeps a block installed until its last cell was read. So `&Queue` moves each `T` between
// threads but never shares one, which needs `T: Send` alone.
unsafe impl<T: Send> Sync for Queue<T> {}

impl<T> RefUnwindSafe for Queue<T> {}

impl<T> Drop for Queue<T> {
    fn drop(&mut self) {
        self.drain_ready();
        let head = self.head.load(Ordering::Acquire);
        assert_eq!(
            head,
            self.tail.load(Ordering::Acquire),
            "a queue with no handle left holds only filled slots"
        );
        for entry in &self.entries {
            let block = entry.block.load(Ordering::Acquire);
            if !block.is_null() {
                self.free(block);
            }
        }
        for spare in &self.spares {
            let block = spare.load(Ordering::Acquire);
            if !block.is_null() {
                self.free(block);
            }
        }
    }
}

impl<T> Queue<T> {
    pub(crate) fn new(capacity: u32) -> (Self, Taker) {
        assert!(capacity > 0, "a queue holds at least one value");
        assert!(
            capacity <= QUEUE_CAPACITY_MAX,
            "a queue holds at most QUEUE_CAPACITY_MAX values"
        );
        let block_slots = capacity.next_power_of_two().min(BLOCK_SLOTS_MAX);
        let blocks = capacity.div_ceil(block_slots) + 1;
        assert!(
            capacity <= block_slots * (blocks - 1),
            "a claim stays a lap of the entries short of the block the taker reads"
        );
        let queue = Self {
            tail: AtomicUsize::new(0),
            head: AtomicUsize::new(0),
            spares: std::array::from_fn(|_| AtomicPtr::new(ptr::null_mut())),
            drains: AtomicU32::new(DRAINS_OPEN),
            capacity,
            block_shift: block_slots.trailing_zeros(),
            last: block_slots - 1,
            entries: (0..blocks).map(|_| Entry::new()).collect(),
            values: PhantomData,
        };
        let taker = Taker {
            queue: queue.id(),
            head: 0,
        };
        (queue, taker)
    }

    fn id(&self) -> usize {
        self.entries.as_ptr().addr()
    }

    fn block_slots(&self) -> u32 {
        self.last + 1
    }

    #[cfg_attr(
        not(test),
        expect(
            clippy::indexing_slicing,
            reason = "the index is a remainder of the entries' length"
        )
    )]
    fn entry(&self, position: usize) -> &Entry<T> {
        &self.entries[(position >> self.block_shift) % self.entries.len()]
    }

    #[expect(
        clippy::cast_possible_truncation,
        reason = "the mask keeps the offset below BLOCK_SLOTS_MAX"
    )]
    fn offset(&self, position: usize) -> u32 {
        position as u32 & self.last
    }

    pub(crate) fn has_room(&self) -> bool {
        let head = self.head.load(Ordering::Acquire);
        let tail = self.tail.load(Ordering::Acquire);
        tail.wrapping_sub(head) < self.capacity as usize
    }

    fn claim(&self) -> Option<usize> {
        let head = self.head.load(Ordering::Acquire);
        let tail = self.tail.load(Ordering::Acquire);
        let next = tail.wrapping_add(1);
        if tail.wrapping_sub(head) < self.capacity as usize
            && self
                .tail
                .compare_exchange(tail, next, Ordering::AcqRel, Ordering::Acquire)
                .is_ok()
        {
            return Some(tail);
        }
        self.claim_contended(head)
    }

    #[cold]
    fn claim_contended(&self, head: usize) -> Option<usize> {
        let capacity = self.capacity as usize;
        let mut head = head;
        for _ in 1..TRIES_MAX {
            let tail = self.tail.load(Ordering::Acquire);
            if tail.wrapping_sub(head) >= capacity {
                let now = self.head.load(Ordering::Acquire);
                if now == head {
                    return None;
                }
                head = now;
                continue;
            }
            let next = tail.wrapping_add(1);
            if self
                .tail
                .compare_exchange(tail, next, Ordering::AcqRel, Ordering::Acquire)
                .is_ok()
            {
                return Some(tail);
            }
        }
        None
    }

    pub(crate) fn push(&self, value: T) -> Result<(), T> {
        let Some(position) = self.claim() else {
            return Err(value);
        };
        let entry = self.entry(position);
        let offset = self.offset(position);
        let block = self.block_of(entry);
        // SAFETY: `offset` is below `block_slots`, the length of every block.
        let cell = unsafe { block.add(offset as usize) };
        // SAFETY: the block stays installed until the taker reads its last cell, and the taker
        // reads this cell only after the ready bit below.
        let cell = unsafe { &*cell };
        cell.with_mut(|cell| {
            // SAFETY: this push claimed `position`, so no other push writes the cell, and no taker
            // reads it until the ready bit below.
            unsafe { (*cell).write(value) };
        });
        let bit = 1 << offset;
        let prior = entry.ready.fetch_or(bit, Ordering::Release);
        assert!(prior & bit == 0, "a cell fills once a lap");
        Ok(())
    }

    fn block_of(&self, entry: &Entry<T>) -> *mut Cell<T> {
        let installed = entry.block.load(Ordering::Acquire);
        if installed.is_null() {
            return self.install(entry);
        }
        installed
    }

    #[cold]
    fn install(&self, entry: &Entry<T>) -> *mut Cell<T> {
        let spare = self
            .spares
            .iter()
            .map(|spare| spare.swap(ptr::null_mut(), Ordering::Acquire))
            .find(|block| !block.is_null());
        let fresh = spare.unwrap_or_else(|| self.allocate());
        match entry.block.compare_exchange(
            ptr::null_mut(),
            fresh,
            Ordering::AcqRel,
            Ordering::Acquire,
        ) {
            Ok(_) => fresh,
            Err(installed) => {
                self.keep(fresh);
                installed
            }
        }
    }

    fn allocate(&self) -> *mut Cell<T> {
        let block: Box<[Cell<T>]> = (0..self.block_slots())
            .map(|_| UnsafeCell::new(MaybeUninit::uninit()))
            .collect();
        Box::into_raw(block).cast::<Cell<T>>()
    }

    fn keep(&self, block: *mut Cell<T>) {
        for spare in &self.spares {
            let kept = spare.compare_exchange(
                ptr::null_mut(),
                block,
                Ordering::Release,
                Ordering::Relaxed,
            );
            if kept.is_ok() {
                return;
            }
        }
        self.free(block);
    }

    fn free(&self, block: *mut Cell<T>) {
        let cells = ptr::slice_from_raw_parts_mut(block, self.block_slots() as usize);
        // SAFETY: `block` came from `Box::into_raw` of `block_slots` cells in `allocate`, its
        // caller holds it alone, and none of its cells holds a value.
        drop(unsafe { Box::from_raw(cells) });
    }

    pub(crate) fn pop(&self, taker: &mut Taker) -> Option<T> {
        assert!(taker.queue == self.id(), "a taker pops its own open queue");
        let value = self.take_at(taker.head)?;
        taker.head = taker.head.wrapping_add(1);
        Some(value)
    }

    #[inline]
    fn take_at(&self, head: usize) -> Option<T> {
        let entry = self.entry(head);
        let offset = self.offset(head);
        let block = entry.block.load(Ordering::Acquire);
        if block.is_null() || entry.ready.load(Ordering::Acquire) & (1 << offset) == 0 {
            return None;
        }
        // SAFETY: `offset` is below `block_slots`, the length of every block.
        let cell = unsafe { block.add(offset as usize) };
        // SAFETY: only this taker or drainer retires the block, below, after this read.
        let cell = unsafe { &*cell };
        let value = cell.with_mut(|cell| {
            // SAFETY: the ready bit showed the push's write, the push let go of the cell with it,
            // and only the one taker or drainer reads the cell at `head`.
            let slot = unsafe { &mut *cell };
            // SAFETY: the ready bit says the cell holds a value, and `head` moves past it below,
            // so nothing reads it twice.
            unsafe { slot.assume_init_read() }
        });
        if offset == self.last {
            self.retire(entry, block);
        }
        self.head.store(head.wrapping_add(1), Ordering::Release);
        Some(value)
    }

    #[cold]
    fn retire(&self, entry: &Entry<T>, block: *mut Cell<T>) {
        let filled = u32::MAX >> (u32::BITS - self.block_slots());
        let ready = entry.ready.swap(0, Ordering::Relaxed);
        assert_eq!(ready, filled, "a block retires after every cell was read");
        entry.block.store(ptr::null_mut(), Ordering::Relaxed);
        self.keep(block);
    }

    pub(crate) fn close(&self, taker: &mut Taker) {
        assert!(
            taker.queue == self.id(),
            "a taker closes its own open queue"
        );
        taker.queue = 0;
        let prior = self.drains.fetch_sub(DRAINS_OPEN - 1, Ordering::AcqRel);
        assert!(prior >= DRAINS_OPEN, "a queue closes once");
        self.drain_owed(prior - (DRAINS_OPEN - 1));
    }

    pub(crate) fn drain_closed(&self) {
        let prior = self.drains.fetch_add(1, Ordering::AcqRel);
        assert!(prior < u32::MAX, "a queue's drain requests stay below 2^32");
        if prior == 0 {
            self.drain_owed(1);
        }
    }

    fn drain_owed(&self, owed: u32) {
        let mut owed = owed;
        for _ in 0..DRAIN_PASSES_MAX {
            self.drain_ready();
            let prior = self.drains.fetch_sub(owed, Ordering::AcqRel);
            assert!(prior >= owed, "a drainer settles only the requests it saw");
            if prior == owed {
                return;
            }
            owed = prior - owed;
        }
    }

    fn drain_ready(&self) {
        let mut head = self.head.load(Ordering::Acquire);
        for _ in 0..self.capacity {
            let Some(value) = self.take_at(head) else {
                return;
            };
            drop(value);
            head = head.wrapping_add(1);
        }
    }
}

pub(crate) struct WaitNode {
    next: AtomicPtr<WaitNode>,
    queued: AtomicBool,
    pub(crate) waker: AtomicWaker,
}

impl WaitNode {
    pub(crate) fn new() -> Self {
        Self {
            next: AtomicPtr::new(ptr::null_mut()),
            queued: AtomicBool::new(false),
            waker: AtomicWaker::new(),
        }
    }
}

pub(crate) struct WaitStack {
    head: AtomicPtr<WaitNode>,
}

impl Drop for WaitStack {
    fn drop(&mut self) {
        self.wake_all();
    }
}

impl WaitStack {
    pub(crate) fn new() -> Self {
        Self {
            head: AtomicPtr::new(ptr::null_mut()),
        }
    }

    pub(crate) fn push(&self, node: &Arc<WaitNode>) {
        if node.queued.swap(true, Ordering::AcqRel) {
            return;
        }
        let raw = Arc::into_raw(Arc::clone(node)).cast_mut();
        let mut head = self.head.load(Ordering::Acquire);
        // Bound: an exchange fails only when another push or a drain moved the head, so each
        // retry follows another thread's progress.
        loop {
            node.next.store(head, Ordering::Relaxed);
            match self
                .head
                .compare_exchange(head, raw, Ordering::AcqRel, Ordering::Acquire)
            {
                Ok(_) => return,
                Err(now) => head = now,
            }
        }
    }

    pub(crate) fn wake_all(&self) {
        let mut at = self.head.swap(ptr::null_mut(), Ordering::AcqRel);
        // Bound: the swap took a finite list out of the stack, each pass takes one node off it,
        // and no other thread adds to it.
        while !at.is_null() {
            // SAFETY: `at` came from `Arc::into_raw` in `push`, and the swap above took this list
            // out of the stack, so this loop alone turns each of its pointers back, once.
            let node = unsafe { Arc::from_raw(at) };
            at = node.next.load(Ordering::Acquire);
            node.queued.swap(false, Ordering::AcqRel);
            node.waker.wake();
        }
    }
}

#[cfg(not(loom))]
pub(crate) struct LazyNode(std::sync::OnceLock<Arc<WaitNode>>);

#[cfg(not(loom))]
impl LazyNode {
    pub(crate) const fn new() -> Self {
        Self(std::sync::OnceLock::new())
    }

    pub(crate) fn get(&self) -> &Arc<WaitNode> {
        self.0.get_or_init(|| Arc::new(WaitNode::new()))
    }
}

#[cfg(loom)]
pub(crate) struct LazyNode(Arc<WaitNode>);

#[cfg(loom)]
impl LazyNode {
    pub(crate) fn new() -> Self {
        Self(Arc::new(WaitNode::new()))
    }

    pub(crate) fn get(&self) -> &Arc<WaitNode> {
        &self.0
    }
}
