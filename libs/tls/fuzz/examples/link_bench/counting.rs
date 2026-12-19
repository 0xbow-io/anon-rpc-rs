use std::alloc::{GlobalAlloc, Layout, System};
#[expect(
    clippy::disallowed_types,
    reason = "a global allocator keeps its counts in statics"
)]
use std::sync::atomic::{AtomicU64, Ordering};

#[expect(
    clippy::disallowed_types,
    reason = "a global allocator keeps its counts in statics"
)]
static ALLOCATIONS: AtomicU64 = AtomicU64::new(0);
#[expect(
    clippy::disallowed_types,
    reason = "a global allocator keeps its counts in statics"
)]
static BYTES: AtomicU64 = AtomicU64::new(0);
#[expect(
    clippy::disallowed_types,
    reason = "a global allocator keeps its counts in statics"
)]
static LIVE: AtomicU64 = AtomicU64::new(0);
#[expect(
    clippy::disallowed_types,
    reason = "a global allocator keeps its counts in statics"
)]
static PEAK: AtomicU64 = AtomicU64::new(0);

pub(crate) struct Totals {
    pub(crate) allocations: u64,
    pub(crate) bytes: u64,
    pub(crate) live: u64,
    pub(crate) peak: u64,
}

pub(crate) fn totals() -> Totals {
    Totals {
        allocations: ALLOCATIONS.load(Ordering::Relaxed),
        bytes: BYTES.load(Ordering::Relaxed),
        live: LIVE.load(Ordering::Relaxed),
        peak: PEAK.load(Ordering::Relaxed),
    }
}

pub(crate) fn reset_peak() {
    PEAK.store(LIVE.load(Ordering::Relaxed), Ordering::Relaxed);
}

fn grew(by: usize) {
    let by = by as u64;
    ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
    BYTES.fetch_add(by, Ordering::Relaxed);
    let live = LIVE.fetch_add(by, Ordering::Relaxed) + by;
    PEAK.fetch_max(live, Ordering::Relaxed);
}

struct Counting;

// SAFETY: every method forwards its arguments unchanged to `System`, which upholds
// `GlobalAlloc`'s contract; the counters only count.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        grew(layout.size());
        // SAFETY: the caller's contract for `alloc` is `System`'s.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        LIVE.fetch_sub(layout.size() as u64, Ordering::Relaxed);
        // SAFETY: `ptr` came from `alloc` or `realloc` above, so from `System`, with `layout`.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        LIVE.fetch_sub(layout.size() as u64, Ordering::Relaxed);
        grew(new_size);
        // SAFETY: `ptr` came from `System` with `layout`, and the caller's contract is
        // `System`'s.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static GLOBAL: Counting = Counting;

#[cfg(kani)]
mod proofs {
    use super::{Counting, GlobalAlloc, Layout, reset_peak, totals};

    const SIZE_MAX: usize = 16;

    fn layout() -> Layout {
        let (size, shift): (usize, u32) = (kani::any(), kani::any());
        kani::assume(size >= 1 && size <= SIZE_MAX && shift <= 4);
        Layout::from_size_align(size, 1 << shift).expect("a small layout is valid")
    }

    #[kani::proof]
    fn an_allocation_holds_its_layout_and_counts_its_size() {
        let layout = layout();
        let at: usize = kani::any();
        kani::assume(at < layout.size());
        reset_peak();
        let before = totals();
        // SAFETY: the layout's size is nonzero.
        let ptr = unsafe { Counting.alloc(layout) };
        kani::assume(!ptr.is_null());
        assert!(ptr.addr() % layout.align() == 0);
        // SAFETY: `at` is below the size allocated at `ptr`.
        let slot = unsafe { ptr.add(at) };
        // SAFETY: `slot` lies inside the live allocation.
        unsafe { slot.write(0xa5) };
        // SAFETY: `slot` lies inside the live allocation and was just written.
        assert!(unsafe { slot.read() } == 0xa5);
        // SAFETY: `ptr` came from `alloc` with `layout`.
        unsafe { Counting.dealloc(ptr, layout) };
        let after = totals();
        let size = layout.size() as u64;
        assert!(after.allocations - before.allocations == 1);
        assert!(after.bytes - before.bytes == size);
        assert!(after.peak - before.live == size && after.live == before.live);
    }

    #[kani::proof]
    #[kani::unwind(18)]
    fn a_reallocation_keeps_its_octets_and_counts_its_new_size() {
        let layout = layout();
        let (new_size, at, last): (usize, usize, usize) = (kani::any(), kani::any(), kani::any());
        kani::assume(new_size >= 1 && new_size <= SIZE_MAX);
        kani::assume(at < layout.size() && at < new_size && last < new_size);
        // SAFETY: the layout's size is nonzero.
        let ptr = unsafe { Counting.alloc(layout) };
        kani::assume(!ptr.is_null());
        let octet: u8 = kani::any();
        // SAFETY: `at` is below the size allocated at `ptr`.
        let slot = unsafe { ptr.add(at) };
        // SAFETY: `slot` lies inside the live allocation.
        unsafe { slot.write(octet) };
        reset_peak();
        let before = totals();
        // SAFETY: `ptr` came from `alloc` with `layout`, and the new size is nonzero.
        let moved = unsafe { Counting.realloc(ptr, layout, new_size) };
        let after = totals();
        let (old, new) = (layout.size() as u64, new_size as u64);
        assert!(after.allocations - before.allocations == 1);
        assert!(after.bytes - before.bytes == new);
        assert!(after.live == before.live - old + new);
        assert!(after.peak - before.live == new.saturating_sub(old));
        kani::assume(!moved.is_null());
        // SAFETY: `at` is below the new size of the allocation at `moved`.
        let kept = unsafe { moved.add(at) };
        // SAFETY: `kept` lies inside the live allocation, and `realloc` kept the common prefix.
        assert!(unsafe { kept.read() } == octet);
        // SAFETY: `last` is below the new size of the allocation at `moved`.
        let end = unsafe { moved.add(last) };
        // SAFETY: `end` lies inside the live allocation.
        unsafe { end.write(0xa5) };
        // SAFETY: the new size is nonzero and the alignment is the old, valid one.
        let grown = unsafe { Layout::from_size_align_unchecked(new_size, layout.align()) };
        // SAFETY: `moved` came from `realloc` with `grown`'s size and alignment.
        unsafe { Counting.dealloc(moved, grown) };
        kani::cover!(new_size > layout.size());
        kani::cover!(new_size < layout.size());
    }
}
