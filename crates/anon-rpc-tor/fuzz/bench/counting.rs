#![expect(
    clippy::disallowed_types,
    reason = "a global allocator keeps its counts in process-wide statics"
)]
#![deny(
    unsafe_op_in_unsafe_fn,
    clippy::undocumented_unsafe_blocks,
    clippy::multiple_unsafe_ops_per_block,
    clippy::missing_safety_doc
)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicU64, Ordering};

static ALLOCATIONS: AtomicU64 = AtomicU64::new(0);
static LIVE_BYTES: AtomicU64 = AtomicU64::new(0);
static PEAK_BYTES: AtomicU64 = AtomicU64::new(0);

pub struct Counting;

fn grow(size: usize) {
    let size = size as u64;
    ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
    let live = LIVE_BYTES.fetch_add(size, Ordering::Relaxed) + size;
    PEAK_BYTES.fetch_max(live, Ordering::Relaxed);
}

fn shrink(size: usize) {
    LIVE_BYTES.fetch_sub(size as u64, Ordering::Relaxed);
}

#[expect(
    unsafe_code,
    reason = "a global allocator is an unsafe trait; each method forwards to System"
)]
// SAFETY: every method forwards its arguments unchanged to `System`, which upholds
// `GlobalAlloc`'s contract; the counters change only after `System` succeeds.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: the caller's contract for `alloc` is `System`'s.
        let ptr = unsafe { System.alloc(layout) };
        if !ptr.is_null() {
            grow(layout.size());
        }
        ptr
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: `ptr` came from `alloc` or `realloc` above, so from `System`.
        unsafe { System.dealloc(ptr, layout) };
        shrink(layout.size());
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        // SAFETY: `ptr` came from `System`, and the caller's contract is `System`'s.
        let moved = unsafe { System.realloc(ptr, layout, new_size) };
        if !moved.is_null() {
            grow(new_size);
            shrink(layout.size());
        }
        moved
    }
}

pub struct Usage {
    pub allocations: u64,
    pub peak_bytes: u64,
}

pub fn measure<T>(run: impl FnOnce() -> T) -> (T, Usage) {
    let live = LIVE_BYTES.load(Ordering::Relaxed);
    PEAK_BYTES.store(live, Ordering::Relaxed);
    let allocations = ALLOCATIONS.load(Ordering::Relaxed);
    let out = run();
    let usage = Usage {
        allocations: ALLOCATIONS.load(Ordering::Relaxed) - allocations,
        peak_bytes: PEAK_BYTES.load(Ordering::Relaxed).saturating_sub(live),
    };
    (out, usage)
}

#[cfg(kani)]
#[expect(unsafe_code, reason = "the proofs call the allocator's unsafe methods")]
mod proofs {
    use super::{Counting, GlobalAlloc, Layout, measure};

    const SIZE_MAX: usize = 16;

    fn layout() -> Layout {
        let (size, shift): (usize, u32) = (kani::any(), kani::any());
        kani::assume(size >= 1 && size <= SIZE_MAX && shift <= 4);
        Layout::from_size_align(size, 1 << shift).expect("a small layout is valid")
    }

    #[kani::proof]
    fn an_allocation_holds_its_layout_and_peaks_at_its_size() {
        let layout = layout();
        let at: usize = kani::any();
        kani::assume(at < layout.size());
        let (allocated, usage) = measure(|| {
            // SAFETY: the layout's size is nonzero.
            let ptr = unsafe { Counting.alloc(layout) };
            if ptr.is_null() {
                return false;
            }
            assert!(ptr.addr() % layout.align() == 0);
            // SAFETY: `at` is below the size allocated at `ptr`.
            let slot = unsafe { ptr.add(at) };
            // SAFETY: `slot` lies inside the live allocation.
            unsafe { slot.write(0xa5) };
            // SAFETY: `slot` lies inside the live allocation and was just written.
            assert!(unsafe { slot.read() } == 0xa5);
            // SAFETY: `ptr` came from `alloc` with `layout`.
            unsafe { Counting.dealloc(ptr, layout) };
            true
        });
        if allocated {
            assert!(usage.allocations == 1 && usage.peak_bytes == layout.size() as u64);
        }
    }

    #[kani::proof]
    #[kani::unwind(18)]
    fn a_reallocation_keeps_its_octets_and_peaks_at_its_new_size() {
        let layout = layout();
        let (new_size, at): (usize, usize) = (kani::any(), kani::any());
        kani::assume(new_size >= 1 && new_size <= SIZE_MAX);
        kani::assume(at < layout.size() && at < new_size);
        // SAFETY: the layout's size is nonzero.
        let ptr = unsafe { Counting.alloc(layout) };
        kani::assume(!ptr.is_null());
        let octet: u8 = kani::any();
        // SAFETY: `at` is below the size allocated at `ptr`.
        let slot = unsafe { ptr.add(at) };
        // SAFETY: `slot` lies inside the live allocation.
        unsafe { slot.write(octet) };
        let (moved, usage) = measure(|| {
            // SAFETY: `ptr` came from `alloc` with `layout`, and the new size is nonzero.
            unsafe { Counting.realloc(ptr, layout, new_size) }
        });
        kani::assume(!moved.is_null());
        assert!(usage.allocations == 1 && usage.peak_bytes == new_size as u64);
        // SAFETY: `at` is below the new size of the allocation at `moved`.
        let kept = unsafe { moved.add(at) };
        // SAFETY: `kept` lies inside the live allocation, and `realloc` kept the common prefix.
        assert!(unsafe { kept.read() } == octet);
        // SAFETY: the new size is nonzero and the alignment is the old, valid one.
        let grown = unsafe { Layout::from_size_align_unchecked(new_size, layout.align()) };
        // SAFETY: `moved` came from `realloc` with `grown`'s size and alignment.
        unsafe { Counting.dealloc(moved, grown) };
        kani::cover!(new_size > layout.size());
        kani::cover!(new_size < layout.size());
    }
}
