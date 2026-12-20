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
static LIVE: AtomicU64 = AtomicU64::new(0);
#[expect(
    clippy::disallowed_types,
    reason = "a global allocator keeps its counts in statics"
)]
static PEAK: AtomicU64 = AtomicU64::new(0);

struct Counting;

#[expect(
    unsafe_code,
    reason = "a global allocator is an unsafe trait; each method forwards to System"
)]
// SAFETY: every method forwards its arguments unchanged to `System`, which upholds
// `GlobalAlloc`'s contract; the counters only add and subtract.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        grow(layout.size() as u64);
        // SAFETY: the caller's contract for `alloc` is `System`'s.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        LIVE.fetch_sub(layout.size() as u64, Ordering::Relaxed);
        // SAFETY: `ptr` came from `alloc` or `realloc` above, so from `System`.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        LIVE.fetch_sub(layout.size() as u64, Ordering::Relaxed);
        grow(new_size as u64);
        // SAFETY: `ptr` came from `System`, and the caller's contract is `System`'s.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

fn grow(bytes: u64) {
    let live = LIVE.fetch_add(bytes, Ordering::Relaxed) + bytes;
    PEAK.fetch_max(live, Ordering::Relaxed);
}

#[global_allocator]
static GLOBAL: Counting = Counting;

pub(crate) fn heap_peak(call: impl FnOnce()) -> u64 {
    let before = LIVE.load(Ordering::Relaxed);
    PEAK.store(before, Ordering::Relaxed);
    call();
    PEAK.load(Ordering::Relaxed) - before
}

#[cfg(kani)]
#[expect(unsafe_code, reason = "the proofs call the allocator's unsafe methods")]
mod proofs {
    use super::{Counting, GlobalAlloc, Layout, heap_peak};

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
        let peak = heap_peak(|| {
            // SAFETY: the layout's size is nonzero.
            let ptr = unsafe { Counting.alloc(layout) };
            if ptr.is_null() {
                return;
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
        });
        assert!(peak == layout.size() as u64);
    }

    #[kani::proof]
    #[kani::unwind(18)]
    fn a_reallocation_keeps_its_octets_and_peaks_at_its_growth() {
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
        let mut moved = std::ptr::null_mut();
        let peak = heap_peak(|| {
            // SAFETY: `ptr` came from `alloc` with `layout`, and the new size is nonzero.
            moved = unsafe { Counting.realloc(ptr, layout, new_size) };
        });
        assert!(peak == new_size.saturating_sub(layout.size()) as u64);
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
