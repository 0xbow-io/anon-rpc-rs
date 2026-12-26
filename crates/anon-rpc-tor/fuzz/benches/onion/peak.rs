use std::alloc::{GlobalAlloc, Layout, System};
#[expect(
    clippy::disallowed_types,
    reason = "a global allocator counts from any thread, so the counters are atomics"
)]
use std::sync::atomic::{AtomicUsize, Ordering};

struct Counting;

#[expect(
    clippy::disallowed_types,
    reason = "a global allocator counts from any thread, so the counters are atomics"
)]
pub(crate) static CURRENT: AtomicUsize = AtomicUsize::new(0);
#[expect(
    clippy::disallowed_types,
    reason = "a global allocator counts from any thread, so the counters are atomics"
)]
pub(crate) static PEAK: AtomicUsize = AtomicUsize::new(0);

#[expect(
    unsafe_code,
    reason = "a global allocator is an unsafe trait; each method forwards to System"
)]
// SAFETY: every call forwards to `System` with the caller's layout and pointer unchanged; the
// counters only observe sizes.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let now = CURRENT.fetch_add(layout.size(), Ordering::Relaxed) + layout.size();
        PEAK.fetch_max(now, Ordering::Relaxed);
        // SAFETY: the caller upholds `GlobalAlloc::alloc`'s contract, which `System` shares.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        CURRENT.fetch_sub(layout.size(), Ordering::Relaxed);
        // SAFETY: `ptr` came from `alloc` above with this layout.
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

#[cfg(kani)]
#[expect(unsafe_code, reason = "the proofs call the allocator's unsafe methods")]
mod proofs {
    use super::{CURRENT, Counting, GlobalAlloc, Layout, Ordering, PEAK};

    const SIZE_MAX: usize = 16;

    #[kani::proof]
    fn an_allocation_holds_its_layout_and_peaks_at_its_size() {
        let (size, shift, at): (usize, u32, usize) = (kani::any(), kani::any(), kani::any());
        kani::assume(size >= 1 && size <= SIZE_MAX && shift <= 4 && at < size);
        let layout = Layout::from_size_align(size, 1 << shift).expect("a small layout is valid");
        let base = CURRENT.load(Ordering::Relaxed);
        PEAK.store(base, Ordering::Relaxed);
        // SAFETY: the layout's size is nonzero.
        let ptr = unsafe { Counting.alloc(layout) };
        assert!(PEAK.load(Ordering::Relaxed) - base == size);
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
        assert!(CURRENT.load(Ordering::Relaxed) == base);
    }
}
