#![expect(
    clippy::disallowed_types,
    reason = "the global allocator is process-wide, so its counters are too"
)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicU64, Ordering};

static LIVE_BYTES: AtomicU64 = AtomicU64::new(0);
static PEAK_BYTES: AtomicU64 = AtomicU64::new(0);

struct Peak;

fn grew(bytes: u64) {
    let live = LIVE_BYTES.fetch_add(bytes, Ordering::Relaxed) + bytes;
    PEAK_BYTES.fetch_max(live, Ordering::Relaxed);
}

#[expect(
    unsafe_code,
    reason = "a global allocator is an unsafe trait; each method forwards to System"
)]
// SAFETY: every method forwards its arguments unchanged to `System`, which upholds
// `GlobalAlloc`'s contract; the counters only add and subtract.
unsafe impl GlobalAlloc for Peak {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        grew(layout.size() as u64);
        // SAFETY: the caller's contract for `alloc` is `System`'s.
        unsafe { System.alloc(layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        grew(layout.size() as u64);
        // SAFETY: the caller's contract for `alloc_zeroed` is `System`'s.
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        LIVE_BYTES.fetch_sub(layout.size() as u64, Ordering::Relaxed);
        // SAFETY: `ptr` came from this allocator, so from `System`.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        grew(new_size as u64);
        LIVE_BYTES.fetch_sub(layout.size() as u64, Ordering::Relaxed);
        // SAFETY: `ptr` came from `System`, and the caller's contract is `System`'s.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static GLOBAL: Peak = Peak;

pub fn peak_bytes_of<T>(run: impl FnOnce() -> T) -> (T, u64) {
    let base = LIVE_BYTES.load(Ordering::Relaxed);
    PEAK_BYTES.store(base, Ordering::Relaxed);
    let value = run();
    (value, PEAK_BYTES.load(Ordering::Relaxed) - base)
}

#[cfg(kani)]
#[expect(unsafe_code, reason = "the proofs call the allocator's unsafe methods")]
mod proofs {
    use super::{GlobalAlloc, LIVE_BYTES, Layout, Ordering, PEAK_BYTES, Peak};

    const SIZE_MAX: usize = 16;

    fn small_layout() -> Layout {
        let (size, shift): (usize, u32) = (kani::any(), kani::any());
        kani::assume((1..=SIZE_MAX).contains(&size) && shift <= 4);
        Layout::from_size_align(size, 1 << shift).expect("a small layout is valid")
    }

    #[kani::proof]
    fn an_allocation_holds_its_layout_and_peaks_at_its_size() {
        let layout = small_layout();
        let at: usize = kani::any();
        kani::assume(at < layout.size());
        let base = LIVE_BYTES.load(Ordering::Relaxed);
        PEAK_BYTES.store(base, Ordering::Relaxed);
        // SAFETY: the layout's size is nonzero.
        let ptr = unsafe { Peak.alloc(layout) };
        assert!(PEAK_BYTES.load(Ordering::Relaxed) - base == layout.size() as u64);
        kani::assume(!ptr.is_null());
        assert!(ptr.addr() % layout.align() == 0);
        // SAFETY: `at` is below the size allocated at `ptr`.
        let slot = unsafe { ptr.add(at) };
        // SAFETY: `slot` lies inside the live allocation.
        unsafe { slot.write(0xa5) };
        // SAFETY: `slot` lies inside the live allocation and was just written.
        assert!(unsafe { slot.read() } == 0xa5);
        // SAFETY: `ptr` came from `alloc` with `layout`.
        unsafe { Peak.dealloc(ptr, layout) };
        assert!(LIVE_BYTES.load(Ordering::Relaxed) == base);
    }

    #[kani::proof]
    fn a_zeroed_allocation_keeps_its_octets_through_a_realloc() {
        let layout = small_layout();
        let grown: usize = kani::any();
        kani::assume(grown >= layout.size() && grown <= SIZE_MAX);
        let at: usize = kani::any();
        kani::assume(at < layout.size());
        let base = LIVE_BYTES.load(Ordering::Relaxed);
        // SAFETY: the layout's size is nonzero.
        let ptr = unsafe { Peak.alloc_zeroed(layout) };
        kani::assume(!ptr.is_null());
        // SAFETY: `at` is below the size allocated at `ptr`, which is zeroed.
        assert!(unsafe { ptr.add(at).read() } == 0);
        // SAFETY: `ptr` came from `alloc_zeroed` with `layout`, and `grown` is nonzero and
        // keeps the alignment's rounding in range.
        let moved = unsafe { Peak.realloc(ptr, layout, grown) };
        kani::assume(!moved.is_null());
        assert!(LIVE_BYTES.load(Ordering::Relaxed) - base == grown as u64);
        // SAFETY: `at` is below the old size, so realloc kept the octet.
        assert!(unsafe { moved.add(at).read() } == 0);
        let after = Layout::from_size_align(grown, layout.align()).expect("a small layout");
        // SAFETY: `moved` came from `realloc` with the size `grown`.
        unsafe { Peak.dealloc(moved, after) };
        assert!(LIVE_BYTES.load(Ordering::Relaxed) == base);
    }
}
