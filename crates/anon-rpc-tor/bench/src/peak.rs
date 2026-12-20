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

pub fn retained_bytes_of<T>(build: impl FnOnce() -> T) -> (T, u64) {
    let base = LIVE_BYTES.load(Ordering::Relaxed);
    let value = build();
    (
        value,
        LIVE_BYTES.load(Ordering::Relaxed).saturating_sub(base),
    )
}

#[cfg(kani)]
#[expect(unsafe_code, reason = "the proofs call the allocator's unsafe methods")]
mod proofs {
    use super::{GlobalAlloc, Layout, Peak, peak_bytes_of};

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
        let ((), peak) = peak_bytes_of(|| {
            // SAFETY: the layout's size is nonzero.
            let ptr = unsafe { Peak.alloc(layout) };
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
            unsafe { Peak.dealloc(ptr, layout) };
        });
        assert!(peak == layout.size() as u64);
    }

    #[kani::proof]
    fn a_zeroed_allocation_reads_zero() {
        let layout = layout();
        let at: usize = kani::any();
        kani::assume(at < layout.size());
        let ((), peak) = peak_bytes_of(|| {
            // SAFETY: the layout's size is nonzero.
            let ptr = unsafe { Peak.alloc_zeroed(layout) };
            if ptr.is_null() {
                return;
            }
            assert!(ptr.addr() % layout.align() == 0);
            // SAFETY: `at` is below the size allocated at `ptr`.
            let slot = unsafe { ptr.add(at) };
            // SAFETY: `slot` lies inside the live allocation, which `alloc_zeroed` initialized.
            assert!(unsafe { slot.read() } == 0);
            // SAFETY: `ptr` came from `alloc_zeroed` with `layout`.
            unsafe { Peak.dealloc(ptr, layout) };
        });
        assert!(peak == layout.size() as u64);
    }

    #[kani::proof]
    #[kani::unwind(18)]
    fn a_reallocation_keeps_its_octets_and_peaks_at_its_new_size() {
        let layout = layout();
        let (new_size, at, last): (usize, usize, usize) = (kani::any(), kani::any(), kani::any());
        kani::assume(new_size >= 1 && new_size <= SIZE_MAX);
        kani::assume(at < layout.size() && at < new_size && last < new_size);
        // SAFETY: the layout's size is nonzero.
        let ptr = unsafe { Peak.alloc(layout) };
        kani::assume(!ptr.is_null());
        let octet: u8 = kani::any();
        // SAFETY: `at` is below the size allocated at `ptr`.
        let slot = unsafe { ptr.add(at) };
        // SAFETY: `slot` lies inside the live allocation.
        unsafe { slot.write(octet) };
        let (moved, peak) = peak_bytes_of(|| {
            // SAFETY: `ptr` came from `alloc` with `layout`, and the new size is nonzero.
            unsafe { Peak.realloc(ptr, layout, new_size) }
        });
        assert!(peak == new_size as u64);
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
        unsafe { Peak.dealloc(moved, grown) };
        kani::cover!(new_size > layout.size());
        kani::cover!(new_size < layout.size());
    }
}
