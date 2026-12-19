use std::alloc::{GlobalAlloc, Layout, System};
#[expect(
    clippy::disallowed_types,
    reason = "a global allocator keeps its counts in statics"
)]
use std::sync::atomic::{AtomicU64, Ordering};

struct Counting;

#[expect(
    clippy::disallowed_types,
    reason = "a global allocator keeps its counts in statics"
)]
pub(crate) static ALLOCS: AtomicU64 = AtomicU64::new(0);
#[expect(
    clippy::disallowed_types,
    reason = "a global allocator keeps its counts in statics"
)]
pub(crate) static ALLOC_BYTES: AtomicU64 = AtomicU64::new(0);

#[expect(
    unsafe_code,
    reason = "a global allocator is an unsafe trait; each method forwards to System"
)]
// SAFETY: every method forwards its arguments unchanged to `System`, which upholds
// `GlobalAlloc`'s contract; the counters only add.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOCS.fetch_add(1, Ordering::Relaxed);
        ALLOC_BYTES.fetch_add(layout.size() as u64, Ordering::Relaxed);
        // SAFETY: the caller's contract for `alloc` is `System`'s.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: `ptr` came from `alloc` or `realloc` above, so from `System`.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        ALLOCS.fetch_add(1, Ordering::Relaxed);
        ALLOC_BYTES.fetch_add(new_size as u64, Ordering::Relaxed);
        // SAFETY: `ptr` came from `System`, and the caller's contract is `System`'s.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static GLOBAL: Counting = Counting;

#[cfg(kani)]
#[expect(unsafe_code, reason = "the proofs call the allocator's unsafe methods")]
mod proofs {
    use super::{ALLOC_BYTES, ALLOCS, Counting, GlobalAlloc, Layout, Ordering};

    fn count<T>(run: impl FnOnce() -> T) -> (T, u64, u64) {
        let (allocations, bytes) = (
            ALLOCS.load(Ordering::Relaxed),
            ALLOC_BYTES.load(Ordering::Relaxed),
        );
        let out = run();
        (
            out,
            ALLOCS.load(Ordering::Relaxed) - allocations,
            ALLOC_BYTES.load(Ordering::Relaxed) - bytes,
        )
    }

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
        let ((), allocations, bytes) = count(|| {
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
        assert!(allocations == 1 && bytes == layout.size() as u64);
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
        let (moved, allocations, bytes) = count(|| {
            // SAFETY: `ptr` came from `alloc` with `layout`, and the new size is nonzero.
            unsafe { Counting.realloc(ptr, layout, new_size) }
        });
        assert!(allocations == 1 && bytes == new_size as u64);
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
