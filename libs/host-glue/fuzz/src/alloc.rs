#![expect(
    clippy::disallowed_methods,
    reason = "each thread counts its own allocations"
)]
#![expect(
    unsafe_code,
    reason = "an allocator is an unsafe trait over raw memory"
)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

struct Counting;

#[global_allocator]
static COUNTING: Counting = Counting;

thread_local! {
    static LIVE: Cell<i64> = const { Cell::new(0) };
    static WATCHED: Cell<(usize, usize)> = const { Cell::new((0, 0)) };
    static WIPED: Cell<Option<bool>> = const { Cell::new(None) };
}

fn count(change: i64) {
    LIVE.set(LIVE.get() + change);
}

// SAFETY: every call goes to the system's allocator as it came.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        count(1);
        // SAFETY: the caller's contract.
        unsafe { System.alloc(layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        count(1);
        // SAFETY: the caller's contract.
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        // SAFETY: the caller's contract.
        unsafe { System.realloc(ptr, layout, size) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        count(-1);
        let (at, length) = WATCHED.get();
        if at == ptr.addr() && length <= layout.size() {
            WATCHED.set((0, 0));
            // SAFETY: the buffer is live until the free below, and its owner wrote `length` bytes.
            let bytes = unsafe { core::slice::from_raw_parts(ptr, length) };
            WIPED.set(Some(bytes.iter().all(|&byte| byte == 0)));
        }
        // SAFETY: the caller's contract.
        unsafe { System.dealloc(ptr, layout) }
    }
}

pub fn live() -> i64 {
    LIVE.get()
}

pub fn wiped_by(at: usize, length: usize, body: impl FnOnce()) -> Option<bool> {
    WIPED.set(None);
    WATCHED.set((at, length));
    body();
    WATCHED.set((0, 0));
    WIPED.take()
}

#[cfg(kani)]
mod proofs {
    use super::{Counting, GlobalAlloc, Layout, live, wiped_by};

    const SIZE_MAX: usize = 8;

    fn layout() -> Layout {
        let (size, shift): (usize, u32) = (kani::any(), kani::any());
        kani::assume(size >= 1 && size <= SIZE_MAX && shift <= 3);
        Layout::from_size_align(size, 1 << shift).expect("a small layout is valid")
    }

    #[kani::proof]
    #[kani::unwind(10)]
    fn an_allocation_holds_its_layout_and_counts_once() {
        let layout = layout();
        let (at, zeroed): (usize, bool) = (kani::any(), kani::any());
        kani::assume(at < layout.size());
        let before = live();
        let ptr = if zeroed {
            // SAFETY: the layout's size is nonzero.
            unsafe { Counting.alloc_zeroed(layout) }
        } else {
            // SAFETY: the layout's size is nonzero.
            unsafe { Counting.alloc(layout) }
        };
        assert!(live() == before + 1);
        kani::assume(!ptr.is_null());
        assert!(ptr.addr() % layout.align() == 0);
        // SAFETY: `at` is below the size allocated at `ptr`.
        let slot = unsafe { ptr.add(at) };
        if zeroed {
            // SAFETY: `slot` lies inside the live allocation, which `alloc_zeroed` initialized.
            assert!(unsafe { slot.read() } == 0);
        }
        // SAFETY: `slot` lies inside the live allocation.
        unsafe { slot.write(0xa5) };
        // SAFETY: `ptr` came from `alloc` or `alloc_zeroed` with `layout`.
        unsafe { Counting.dealloc(ptr, layout) };
        assert!(live() == before);
        kani::cover!(zeroed);
    }

    #[kani::proof]
    #[kani::unwind(10)]
    fn a_reallocation_keeps_its_octets() {
        let layout = layout();
        let (size, at): (usize, usize) = (kani::any(), kani::any());
        kani::assume(size >= 1 && size <= SIZE_MAX && at < layout.size() && at < size);
        // SAFETY: the layout's size is nonzero.
        let ptr = unsafe { Counting.alloc(layout) };
        kani::assume(!ptr.is_null());
        let octet: u8 = kani::any();
        // SAFETY: `at` is below the size allocated at `ptr`.
        let slot = unsafe { ptr.add(at) };
        // SAFETY: `slot` lies inside the live allocation.
        unsafe { slot.write(octet) };
        let before = live();
        // SAFETY: `ptr` came from `alloc` with `layout`, and the new size is nonzero.
        let moved = unsafe { Counting.realloc(ptr, layout, size) };
        assert!(live() == before);
        kani::assume(!moved.is_null());
        // SAFETY: `at` is below the new size of the allocation at `moved`.
        let kept = unsafe { moved.add(at) };
        // SAFETY: `kept` lies inside the live allocation, and `realloc` kept the common prefix.
        assert!(unsafe { kept.read() } == octet);
        // SAFETY: the new size is nonzero and the alignment is the old, valid one.
        let grown = unsafe { Layout::from_size_align_unchecked(size, layout.align()) };
        // SAFETY: `moved` came from `realloc` with `grown`'s size and alignment.
        unsafe { Counting.dealloc(moved, grown) };
    }

    #[kani::proof]
    #[kani::unwind(10)]
    fn a_watched_free_reads_only_the_bytes_written() {
        let layout = layout();
        let length: usize = kani::any();
        kani::assume(length <= layout.size());
        // SAFETY: the layout's size is nonzero.
        let ptr = unsafe { Counting.alloc(layout) };
        kani::assume(!ptr.is_null());
        let bytes: [u8; SIZE_MAX] = kani::any();
        let mut at = 0;
        while at < length {
            // SAFETY: `at` is below `length`, which is at most the size allocated at `ptr`.
            let slot = unsafe { ptr.add(at) };
            // SAFETY: `slot` lies inside the live allocation.
            unsafe { slot.write(bytes[at]) };
            at += 1;
        }
        let wiped = wiped_by(ptr.addr(), length, || {
            // SAFETY: `ptr` came from `alloc` with `layout`.
            unsafe { Counting.dealloc(ptr, layout) };
        });
        assert!(wiped == Some(bytes[..length].iter().all(|&byte| byte == 0)));
        kani::cover!(wiped == Some(false));
        kani::cover!(wiped == Some(true) && length > 0);
    }
}
