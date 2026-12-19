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
