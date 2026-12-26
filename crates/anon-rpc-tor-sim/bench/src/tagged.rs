#![expect(
    unsafe_code,
    reason = "a global allocator is an unsafe trait; each method forwards to System behind a tag header"
)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

const HEADER_LEN: usize = 16;
const TAG_SIM: u8 = 0x51;
const TAG_CLIENT: u8 = 0xc1;

static SIM: AtomicBool = AtomicBool::new(true);
static CLIENT_LIVE_BYTES: AtomicU64 = AtomicU64::new(0);
static CLIENT_PEAK_BYTES: AtomicU64 = AtomicU64::new(0);
static CLIENT_ALLOCATIONS: AtomicU64 = AtomicU64::new(0);

const _: () = assert!(HEADER_LEN.is_power_of_two());

struct Tagged;

fn header_len(layout: Layout) -> usize {
    layout.align().max(HEADER_LEN)
}

fn widened(layout: Layout, size: usize) -> Option<Layout> {
    let header = header_len(layout);
    Layout::from_size_align(size.checked_add(header)?, header).ok()
}

fn tag_now() -> u8 {
    if SIM.load(Ordering::Relaxed) {
        TAG_SIM
    } else {
        TAG_CLIENT
    }
}

fn grew(tag: u8, bytes: u64, counted: bool) {
    if tag != TAG_CLIENT {
        return;
    }
    if counted {
        CLIENT_ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
    }
    let live = CLIENT_LIVE_BYTES.fetch_add(bytes, Ordering::Relaxed) + bytes;
    CLIENT_PEAK_BYTES.fetch_max(live, Ordering::Relaxed);
}

fn shrank(tag: u8, bytes: u64) {
    if tag == TAG_CLIENT {
        CLIENT_LIVE_BYTES.fetch_sub(bytes, Ordering::Relaxed);
    }
}

impl Tagged {
    /// # Safety
    ///
    /// `base` is null or heads a live block of `header_len(layout)` octets or more.
    unsafe fn place(base: *mut u8, layout: Layout) -> *mut u8 {
        if base.is_null() {
            return base;
        }
        let tag = tag_now();
        // SAFETY: `base` heads a live block of `header_len(layout)` octets or more.
        unsafe { base.write(tag) };
        grew(tag, layout.size() as u64, true);
        // SAFETY: the block holds `header_len(layout)` octets before the caller's.
        unsafe { base.add(header_len(layout)) }
    }

    /// # Safety
    ///
    /// `ptr` came from `place` with the same `layout`.
    unsafe fn base(ptr: *mut u8, layout: Layout) -> *mut u8 {
        // SAFETY: `ptr` came from `place`, which put it `header_len(layout)` past its base.
        unsafe { ptr.sub(header_len(layout)) }
    }
}

// SAFETY: every method asks `System` for the caller's layout widened by a header of
// `header_len(layout)` octets at the header's alignment, which is the caller's or larger, and
// hands out the address past the header, so the caller's block is aligned and as large as asked.
unsafe impl GlobalAlloc for Tagged {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let Some(wide) = widened(layout, layout.size()) else {
            return std::ptr::null_mut();
        };
        // SAFETY: `wide` is at least `HEADER_LEN` octets, so nonzero.
        let base = unsafe { System.alloc(wide) };
        // SAFETY: `base` is null or heads a block of `wide.size()` octets.
        unsafe { Self::place(base, layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        let Some(wide) = widened(layout, layout.size()) else {
            return std::ptr::null_mut();
        };
        // SAFETY: `wide` is at least `HEADER_LEN` octets, so nonzero.
        let base = unsafe { System.alloc_zeroed(wide) };
        // SAFETY: `base` is null or heads a block of `wide.size()` octets.
        unsafe { Self::place(base, layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: the caller passes a `ptr` this allocator returned for `layout`.
        let base = unsafe { Self::base(ptr, layout) };
        // SAFETY: `place` wrote the tag at `base`, which is still live.
        let tag = unsafe { base.read() };
        shrank(tag, layout.size() as u64);
        let wide = widened(layout, layout.size()).unwrap_or(layout);
        // SAFETY: `base` came from `System` with `wide`, which `alloc` computed the same way.
        unsafe { System.dealloc(base, wide) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let Some(wide) = widened(layout, layout.size()) else {
            return std::ptr::null_mut();
        };
        let Some(grown) = widened(layout, new_size) else {
            return std::ptr::null_mut();
        };
        // SAFETY: the caller passes a `ptr` this allocator returned for `layout`.
        let base = unsafe { Self::base(ptr, layout) };
        // SAFETY: `place` wrote the tag at `base`, which is still live.
        let tag = unsafe { base.read() };
        // SAFETY: `base` came from `System` with `wide`, and `grown`'s size is nonzero.
        let moved = unsafe { System.realloc(base, wide, grown.size()) };
        if moved.is_null() {
            return moved;
        }
        shrank(tag, layout.size() as u64);
        grew(tag, new_size as u64, true);
        // SAFETY: the block holds `header_len(layout)` octets before the caller's.
        unsafe { moved.add(header_len(layout)) }
    }
}

#[global_allocator]
static GLOBAL: Tagged = Tagged;

pub fn set_sim(on: bool) {
    SIM.store(on, Ordering::Relaxed);
}

pub struct Heap {
    pub live_bytes: u64,
    pub peak_bytes: u64,
    pub allocations: u64,
}

pub fn heap() -> Heap {
    Heap {
        live_bytes: CLIENT_LIVE_BYTES.load(Ordering::Relaxed),
        peak_bytes: CLIENT_PEAK_BYTES.load(Ordering::Relaxed),
        allocations: CLIENT_ALLOCATIONS.load(Ordering::Relaxed),
    }
}

pub fn reset_peak() {
    CLIENT_PEAK_BYTES.store(CLIENT_LIVE_BYTES.load(Ordering::Relaxed), Ordering::Relaxed);
}

#[cfg(kani)]
mod proofs {
    use super::{GlobalAlloc, Layout, Tagged, heap, set_sim};

    const SIZE_MAX: usize = 16;

    fn layout() -> Layout {
        let (size, shift): (usize, u32) = (kani::any(), kani::any());
        kani::assume(size >= 1 && size <= SIZE_MAX && shift <= 5);
        Layout::from_size_align(size, 1 << shift).expect("a small layout is valid")
    }

    #[kani::proof]
    fn a_client_block_is_aligned_counted_and_released() {
        let layout = layout();
        let (at, zeroed, sim): (usize, bool, bool) = (kani::any(), kani::any(), kani::any());
        kani::assume(at < layout.size());
        set_sim(sim);
        let before = heap();
        let ptr = if zeroed {
            // SAFETY: the layout's size is nonzero.
            unsafe { Tagged.alloc_zeroed(layout) }
        } else {
            // SAFETY: the layout's size is nonzero.
            unsafe { Tagged.alloc(layout) }
        };
        kani::assume(!ptr.is_null());
        assert!(ptr.addr() % layout.align() == 0);
        let during = heap();
        let counted = if sim { 0 } else { layout.size() as u64 };
        assert!(during.live_bytes == before.live_bytes + counted);
        // SAFETY: `at` is below the size allocated at `ptr`.
        let slot = unsafe { ptr.add(at) };
        if zeroed {
            // SAFETY: `slot` lies inside the live block, which `alloc_zeroed` cleared.
            assert!(unsafe { slot.read() } == 0);
        }
        // SAFETY: `slot` lies inside the live block.
        unsafe { slot.write(0xa5) };
        set_sim(!sim);
        // SAFETY: `ptr` came from this allocator with `layout`.
        unsafe { Tagged.dealloc(ptr, layout) };
        assert!(heap().live_bytes == before.live_bytes);
        kani::cover!(sim);
        kani::cover!(!sim);
    }

    #[kani::proof]
    #[kani::unwind(18)]
    fn a_reallocation_keeps_its_octets_and_its_owner() {
        let layout = layout();
        let (new_size, at, sim): (usize, usize, bool) = (kani::any(), kani::any(), kani::any());
        kani::assume(new_size >= 1 && new_size <= SIZE_MAX);
        kani::assume(at < layout.size() && at < new_size);
        set_sim(sim);
        let before = heap();
        // SAFETY: the layout's size is nonzero.
        let ptr = unsafe { Tagged.alloc(layout) };
        kani::assume(!ptr.is_null());
        let octet: u8 = kani::any();
        // SAFETY: `at` is below the size allocated at `ptr`.
        let slot = unsafe { ptr.add(at) };
        // SAFETY: `slot` lies inside the live block.
        unsafe { slot.write(octet) };
        set_sim(!sim);
        // SAFETY: `ptr` came from `alloc` with `layout`, and the new size is nonzero.
        let moved = unsafe { Tagged.realloc(ptr, layout, new_size) };
        kani::assume(!moved.is_null());
        assert!(moved.addr() % layout.align() == 0);
        let counted = if sim { 0 } else { new_size as u64 };
        assert!(heap().live_bytes == before.live_bytes + counted);
        // SAFETY: `at` is below the new size of the block at `moved`.
        let kept = unsafe { moved.add(at) };
        // SAFETY: `kept` lies inside the live block, and `realloc` kept the common prefix.
        assert!(unsafe { kept.read() } == octet);
        let grown = Layout::from_size_align(new_size, layout.align()).expect("a valid layout");
        // SAFETY: `moved` came from `realloc` with `grown`'s size and alignment.
        unsafe { Tagged.dealloc(moved, grown) };
        assert!(heap().live_bytes == before.live_bytes);
    }
}
