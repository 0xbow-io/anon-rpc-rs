#![expect(
    clippy::disallowed_types,
    reason = "a global allocator counts through statics shared by every thread"
)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

use anon_rpc_tor::client::decode_dir_response;

const ZSTD_MAGIC: u32 = 0xFD2F_B528;
const SIZES: [usize; 4] = [40_000, 60_000, 100_000, 120_000];

static WATCHED_LEN_MIN: AtomicUsize = AtomicUsize::new(usize::MAX);
static WATCHED: AtomicU64 = AtomicU64::new(0);

struct Counting;

fn watch(size: usize) {
    if size >= WATCHED_LEN_MIN.load(Ordering::Relaxed) {
        WATCHED.fetch_add(1, Ordering::Relaxed);
    }
}

#[expect(
    unsafe_code,
    reason = "a global allocator is an unsafe trait; each method forwards to System"
)]
// SAFETY: every method forwards its arguments unchanged to `System`, which upholds
// `GlobalAlloc`'s contract; the counter only adds.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        watch(layout.size());
        // SAFETY: the caller's contract for `alloc` is `System`'s.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: `ptr` came from this allocator, so from `System`, with `layout`.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        watch(new_size);
        // SAFETY: `ptr` came from `System`, and the caller's contract is `System`'s.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static GLOBAL: Counting = Counting;

fn response(body: &[u8]) -> Vec<u8> {
    let mut out = b"HTTP/1.0 200 OK\r\nContent-Encoding: x-zstd\r\n\r\n".to_vec();
    out.extend_from_slice(&ZSTD_MAGIC.to_le_bytes());
    out.extend_from_slice(&[0, 13 << 3]);
    let header = (u32::try_from(body.len()).expect("one block") << 3) | 1;
    out.extend_from_slice(&header.to_le_bytes()[..3]);
    out.extend_from_slice(body);
    out
}

#[test]
fn a_frame_without_its_size_decodes_once() {
    for len in SIZES {
        let body: Vec<u8> = (0..=u8::MAX).cycle().take(len).collect();
        let response = response(&body);
        WATCHED.store(0, Ordering::Relaxed);
        WATCHED_LEN_MIN.store(len, Ordering::Relaxed);
        let decoded = decode_dir_response(&response);
        WATCHED_LEN_MIN.store(usize::MAX, Ordering::Relaxed);
        assert_eq!(decoded.as_deref(), Ok(body.as_slice()));
        let room = WATCHED.load(Ordering::Relaxed);
        assert_eq!(room, 1, "a frame of {len} bytes took {room} output rooms");
    }
}
