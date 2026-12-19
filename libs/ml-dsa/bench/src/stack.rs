#![expect(
    unsafe_code,
    reason = "the measurement writes and reads the unused stack under its own frame"
)]

use std::hint::black_box;

const SPAN: usize = 1 << 20;
pub(crate) const MARGIN: usize = 512;
const PATTERN: u64 = 0xa5a5_a5a5_a5a5_a5a5;
const WORD: usize = size_of::<u64>();

#[inline(never)]
pub(crate) fn written(f: &mut dyn FnMut()) -> usize {
    let marker = 0u8;
    let base = (std::ptr::from_ref(black_box(&marker)).addr() & !(WORD - 1)) - MARGIN;
    let bottom = base - SPAN;
    let mut at = bottom;
    while at < base {
        // SAFETY: the words from `bottom` to `base` lie in the main thread's stack under every
        // live frame, which nothing else uses until `f` runs.
        unsafe { (at as *mut u64).write_volatile(PATTERN) };
        at += WORD;
    }
    f();
    let mut at = bottom;
    while at < base {
        // SAFETY: as above; `f` has returned, so the words are unused again.
        if unsafe { (at as *const u64).read_volatile() } != PATTERN {
            return base - at;
        }
        at += WORD;
    }
    0
}
