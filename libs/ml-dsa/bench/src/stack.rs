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
    let bottom = std::ptr::with_exposed_provenance_mut::<u64>(base - SPAN);
    // SAFETY: the words from `bottom` to `base` lie in the main thread's stack under every live
    // frame, which nothing else uses until `f` runs, and `base` is a multiple of the word size.
    unsafe { paint(bottom, SPAN / WORD) };
    f();
    // SAFETY: as above; `f` has returned, so the words are unused again.
    let clean = unsafe { painted(bottom, SPAN / WORD) };
    SPAN - WORD * clean
}

/// # Safety
///
/// `bottom` is aligned and valid for writes of `words` words.
unsafe fn paint(bottom: *mut u64, words: usize) {
    let mut at = 0;
    while at < words {
        // SAFETY: `at` is below `words`, and the caller gives that many words.
        let word = unsafe { bottom.add(at) };
        // SAFETY: as above, and the caller's `bottom` is aligned.
        unsafe { word.write_volatile(PATTERN) };
        at += 1;
    }
}

/// # Safety
///
/// `bottom` is aligned and valid for reads of `words` initialized words.
unsafe fn painted(bottom: *const u64, words: usize) -> usize {
    let mut at = 0;
    while at < words {
        // SAFETY: `at` is below `words`, and the caller gives that many words.
        let word = unsafe { bottom.add(at) };
        // SAFETY: as above, and the caller's words are initialized and aligned.
        if unsafe { word.read_volatile() } != PATTERN {
            return at;
        }
        at += 1;
    }
    words
}

#[cfg(kani)]
mod proofs {
    use super::{PATTERN, paint, painted};

    const WORDS: usize = 8;

    #[kani::proof]
    #[kani::unwind(10)]
    fn painting_stays_in_its_region() {
        let mut stack: [u64; WORDS] = kani::any();
        let before = stack;
        let (start, words): (usize, usize) = (kani::any(), kani::any());
        kani::assume(start <= WORDS && words <= WORDS - start);
        // SAFETY: `start` is at most `WORDS`, so the place lies in or one past `stack`.
        let bottom = unsafe { stack.as_mut_ptr().add(start) };
        // SAFETY: `start + words` is at most `WORDS`, so the region lies in `stack`.
        unsafe { paint(bottom, words) };
        let at: usize = kani::any();
        kani::assume(at < WORDS);
        let inside = at >= start && at < start + words;
        assert!(stack[at] == if inside { PATTERN } else { before[at] });

        let (changed, value): (usize, u64) = (kani::any(), kani::any());
        kani::assume(changed < words && value != PATTERN);
        stack[start + changed] = value;
        // SAFETY: as above.
        let bottom = unsafe { stack.as_ptr().add(start) };
        // SAFETY: as above, and every word of `stack` is initialized.
        let clean = unsafe { painted(bottom, words) };
        assert!(clean == changed);
        kani::cover!(words == WORDS);
    }
}
