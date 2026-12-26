use std::marker::PhantomData;
use std::mem::MaybeUninit;
use std::ptr;

use crate::{
    BLOCK_MAX, CHUNK, Cursor, Literals, Reader, Result, SLACK, Sequence, overflow, refused,
};

#[cfg(kani)]
mod proofs;

const WIDE: usize = 16;
const NARROW: usize = 8;
pub(crate) const APART: usize = usize::MAX / 2;

const WINDOW_MOVE_MAX: usize = 8;
const _: () = assert!(WINDOW_MOVE_MAX == 64 / 8);
const WINDOW_BYTES: usize = 8;

// Bound: each window moves a reader back at most `WINDOW_MOVE_MAX` bytes, so the
// reader nearest the frame's start, at `lowest`, starts its last window at
// least `lowest % WINDOW_MOVE_MAX` bytes into the frame, and the others
// further in. A reader that read past the frame's start has a place that
// wraps, past the last full window.
fn batch(readers: &[Reader; 4], len: usize) -> usize {
    let Some(last) = len.checked_sub(WINDOW_BYTES) else {
        return 0;
    };
    let lowest = readers.iter().map(|reader| reader.pos).min();
    let highest = readers.iter().map(|reader| reader.pos).max();
    match (lowest, highest) {
        (Some(lowest), Some(highest)) if highest <= last => lowest / WINDOW_MOVE_MAX + 1,
        _ => 0,
    }
}

pub(crate) struct Loads {
    len: usize,
    readers: [Reader; 4],
    left: usize,
    before: [(usize, u32); 4],
}

impl Loads {
    #[inline]
    pub(crate) fn new(frame: &[u8], readers: [Reader; 4]) -> Loads {
        Loads {
            len: frame.len(),
            readers,
            left: 0,
            before: readers.map(|reader| (reader.pos, reader.shift)),
        }
    }

    #[inline]
    pub(crate) fn readers(&self) -> [Reader; 4] {
        self.readers
    }

    #[inline]
    pub(crate) fn next(&mut self, frame: &[u8]) -> Option<[u64; 4]> {
        assert!(frame.len() == self.len, "the frame of `Loads::new`");
        if self.left == 0 {
            self.left = batch(&self.readers, self.len);
            if self.left == 0 {
                return None;
            }
            self.before = self.readers.map(|reader| (reader.pos, reader.shift));
        }
        #[expect(
            unsafe_code,
            reason = "loads that a batch's one test bounds, in place of a test a window"
        )]
        let marked = self.readers.map(|reader| {
            // SAFETY: `left` is above 0 here, and each reader may still load
            // `left` windows, each a move apart: it ends within the frame and
            // starts at least `(left - 1) * WINDOW_MOVE_MAX` bytes in. `batch`
            // sets this up, and only `Loads::advance` moves the readers, at
            // most `WINDOW_MOVE_MAX` bytes back, while it takes one from
            // `left`. So this window lies within the frame. The proofs module
            // checks both steps for every place.
            unsafe { window(frame, reader) }
        });
        Some(marked)
    }

    #[inline]
    pub(crate) fn advance(&mut self, marked: [u64; 4]) {
        assert!(self.left > 0, "a load to advance past");
        self.left -= 1;
        for (reader, marked) in self.readers.iter_mut().zip(marked) {
            reader.advance(marked);
        }
        if self.left == 0 {
            assert!(
                self.readers
                    .iter()
                    .zip(self.before)
                    .any(|(reader, before)| (reader.pos, reader.shift) != before),
                "a batch of windows reads a bit or more"
            );
        }
    }
}

/// # Safety
///
/// The window lies within `frame`: `reader.pos + 8 <= frame.len()`.
#[expect(
    unsafe_code,
    reason = "an unaligned load with no bounds test, which the caller's batch bounds"
)]
#[inline]
unsafe fn window(frame: &[u8], reader: Reader) -> u64 {
    #[cfg(feature = "fuzz")]
    assert!(
        frame
            .len()
            .checked_sub(WINDOW_BYTES)
            .is_some_and(|last| reader.pos <= last)
    );
    // SAFETY: the caller keeps `reader.pos` within `frame`.
    let at = unsafe { frame.as_ptr().add(reader.pos) };
    // SAFETY: the caller keeps the 8 bytes read within `frame`.
    let bytes = unsafe { at.cast::<[u8; WINDOW_BYTES]>().read_unaligned() };
    (u64::from_le_bytes(bytes) | 1) << reader.shift
}

pub(crate) struct Wild<'o> {
    out: *mut MaybeUninit<u8>,
    end: *const MaybeUninit<u8>,
    count: usize,
    placed: usize,
    ceiling: usize,
    limit: usize,
    len: usize,
    _out: PhantomData<&'o mut [MaybeUninit<u8>]>,
}

impl<'o> Wild<'o> {
    pub(crate) fn new(
        out: &'o mut [MaybeUninit<u8>],
        literals: Literals<'o>,
        at: usize,
        (limit, len): (usize, usize),
    ) -> Wild<'o> {
        assert!(at <= limit && limit <= len);
        assert!(
            limit
                .checked_add(2 * SLACK)
                .is_some_and(|room| room <= out.len())
        );
        assert!(out.len() < APART);
        let base = out.as_mut_ptr();
        let (from, count, placed) = match literals {
            Literals::Input(bytes) => {
                assert!(bytes.len() >= SLACK);
                (bytes.as_ptr().cast(), bytes.len() - SLACK, APART)
            }
            Literals::Held(bytes) => {
                assert!(bytes.len() >= SLACK);
                (bytes.as_ptr(), bytes.len() - SLACK, APART)
            }
            Literals::Output { start, count } => {
                assert!(at + SLACK <= start);
                assert!(start + count <= limit + SLACK);
                (base.wrapping_add(start).cast_const(), count, start)
            }
        };
        assert!(count <= BLOCK_MAX);
        let ceiling = if placed == APART {
            limit
        } else {
            placed - SLACK + count
        };
        assert!(ceiling <= limit);
        Wild {
            out: base,
            end: from.wrapping_add(count),
            count,
            placed,
            ceiling,
            limit,
            len,
            _out: PhantomData,
        }
    }

    #[expect(
        clippy::expect_used,
        reason = "positions are below `APART`, which an `isize` holds"
    )]
    pub(crate) fn room(&self, at: usize, left: usize) -> isize {
        let signed = |n: usize| isize::try_from(n).expect("positions below APART");
        signed(self.ceiling) - signed(at + left)
    }

    /// # Safety
    ///
    /// `cursor` is this block's: it starts at the `Wild`'s first byte with
    /// its literals and room, `room(at, left)`, and each sequence this
    /// accepts advances it by `Cursor::advance`. The checks below bound the
    /// copies by the cursor, so a cursor of other places would let them
    /// write outside `out`.
    #[expect(
        clippy::inline_always,
        reason = "each sequence loop holds its copies inline, which it does only when told"
    )]
    #[expect(unsafe_code, reason = "copies bounded by a cursor the caller keeps")]
    #[inline(always)]
    pub(crate) unsafe fn sequence(
        mut self,
        cursor: Cursor,
        sequence: Sequence,
    ) -> (Wild<'o>, Result<()>) {
        let Sequence {
            literals,
            back,
            length,
        } = sequence;
        if usize::BITS < 64 {
            assert!(literals < 1 << 18 && length < 1 << 18);
        }
        if literals > cursor.left {
            return (
                self,
                Err(refused("a zstd sequence reads past its literals")),
            );
        }
        let start = cursor.at + literals;
        if sequence.signed_length() > cursor.room {
            let error = overflow(self.limit, self.len);
            return (self, Err(error));
        }
        if back > start {
            return (self, Err(refused("a zstd match starts before the frame")));
        }
        #[expect(
            unsafe_code,
            reason = "chunk copies within bounds the sequence's checks establish"
        )]
        // SAFETY: the checks above bound every copy, and every chunk is at
        // most `SLACK` bytes. With `left` the literals left after it and
        // `end` the sequence's end, `start + length`: the literals' chunks
        // read from `count - cursor.left`, below `count - left + SLACK`,
        // within the literals and their slack, and write below `start +
        // SLACK`; the match's chunks write below `end + SLACK` and read only
        // bytes already written, from `start - back`, which is not before
        // the output's first byte. All of it lies below `limit + SLACK`,
        // within `out`. No chunk overlaps another: literals lie apart from
        // the output or at least `SLACK` past every byte written, and a
        // match copies in chunks no wider than its distance.
        unsafe {
            self.copy(cursor, sequence);
        }
        (self, Ok(()))
    }

    #[expect(
        unsafe_code,
        reason = "raw chunk copies, bounded by the caller's checks"
    )]
    #[expect(
        clippy::inline_always,
        reason = "each sequence loop holds its copies inline, which it does only when told"
    )]
    #[inline(always)]
    unsafe fn copy(&mut self, cursor: Cursor, sequence: Sequence) {
        let Sequence {
            literals,
            back,
            length,
        } = sequence;
        // SAFETY: as `Wild::sequence` argues, the literals' place in the output.
        let to = unsafe { self.out.add(cursor.at) };
        // SAFETY: at most the block's literals are left, and `end` is past the last.
        let from = unsafe { self.end.sub(cursor.left) };
        // SAFETY: `SLACK` bytes or more follow both places, apart from each other.
        unsafe { ptr::copy_nonoverlapping(from, to, CHUNK) };
        if literals > CHUNK {
            // SAFETY: more than a chunk of literals lies past `from`.
            let from = unsafe { from.add(CHUNK) };
            // SAFETY: the output has room for as many.
            let to = unsafe { to.add(CHUNK) };
            // SAFETY: the chunks read and write at most `SLACK` past the literals.
            unsafe { chunks::<CHUNK>(from, to, literals - CHUNK) };
        }
        let start = cursor.at + literals;
        // SAFETY: as `Wild::sequence` argues, the match's place in the output.
        let to = unsafe { self.out.add(start) };
        // SAFETY: `back` is at most `start`, as `Wild::sequence` checks.
        let from = unsafe { self.out.add(start - back) }.cast_const();
        if back >= SLACK {
            // SAFETY: `SLACK` bytes follow both places, which lie as far apart.
            unsafe { ptr::copy_nonoverlapping(from, to, SLACK) };
            if length > SLACK {
                // SAFETY: the match is longer than `SLACK`.
                let from = unsafe { from.add(SLACK) };
                // SAFETY: the match is longer than `SLACK`.
                let to = unsafe { to.add(SLACK) };
                // SAFETY: the places lie `SLACK` or more apart, with room for `length` bytes
                // and `SLACK` more.
                unsafe { chunks::<SLACK>(from, to, length - SLACK) };
            }
        } else if back >= CHUNK {
            // SAFETY: the places lie `CHUNK` or more apart, with room for `length` bytes and
            // `SLACK` more.
            unsafe { chunks::<CHUNK>(from, to, length) };
        } else if back >= WIDE {
            // SAFETY: the places lie `WIDE` or more apart, with room for `length` bytes and
            // `SLACK` more.
            unsafe { chunks::<WIDE>(from, to, length) };
        } else {
            // SAFETY: the places lie fewer than `WIDE` apart, with room for `length` bytes and
            // `SLACK` more.
            unsafe { near(from, to, back, length) };
        }
    }

    pub(crate) fn rest(&mut self, n: usize, at: usize) -> Result<usize> {
        assert!(n <= self.count);
        let read = self.count - n;
        let end = at + n;
        if end > self.limit {
            return Err(overflow(self.limit, self.len));
        }
        assert!(self.placed == APART || at + SLACK <= self.placed + read);
        #[expect(unsafe_code, reason = "a place among the block's literals")]
        // SAFETY: `n` is at most the block's literals, and `end` is past the last.
        let from = unsafe { self.end.sub(n) };
        #[expect(unsafe_code, reason = "a place within the output")]
        // SAFETY: `at` is at most `end`, so at most `limit`.
        let to = unsafe { self.out.add(at) };
        #[expect(
            unsafe_code,
            reason = "the exact copy of the literals a block ends with"
        )]
        // SAFETY: the literals hold `n` bytes from `from`, and the output
        // `n` from `at`, below `limit`. Literals in the output may overlap
        // the bytes they move to, which `ptr::copy` allows.
        unsafe {
            ptr::copy(from, to, n);
        }
        Ok(end)
    }
}

/// # Safety
///
/// `from` reads only bytes written before each chunk, and both lie within
/// the output's room for `n` bytes and `N` more.
#[expect(
    unsafe_code,
    reason = "raw chunk copies, bounded by the caller's checks"
)]
#[inline]
unsafe fn chunks<const N: usize>(
    mut from: *const MaybeUninit<u8>,
    mut to: *mut MaybeUninit<u8>,
    n: usize,
) {
    #[cfg(feature = "fuzz")]
    assert!(to.addr().abs_diff(from.addr()) >= N);
    // SAFETY: the caller's room holds `n` bytes from `to`.
    let end = unsafe { to.add(n) };
    // Bound: each round moves `to` `N` bytes nearer `end`.
    loop {
        // SAFETY: `to` is before `end`, or at it in the first round, so the caller's room holds
        // the chunk written, and `from` lies `N` or more before it, over bytes written.
        unsafe { ptr::copy_nonoverlapping(from, to, N) };
        // SAFETY: the room holds `N` bytes past `end`, so the chunk's end is in it.
        to = unsafe { to.add(N) };
        // SAFETY: as far before `to` as it was.
        from = unsafe { from.add(N) };
        if to >= end {
            break;
        }
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "evaluated at compile time, where an index out of range fails the build"
)]
const fn far<const N: usize>() -> [usize; WIDE] {
    let mut far = [0; WIDE];
    let mut back = 1;
    // Bound: `back` counts up to `WIDE`.
    while back < WIDE {
        far[back] = back * N.div_ceil(back);
        back += 1;
    }
    far
}

#[expect(
    clippy::indexing_slicing,
    reason = "evaluated at compile time, where an index out of range fails the build"
)]
const fn least_multiples<const N: usize>(far: &[usize; WIDE]) -> bool {
    let mut back = 1;
    // Bound: `back` counts up to `WIDE`.
    while back < WIDE {
        if !far[back].is_multiple_of(back) || far[back] < N || far[back] - back >= N {
            return false;
        }
        back += 1;
    }
    true
}

/// # Safety
///
/// As `chunks`.
#[expect(
    unsafe_code,
    reason = "raw chunk copies, bounded by the caller's checks"
)]
#[expect(
    clippy::indexing_slicing,
    reason = "the assertion keeps `back` below `WIDE`"
)]
#[inline]
unsafe fn near(from: *const MaybeUninit<u8>, to: *mut MaybeUninit<u8>, back: usize, n: usize) {
    const NEAR: [usize; WIDE] = far::<NARROW>();
    const FAR: [usize; WIDE] = far::<CHUNK>();
    const { assert!(least_multiples::<NARROW>(&NEAR) && least_multiples::<CHUNK>(&FAR)) };
    assert!(back > 0 && back < WIDE);
    if back >= NARROW {
        // SAFETY: the places lie `NARROW` or more apart, with room for a chunk after each.
        unsafe { ptr::copy_nonoverlapping(from, to, NARROW) };
    } else {
        for i in 0..NARROW {
            // SAFETY: below `NARROW` bytes past `from`, at or before the last byte written.
            let from = unsafe { from.add(i) };
            // SAFETY: the room past `to` holds a chunk.
            let to = unsafe { to.add(i) };
            // SAFETY: `back` is 1 or more, so the byte was written by the caller or just before.
            let byte = unsafe { from.read() };
            // SAFETY: within the caller's room.
            unsafe { to.write(byte) };
        }
    }
    if n <= NARROW {
        return;
    }
    // SAFETY: the match is longer than `NARROW`.
    let at = unsafe { to.add(NARROW) };
    if n <= CHUNK {
        // SAFETY: a multiple of `back` below `back + NARROW`, so at or past `from`.
        let from = unsafe { at.sub(NEAR[back]) }.cast_const();
        // SAFETY: the places lie `NARROW` or more apart, with the caller's room.
        unsafe { chunks::<NARROW>(from, at, n - NARROW) };
        return;
    }
    for k in 0..(CHUNK - NARROW) / NARROW {
        // SAFETY: the match is longer than `CHUNK`, which these chunks end at.
        let at = unsafe { at.add(k * NARROW) };
        // SAFETY: a multiple of `back` below `back + NARROW`, so at or past `from`.
        let from = unsafe { at.sub(NEAR[back]) };
        // SAFETY: the places lie `NARROW` or more apart, and `from`'s chunk is written.
        unsafe { ptr::copy_nonoverlapping(from, at, NARROW) };
    }
    // SAFETY: the match is longer than `CHUNK`.
    let at = unsafe { to.add(CHUNK) };
    // SAFETY: a multiple of `back` below `back + CHUNK`, so at or past `from`.
    let from = unsafe { at.sub(FAR[back]) }.cast_const();
    // SAFETY: the places lie `CHUNK` or more apart, with the caller's room.
    unsafe { chunks::<CHUNK>(from, at, n - CHUNK) };
}
