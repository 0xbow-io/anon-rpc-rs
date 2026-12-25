use std::mem::MaybeUninit;

use super::{Loads, NARROW, WIDE, WINDOW_BYTES, WINDOW_MOVE_MAX, Wild, batch};
use crate::{
    CHUNK, Cursor, Literals, Reader, Result, SLACK, STATE_BITS, Sequence, Sequences, Stream,
};

fn any_reader() -> Reader {
    let shift: u32 = kani::any();
    kani::assume(shift < 8);
    Reader {
        pos: kani::any(),
        shift,
    }
}

fn within(reader: Reader, left: usize, len: usize) -> bool {
    let ends = reader.pos.checked_add(WINDOW_BYTES);
    let reach = left.checked_mul(WINDOW_MOVE_MAX);
    ends.is_some_and(|ends| ends <= len) && reach.is_some_and(|reach| reach <= reader.pos)
}

#[kani::proof]
fn a_batch_starts_within_the_frame() {
    let len: usize = kani::any();
    let readers = [any_reader(), any_reader(), any_reader(), any_reader()];
    let windows = batch(&readers, len);
    if let Some(left) = windows.checked_sub(1) {
        for reader in readers {
            assert!(within(reader, left, len));
        }
    }
    let inside = |reader: &Reader| {
        reader
            .pos
            .checked_add(WINDOW_BYTES)
            .is_some_and(|end| end <= len)
    };
    if readers.iter().all(inside) {
        assert!(windows > 0, "readers within the frame load a window");
    }
    kani::cover!(windows > 1, "a batch of more than one window");
}

#[kani::proof]
fn a_window_keeps_the_next_within_the_frame() {
    let len: usize = kani::any();
    let mut reader = any_reader();
    let left: usize = kani::any();
    kani::assume(left > 0 && within(reader, left, len));
    reader.advance(kani::any());
    assert!(reader.shift < 8);
    assert!(within(reader, left - 1, len));
}

const FRAME_MAX: usize = 3 * WINDOW_BYTES;
const DECODES_MAX: usize = 4;

#[kani::proof]
#[kani::unwind(6)]
fn the_windows_of_every_batch_load_inside_the_frame() {
    let bytes: [u8; FRAME_MAX] = kani::any();
    let len = kani::any_where(|&n: &usize| n <= FRAME_MAX);
    let readers = [any_reader(), any_reader(), any_reader(), any_reader()];
    let frame = &bytes[..len];
    let mut loads = Loads::new(frame, readers);
    let mut decodes = 0;
    // Bound: at most `DECODES_MAX` loads.
    while let Some(mut marked) = loads.next(frame) {
        for word in &mut marked {
            let read = kani::any_where(|&n: &u32| (1..=56).contains(&n));
            *word <<= read;
        }
        decodes += 1;
        if decodes >= DECODES_MAX || kani::any() {
            break;
        }
        if kani::any() {
            loads.advance(marked);
        }
    }
    kani::cover!(decodes > 1, "more than one window");
}

#[kani::proof]
#[kani::should_panic]
fn advance_refuses_a_move_with_no_load() {
    let bytes: [u8; FRAME_MAX] = kani::any();
    let len = kani::any_where(|&n: &usize| n <= FRAME_MAX);
    let readers = [any_reader(), any_reader(), any_reader(), any_reader()];
    let mut loads = Loads::new(&bytes[..len], readers);
    loads.advance(kani::any());
}

const LIMIT_MAX: usize = 2 * SLACK + 2;
const COUNT_MAX: usize = CHUNK + 2;
const SEQUENCES: usize = 2;

fn any_sequence() -> Sequence {
    Sequence {
        literals: kani::any_where(|&n: &usize| n <= COUNT_MAX + 1),
        back: kani::any_where(|&n: &usize| (1..=LIMIT_MAX + 1).contains(&n)),
        length: kani::any_where(|&n: &usize| n <= LIMIT_MAX + 1),
    }
}

fn run_block(mut wild: Wild<'_>, at: usize, count: usize, limit: usize) {
    let mut cursor = Cursor {
        at,
        left: count,
        room: wild.room(at, count),
        history: [1, 4, 8],
    };
    // Bound: `SEQUENCES` rounds.
    for _ in 0..SEQUENCES {
        let sequence = any_sequence();
        let start = cursor.at + sequence.literals;
        let within = sequence.literals <= cursor.left
            && start + sequence.length + (cursor.left - sequence.literals) <= limit
            && sequence.back <= start;
        // SAFETY: `cursor` starts at the block's first byte with its
        // literals and room, and moves only by `Cursor::advance` after a
        // sequence `sequence` accepts.
        #[expect(unsafe_code, reason = "the call under proof")]
        let (next, accepted) = unsafe { wild.sequence(cursor, sequence) };
        wild = next;
        assert_eq!(
            accepted.is_ok(),
            within,
            "accepted exactly within the bounds"
        );
        if accepted.is_err() {
            return;
        }
        kani::cover!(sequence.literals > CHUNK, "literals of more than a chunk");
        kani::cover!(
            sequence.back >= SLACK && sequence.length > SLACK,
            "a far match of more than SLACK bytes"
        );
        kani::cover!(
            sequence.back >= CHUNK && sequence.back < SLACK,
            "a chunk-wide match"
        );
        kani::cover!(sequence.back > 0 && sequence.back < CHUNK, "a near match");
        cursor.advance(sequence);
        assert_eq!(cursor.room, wild.room(cursor.at, cursor.left));
    }
    let _ = wild.rest(cursor.left, cursor.at);
}

fn placed<const N: usize>(
    array: &mut [MaybeUninit<u8>; N],
    len: usize,
    at_end: bool,
) -> &mut [MaybeUninit<u8>] {
    let start = (N - len) * usize::from(at_end);
    &mut array[start..start + len]
}

fn literals_apart(at_end: bool) {
    let limit = kani::any_where(|&n: &usize| n <= LIMIT_MAX);
    let at = kani::any_where(|&n: &usize| n <= limit);
    let count = kani::any_where(|&n: &usize| n <= COUNT_MAX);
    let mut out = [MaybeUninit::<u8>::uninit(); LIMIT_MAX + 2 * SLACK];
    let mut held = [MaybeUninit::<u8>::uninit(); COUNT_MAX + SLACK];
    let literals = Literals::Held(placed(&mut held, count + SLACK, at_end));
    let out = placed(&mut out, limit + 2 * SLACK, at_end);
    let wild = Wild::new(out, literals, at, (limit, limit));
    run_block(wild, at, count, limit);
}

fn literals_in_the_output(at_end: bool) {
    let limit = kani::any_where(|&n: &usize| n <= LIMIT_MAX);
    let at = kani::any_where(|&n: &usize| n <= limit);
    let count = kani::any_where(|&n: &usize| n <= COUNT_MAX);
    kani::assume(at + count <= limit);
    let start = limit + SLACK - count;
    let mut out = [MaybeUninit::<u8>::uninit(); LIMIT_MAX + 2 * SLACK];
    let literals = Literals::Output { start, count };
    let out = placed(&mut out, limit + 2 * SLACK, at_end);
    let wild = Wild::new(out, literals, at, (limit, limit));
    run_block(wild, at, count, limit);
}

#[kani::proof]
#[kani::unwind(20)]
fn copies_of_literals_apart_start_within_the_block() {
    literals_apart(false);
}

#[kani::proof]
#[kani::unwind(20)]
fn copies_of_literals_apart_end_within_the_block() {
    literals_apart(true);
}

#[kani::proof]
#[kani::unwind(20)]
fn copies_of_literals_in_the_output_start_within_the_block() {
    literals_in_the_output(false);
}

#[kani::proof]
#[kani::unwind(20)]
fn copies_of_literals_in_the_output_end_within_the_block() {
    literals_in_the_output(true);
}

fn decode_any_sequence<const FIXED: bool>(
    _: &mut Stream<'_>,
    _: (&[u64; 4 << STATE_BITS], u64),
    _: &mut [u32; 3],
    _: &mut [usize; 3],
    _: bool,
) -> Result<Sequence> {
    Ok(any_sequence())
}

#[kani::proof]
#[kani::unwind(20)]
#[kani::stub(crate::decode_sequence, decode_any_sequence)]
fn the_sequence_loop_copies_within_the_block() {
    let limit = kani::any_where(|&n: &usize| n <= LIMIT_MAX);
    let at = kani::any_where(|&n: &usize| n <= limit);
    let count = kani::any_where(|&n: &usize| n <= COUNT_MAX);
    let mut out = [MaybeUninit::<u8>::uninit(); LIMIT_MAX + 2 * SLACK];
    let held = [MaybeUninit::<u8>::uninit(); COUNT_MAX + SLACK];
    let input: [u8; COUNT_MAX + SLACK] = kani::any();
    let source: u8 = kani::any();
    let literals = match source {
        0 => Literals::Held(&held[..count + SLACK]),
        1 => Literals::Input(&input[..count + SLACK]),
        _ => {
            kani::assume(at + count <= limit);
            Literals::Output {
                start: limit + SLACK - count,
                count,
            }
        }
    };
    let wild = Wild::new(&mut out[..limit + 2 * SLACK], literals, at, (limit, limit));
    let tables = [0u64; 4 << STATE_BITS];
    let frame = [0u8; WINDOW_BYTES];
    let mut sequences = Sequences {
        bits: Stream {
            frame: &frame,
            at: 0,
        },
        tables: &tables,
        states: [0; 3],
        cursor: Cursor {
            at,
            left: count,
            room: wild.room(at, count),
            history: [1, 4, 8],
        },
        left: SEQUENCES,
    };
    let (mut wild, ran) = if kani::any() {
        sequences.run::<true>(wild, 0)
    } else {
        sequences.run::<false>(wild, 0)
    };
    if ran.is_ok() {
        let cursor = sequences.cursor;
        assert_eq!(cursor.room, wild.room(cursor.at, cursor.left));
        let _ = wild.rest(cursor.left, cursor.at);
    }
    kani::cover!(ran.is_ok() && source == 1, "input literals copied");
}

fn repeated(before: &[u8], back: usize, j: usize) -> Option<u8> {
    let step = u8::try_from(j).ok()? % u8::try_from(back).ok()?;
    before.get(usize::from(step)).copied()
}

fn check_copy(before: &[u8], out: &[MaybeUninit<u8>], back: usize, n: usize) {
    let j: usize = kani::any();
    kani::assume(j < back + n);
    // SAFETY: every byte of `out` was made from a `u8`.
    #[expect(unsafe_code, reason = "a read of a byte the harness initialized")]
    let byte = unsafe { out.get(j).map(|byte| byte.assume_init()) };
    if j < back {
        assert_eq!(
            byte,
            before.get(j).copied(),
            "no byte before the copy changes"
        );
    } else {
        assert_eq!(
            byte,
            repeated(before, back, j - back),
            "a byte the copy wrote"
        );
    }
}

fn copies_bytes<const S: usize>(
    backs: (usize, usize),
    n_max: usize,
    copy: impl FnOnce(*const MaybeUninit<u8>, *mut MaybeUninit<u8>, usize, usize),
) {
    let back = kani::any_where(|&b: &usize| b >= backs.0 && b < backs.1);
    let n = kani::any_where(|&n: &usize| n <= n_max);
    let before: [u8; S] = kani::any();
    // SAFETY: `MaybeUninit<u8>` has `u8`'s size and layout.
    #[expect(
        unsafe_code,
        reason = "bytes as possibly uninitialized bytes, without a loop for CBMC"
    )]
    let mut out: [MaybeUninit<u8>; S] = unsafe { std::mem::transmute_copy(&before) };
    let from = out.as_mut_ptr();
    copy(from.cast_const(), from.wrapping_add(back), back, n);
    check_copy(&before, &out, back, n);
    kani::cover!(n > 2 * back, "a copy that repeats its bytes");
}

macro_rules! chunk_copies {
    ($($name:ident: $n:expr, $backs:expr, $n_max:expr;)*) => {
        $(
            #[kani::proof]
            #[kani::unwind(6)]
            fn $name() {
                const S: usize = $backs.1 + $n_max + $n;
                copies_bytes::<S>($backs, $n_max, |from, to, _back, n| {
                    // SAFETY: `to` is `N` or more past `from`, and the `S` bytes hold `n` and
                    // `N` more past `to`.
                    #[expect(unsafe_code, reason = "the call under proof")]
                    unsafe {
                        super::chunks::<{ $n }>(from, to, n)
                    }
                });
            }
        )*
    };
}

chunk_copies! {
    chunks_of_8_repeat_their_source: 8, (8, 24), 4 * 8;
    chunks_of_16_repeat_their_source: 16, (16, 40), 4 * 16;
    chunks_of_32_repeat_their_source: 32, (32, 72), 4 * 32;
    chunks_of_64_repeat_their_source: 64, (64, 136), 3 * 64;
}

#[kani::proof]
#[kani::unwind(9)]
fn a_near_match_repeats_its_source() {
    const N_MAX: usize = 2 * CHUNK + 2;
    copies_bytes::<{ WIDE + N_MAX + CHUNK }>((1, WIDE), N_MAX, |from, to, back, n| {
        // SAFETY: `to` is `back` past `from`, and the bytes hold `n` and `CHUNK` more past `to`.
        #[expect(unsafe_code, reason = "the call under proof")]
        unsafe {
            super::near(from, to, back, n);
        }
    });
}

fn any_from(low: usize, high: usize) -> usize {
    if low == high {
        low
    } else {
        kani::any_where(|&n: &usize| n >= low && n <= high)
    }
}

fn a_sequence_writes_its_bytes<const S: usize, const L: usize>(
    backs: (usize, usize),
    literals: (usize, usize),
    length_max: usize,
    in_match: bool,
) {
    let at = backs.1;
    let literals_max = literals.1;
    let limit = at + literals_max + length_max;
    assert!(S == limit + 2 * SLACK && L == literals_max + SLACK);
    let sequence = Sequence {
        literals: any_from(literals.0, literals_max),
        back: any_from(backs.0, backs.1 - 1),
        length: kani::any_where(|&n: &usize| n <= length_max),
    };
    let start = at + sequence.literals;
    let before: [u8; S] = kani::any();
    let bytes: [u8; L] = kani::any();
    // SAFETY: `MaybeUninit<u8>` has `u8`'s size and layout.
    #[expect(
        unsafe_code,
        reason = "bytes as possibly uninitialized bytes, without a loop for CBMC"
    )]
    let (mut out, held): ([MaybeUninit<u8>; S], [MaybeUninit<u8>; L]) = unsafe {
        (
            std::mem::transmute_copy(&before),
            std::mem::transmute_copy(&bytes),
        )
    };
    let wild = Wild::new(&mut out, Literals::Held(&held), at, (limit, limit));
    let cursor = Cursor {
        at,
        left: literals_max,
        room: wild.room(at, literals_max),
        history: [1, 4, 8],
    };
    // SAFETY: `cursor` is the block's first, at its first byte with its
    // literals and room.
    #[expect(unsafe_code, reason = "the call under proof")]
    let (_, accepted) = unsafe { wild.sequence(cursor, sequence) };
    assert!(accepted.is_ok(), "a sequence within the block is accepted");
    let j = kani::any_where(|&j: &usize| (j >= start) == in_match && j < start + sequence.length);
    // SAFETY: every byte of `out` was made from a `u8`.
    #[expect(unsafe_code, reason = "a read of a byte the harness initialized")]
    let byte = unsafe { out.get(j).map(|byte| byte.assume_init()) };
    let written = |i: usize| {
        if i < at {
            before.get(i).copied()
        } else {
            bytes.get(i - at).copied()
        }
    };
    let repeated = || {
        let step = u8::try_from(j.wrapping_sub(start))
            .ok()?
            .checked_rem(u8::try_from(sequence.back).ok()?)?;
        written(
            start
                .wrapping_sub(sequence.back)
                .wrapping_add(usize::from(step)),
        )
    };
    let expected = if j < start { written(j) } else { repeated() };
    assert_eq!(byte, expected, "the byte RFC 8878 defines");
    let (overlaps, long) = (sequence.length > sequence.back, sequence.literals > CHUNK);
    kani::cover!(
        if in_match { overlaps } else { long },
        "a match nearer than its length, or literals of more than a chunk"
    );
}

macro_rules! sequence_bytes {
    ($($name:ident: $backs:expr, $literals:expr, $length_max:expr, $in_match:expr;)*) => {
        $(
            #[kani::proof]
            #[kani::unwind(9)]
            fn $name() {
                const S: usize = $backs.1 + $literals.1 + $length_max + 2 * SLACK;
                const L: usize = $literals.1 + SLACK;
                a_sequence_writes_its_bytes::<S, L>($backs, $literals, $length_max, $in_match);
            }
        )*
    };
}

sequence_bytes! {
    a_sequence_writes_its_literals: (SLACK, SLACK + 1), (0, CHUNK + 2), 2, false;
    a_far_match_after_literals_writes_its_bytes: (SLACK, SLACK + 2), (NARROW, NARROW), SLACK + 2, true;
    a_chunk_match_after_literals_writes_its_bytes: (CHUNK, SLACK), (NARROW, NARROW), CHUNK + 2, true;
    a_wide_match_after_literals_writes_its_bytes: (WIDE, CHUNK), (NARROW, NARROW), WIDE + 2, true;
    a_near_match_after_literals_writes_its_bytes: (1, WIDE), (NARROW, NARROW), CHUNK + 2, true;
}
