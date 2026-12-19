#![expect(unsafe_code, reason = "NEON loads and stores")]

use core::arch::aarch64::{
    uint8x16_t, uint32x4_t, vaddq_u32, veorq_u8, veorq_u32, vextq_u32, vld1q_u8, vld1q_u32,
    vqtbl1q_u8, vreinterpretq_u8_u32, vreinterpretq_u16_u32, vreinterpretq_u32_u8,
    vreinterpretq_u32_u16, vrev32q_u16, vshlq_n_u32, vsriq_n_u32, vst1q_u8,
};

use ct_wipe::Wipe;

use super::{BLOCK_BYTES, DOUBLE_ROUNDS, KEY_WORDS, NONCE_WORDS, holds_row};

pub(crate) const MAX_LANES: usize = 4;
const LANES: u32 = 4;
const _: () = assert!(
    LANES as usize == MAX_LANES,
    "the counter step is the lane count"
);

type Rows = [uint32x4_t; 4];

const COUNTER_STEPS: [[u32; 4]; MAX_LANES] =
    [[0, 0, 0, 0], [1, 0, 0, 0], [2, 0, 0, 0], [3, 0, 0, 0]];

const ROTATE8: [u8; 16] = [3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10, 15, 12, 13, 14];

#[inline]
#[target_feature(enable = "neon")]
fn load_words(words: &[u32; 4]) -> uint32x4_t {
    // SAFETY: `words` is four readable words, and `vld1q_u32` has no alignment requirement.
    unsafe { vld1q_u32(words.as_ptr()) }
}

#[inline]
#[target_feature(enable = "neon")]
fn load_octets(octets: &[u8], at: usize) -> uint8x16_t {
    assert!(holds_row(octets.len(), at), "a row is 16 octets");
    // SAFETY: the assertion keeps `at` within `octets`.
    let row = unsafe { octets.as_ptr().add(at) };
    // SAFETY: the assertion keeps the 16 octets from `at` inside `octets`, and `vld1q_u8` has
    // no alignment requirement.
    unsafe { vld1q_u8(row) }
}

#[inline]
#[target_feature(enable = "neon")]
fn store_octets(octets: &mut [u8], at: usize, row: uint8x16_t) {
    assert!(holds_row(octets.len(), at), "a row is 16 octets");
    // SAFETY: the assertion keeps `at` within `octets`.
    let target = unsafe { octets.as_mut_ptr().add(at) };
    // SAFETY: the assertion keeps the 16 octets from `at` inside `octets`, and `vst1q_u8` has
    // no alignment requirement.
    unsafe { vst1q_u8(target, row) }
}

#[inline]
#[target_feature(enable = "neon")]
fn rotate16(v: uint32x4_t) -> uint32x4_t {
    vreinterpretq_u32_u16(vrev32q_u16(vreinterpretq_u16_u32(v)))
}

#[inline]
#[target_feature(enable = "neon")]
fn rotate8(v: uint32x4_t, table: uint8x16_t) -> uint32x4_t {
    vreinterpretq_u32_u8(vqtbl1q_u8(vreinterpretq_u8_u32(v), table))
}

#[inline]
#[target_feature(enable = "neon")]
fn rotate12(v: uint32x4_t) -> uint32x4_t {
    vsriq_n_u32::<20>(vshlq_n_u32::<12>(v), v)
}

#[inline]
#[target_feature(enable = "neon")]
fn rotate7(v: uint32x4_t) -> uint32x4_t {
    vsriq_n_u32::<25>(vshlq_n_u32::<7>(v), v)
}

#[inline]
#[target_feature(enable = "neon")]
fn quarter_rounds(s: &mut Rows, table: uint8x16_t) {
    s[0] = vaddq_u32(s[0], s[1]);
    s[3] = rotate16(veorq_u32(s[3], s[0]));
    s[2] = vaddq_u32(s[2], s[3]);
    s[1] = rotate12(veorq_u32(s[1], s[2]));
    s[0] = vaddq_u32(s[0], s[1]);
    s[3] = rotate8(veorq_u32(s[3], s[0]), table);
    s[2] = vaddq_u32(s[2], s[3]);
    s[1] = rotate7(veorq_u32(s[1], s[2]));
}

#[inline]
#[target_feature(enable = "neon")]
fn diagonalize(s: &mut Rows) {
    s[1] = vextq_u32::<1>(s[1], s[1]);
    s[2] = vextq_u32::<2>(s[2], s[2]);
    s[3] = vextq_u32::<3>(s[3], s[3]);
}

#[inline]
#[target_feature(enable = "neon")]
fn undiagonalize(s: &mut Rows) {
    s[1] = vextq_u32::<3>(s[1], s[1]);
    s[2] = vextq_u32::<2>(s[2], s[2]);
    s[3] = vextq_u32::<1>(s[3], s[3]);
}

#[inline]
#[target_feature(enable = "neon")]
fn input(key: &[u32; KEY_WORDS], counter: u32, nonce: &[u32; NONCE_WORDS]) -> Rows {
    [
        load_words(&super::CONSTANTS),
        load_words(&[key[0], key[1], key[2], key[3]]),
        load_words(&[key[4], key[5], key[6], key[7]]),
        load_words(&[counter, nonce[0], nonce[1], nonce[2]]),
    ]
}

#[inline]
#[target_feature(enable = "neon")]
#[expect(
    clippy::indexing_slicing,
    reason = "`Neon.neon_rounds_spec` proves every index in bounds"
)]
fn rounds<const N: usize>(s: &mut [Rows; N]) {
    let table = load_octets(&ROTATE8, 0);
    let mut round = 0;
    // Bound: `DOUBLE_ROUNDS` iterations.
    while round < DOUBLE_ROUNDS {
        let mut k = 0;
        // Bound: `N` blocks.
        while k < N {
            quarter_rounds(&mut s[k], table);
            diagonalize(&mut s[k]);
            quarter_rounds(&mut s[k], table);
            undiagonalize(&mut s[k]);
            k += 1;
        }
        round += 1;
    }
}

#[repr(align(16))]
struct Tail([u8; BLOCK_BYTES]);

impl Drop for Tail {
    fn drop(&mut self) {
        self.0.wipe();
    }
}

#[inline]
#[target_feature(enable = "neon")]
#[expect(
    clippy::indexing_slicing,
    reason = "`Neon.xor_rows_spec` proves every index in bounds"
)]
fn xor_rows(chunk: &mut [u8], rounds: &Rows, start: &Rows) {
    let mut row = 0;
    // Bound: four rows.
    while row < 4 {
        let word = vreinterpretq_u8_u32(vaddq_u32(rounds[row], start[row]));
        let text = load_octets(chunk, 16 * row);
        store_octets(chunk, 16 * row, veorq_u8(text, word));
        row += 1;
    }
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "`Neon.xor_octets_spec` proves every index in bounds"
)]
fn xor_octets(chunk: &mut [u8], text: &[u8]) {
    assert!(text.len() <= chunk.len(), "the text fits the chunk");
    let mut i = 0;
    // Bound: one iteration for each octet of `text`.
    while i < text.len() {
        chunk[i] ^= text[i];
        i += 1;
    }
}

#[inline]
#[target_feature(enable = "neon")]
#[expect(
    clippy::indexing_slicing,
    reason = "`Neon.xor_blocks_spec` proves every index in bounds"
)]
fn xor_blocks<const N: usize>(
    key: &[u32; KEY_WORDS],
    counter: u32,
    nonce: &[u32; NONCE_WORDS],
    buffer: &mut [u8],
    at: usize,
    len: usize,
) {
    assert!(
        N >= 1 && N <= MAX_LANES,
        "a pass interleaves one to four blocks"
    );
    assert!(
        len > BLOCK_BYTES * (N - 1) && len <= BLOCK_BYTES * N,
        "the pass reaches into its last block"
    );
    let first = input(key, counter, nonce);
    let mut s = [first; N];
    let mut k = 0;
    // Bound: `N` blocks.
    while k < N {
        s[k][3] = vaddq_u32(first[3], load_words(&COUNTER_STEPS[k]));
        k += 1;
    }
    let start = s;
    rounds(&mut s);
    k = 0;
    // Bound: `N - 1` blocks, all whole.
    while k < N - 1 {
        let block = at + BLOCK_BYTES * k;
        xor_rows(&mut buffer[block..block + BLOCK_BYTES], &s[k], &start[k]);
        k += 1;
    }
    let block = at + BLOCK_BYTES * (N - 1);
    let last = len - BLOCK_BYTES * (N - 1);
    if last == BLOCK_BYTES {
        xor_rows(
            &mut buffer[block..block + BLOCK_BYTES],
            &s[N - 1],
            &start[N - 1],
        );
    } else {
        let mut tail = Tail([0; BLOCK_BYTES]);
        xor_rows(&mut tail.0, &s[N - 1], &start[N - 1]);
        xor_octets(&mut tail.0, &buffer[block..block + last]);
        buffer[block..block + last].copy_from_slice(&tail.0[..last]);
    }
}

#[target_feature(enable = "neon")]
fn xor_keystream_neon(
    key: &[u32; KEY_WORDS],
    counter: u32,
    nonce: &[u32; NONCE_WORDS],
    buffer: &mut [u8],
) {
    const PASS_BYTES: usize = MAX_LANES * BLOCK_BYTES;
    let len = buffer.len();
    let mut counter = counter;
    let mut offset = 0;
    // Bound: four blocks per iteration, at most `len / 256` iterations, bounded by the buffer.
    while len - offset >= PASS_BYTES {
        xor_blocks::<MAX_LANES>(key, counter, nonce, buffer, offset, PASS_BYTES);
        counter = counter.wrapping_add(LANES);
        offset += PASS_BYTES;
    }
    let rest = len - offset;
    match rest.div_ceil(BLOCK_BYTES) {
        0 => {}
        1 => xor_blocks::<1>(key, counter, nonce, buffer, offset, rest),
        2 => xor_blocks::<2>(key, counter, nonce, buffer, offset, rest),
        3 => xor_blocks::<3>(key, counter, nonce, buffer, offset, rest),
        _ => xor_blocks::<4>(key, counter, nonce, buffer, offset, rest),
    }
}

#[target_feature(enable = "neon")]
fn first_half_block_neon(
    key: &[u32; KEY_WORDS],
    counter: u32,
    nonce: &[u32; NONCE_WORDS],
) -> [u8; 32] {
    let start = input(key, counter, nonce);
    let mut s = [start];
    rounds(&mut s);
    let mut out = [0u8; 32];
    store_octets(
        &mut out,
        0,
        vreinterpretq_u8_u32(vaddq_u32(s[0][0], start[0])),
    );
    store_octets(
        &mut out,
        16,
        vreinterpretq_u8_u32(vaddq_u32(s[0][1], start[1])),
    );
    out
}

pub(crate) fn xor_keystream(
    key: &[u32; KEY_WORDS],
    counter: u32,
    nonce: &[u32; NONCE_WORDS],
    buffer: &mut [u8],
) {
    // SAFETY: every aarch64 CPU has NEON, and the build enables it, the only feature
    // `xor_keystream_neon` needs.
    unsafe { xor_keystream_neon(key, counter, nonce, buffer) }
}

pub(crate) fn first_half_block(
    key: &[u32; KEY_WORDS],
    counter: u32,
    nonce: &[u32; NONCE_WORDS],
) -> [u8; 32] {
    // SAFETY: every aarch64 CPU has NEON, and the build enables it, the only feature
    // `first_half_block_neon` needs.
    unsafe { first_half_block_neon(key, counter, nonce) }
}

#[cfg(kani)]
mod proofs {
    use core::arch::aarch64::{uint8x16_t, uint32x4_t};

    use super::{
        KEY_WORDS, NONCE_WORDS, Rows, first_half_block, holds_row, load_octets, store_octets,
        xor_keystream,
    };

    const KEY: [u32; KEY_WORDS] = [1, 2, 3, 4, 5, 6, 7, 8];
    const NONCE: [u32; NONCE_WORDS] = [9, 10, 11];

    #[expect(
        unsafe_code,
        reason = "both types are 16 octets and every bit pattern is valid"
    )]
    fn octets(v: uint8x16_t) -> [u8; 16] {
        // SAFETY: both types are 16 octets and every bit pattern is valid for each.
        unsafe { core::mem::transmute::<uint8x16_t, [u8; 16]>(v) }
    }

    #[expect(
        unsafe_code,
        reason = "both types are 16 octets and every bit pattern is valid"
    )]
    fn table(o: [u8; 16]) -> uint8x16_t {
        // SAFETY: as in `octets`.
        unsafe { core::mem::transmute::<[u8; 16], uint8x16_t>(o) }
    }

    #[expect(
        unsafe_code,
        reason = "both types are 16 octets and every bit pattern is valid"
    )]
    fn words(v: uint32x4_t) -> [u32; 4] {
        // SAFETY: as in `octets`.
        unsafe { core::mem::transmute::<uint32x4_t, [u32; 4]>(v) }
    }

    #[expect(
        unsafe_code,
        reason = "both types are 16 octets and every bit pattern is valid"
    )]
    fn register(w: [u32; 4]) -> uint32x4_t {
        // SAFETY: as in `octets`.
        unsafe { core::mem::transmute::<[u32; 4], uint32x4_t>(w) }
    }

    fn tbl(t: uint8x16_t, idx: uint8x16_t) -> uint8x16_t {
        let t = octets(t);
        table(octets(idx).map(|i| if i < 16 { t[usize::from(i)] } else { 0 }))
    }

    fn sri<const N: i32>(a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
        let n = N.cast_unsigned();
        let mask = u32::MAX.checked_shr(n).unwrap_or(0);
        let ([a0, a1, a2, a3], [b0, b1, b2, b3]) = (words(a), words(b));
        let f = |a: u32, b: u32| (a & !mask) | b.checked_shr(n).unwrap_or(0);
        register([f(a0, b0), f(a1, b1), f(a2, b2), f(a3, b3)])
    }

    fn add(a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
        let ([a0, a1, a2, a3], [b0, b1, b2, b3]) = (words(a), words(b));
        register([
            a0.wrapping_add(b0),
            a1.wrapping_add(b1),
            a2.wrapping_add(b2),
            a3.wrapping_add(b3),
        ])
    }

    fn any_rounds<const N: usize>(s: &mut [Rows; N]) {
        let mut k = 0;
        // Bound: `N` blocks.
        while k < N {
            s[k] = [
                register(kani::any()),
                register(kani::any()),
                register(kani::any()),
                register(kani::any()),
            ];
            k += 1;
        }
    }

    #[kani::proof]
    fn a_row_in_its_slice_loads_and_stores() {
        let input: [u8; 40] = kani::any();
        let mut output: [u8; 40] = kani::any();
        let len: usize = kani::any();
        kani::assume(len <= 40);
        let at: usize = kani::any();
        kani::assume(holds_row(len, at));
        // SAFETY: the build enables NEON, the only feature either function needs.
        #[expect(unsafe_code, reason = "calls #[target_feature] functions")]
        unsafe {
            store_octets(&mut output[..len], at, load_octets(&input[..len], at));
        }
        assert_eq!(output[at], input[at]);
        assert_eq!(output[at + 15], input[at + 15]);
        kani::cover!(at + 16 == len);
    }

    #[kani::proof]
    #[kani::unwind(66)]
    #[kani::stub(core::arch::aarch64::vaddq_u32, add)]
    #[kani::stub(super::rounds, any_rounds)]
    fn the_keystream_stays_in_its_buffer() {
        let mut buffer: [u8; 321] = kani::any();
        let len: usize = kani::any();
        kani::assume(len <= 321);
        xor_keystream(&KEY, 1, &NONCE, &mut buffer[..len]);
        kani::cover!(len == 321);
    }

    #[kani::proof]
    #[kani::unwind(66)]
    #[kani::stub(core::arch::aarch64::vaddq_u32, add)]
    #[kani::stub(core::arch::aarch64::vqtbl1q_u8, tbl)]
    #[kani::stub(core::arch::aarch64::vsriq_n_u32, sri)]
    fn the_first_half_block_stays_in_bounds() {
        let _ = first_half_block(&KEY, 0, &NONCE);
    }
}
