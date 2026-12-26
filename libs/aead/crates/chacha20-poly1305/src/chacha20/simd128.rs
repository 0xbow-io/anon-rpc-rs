use core::arch::wasm32::{
    i8x16_shuffle, i32x4_shuffle, u32x4, u32x4_add, u32x4_shl, u32x4_shr, u64x2,
    u64x2_extract_lane, v128, v128_or, v128_xor,
};

use super::{BLOCK_BYTES, DOUBLE_ROUNDS, KEY_WORDS, NONCE_WORDS};

const LANES: usize = 4;
const STEP: u32 = 4;
const _: () = assert!(STEP as usize == LANES, "the counter step is the lane count");

type Rows = [v128; 4];

const COUNTER_STEPS: [u32; LANES] = [0, 1, 2, 3];

#[expect(
    clippy::cast_possible_truncation,
    reason = "each cast takes a lane's 64 bits"
)]
#[expect(
    clippy::indexing_slicing,
    reason = "`Wasm32.load_spec` and `Wasm32.xor_rows_spec` prove the row in bounds"
)]
fn load(octets: &[u8], at: usize) -> v128 {
    let mut row = [0; 16];
    row.copy_from_slice(&octets[at..at + 16]);
    let row = u128::from_le_bytes(row);
    u64x2(row as u64, (row >> 64) as u64)
}

#[expect(
    clippy::indexing_slicing,
    reason = "`Wasm32.store_spec` and `Wasm32.xor_rows_spec` prove the row in bounds"
)]
fn store(octets: &mut [u8], at: usize, row: v128) {
    let low = u128::from(u64x2_extract_lane::<0>(row));
    let high = u128::from(u64x2_extract_lane::<1>(row));
    octets[at..at + 16].copy_from_slice(&(high << 64 | low).to_le_bytes());
}

#[inline]
fn rotate16(v: v128) -> v128 {
    i8x16_shuffle::<2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13>(v, v)
}

#[inline]
fn rotate8(v: v128) -> v128 {
    i8x16_shuffle::<3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10, 15, 12, 13, 14>(v, v)
}

#[inline]
fn rotate12(v: v128) -> v128 {
    v128_or(u32x4_shl(v, 12), u32x4_shr(v, 20))
}

#[inline]
fn rotate7(v: v128) -> v128 {
    v128_or(u32x4_shl(v, 7), u32x4_shr(v, 25))
}

#[inline]
fn quarter_rounds(s: &mut Rows) {
    s[0] = u32x4_add(s[0], s[1]);
    s[3] = rotate16(v128_xor(s[3], s[0]));
    s[2] = u32x4_add(s[2], s[3]);
    s[1] = rotate12(v128_xor(s[1], s[2]));
    s[0] = u32x4_add(s[0], s[1]);
    s[3] = rotate8(v128_xor(s[3], s[0]));
    s[2] = u32x4_add(s[2], s[3]);
    s[1] = rotate7(v128_xor(s[1], s[2]));
}

#[inline]
fn diagonalize(s: &mut Rows) {
    s[1] = i32x4_shuffle::<1, 2, 3, 0>(s[1], s[1]);
    s[2] = i32x4_shuffle::<2, 3, 0, 1>(s[2], s[2]);
    s[3] = i32x4_shuffle::<3, 0, 1, 2>(s[3], s[3]);
}

#[inline]
fn undiagonalize(s: &mut Rows) {
    s[1] = i32x4_shuffle::<3, 0, 1, 2>(s[1], s[1]);
    s[2] = i32x4_shuffle::<2, 3, 0, 1>(s[2], s[2]);
    s[3] = i32x4_shuffle::<1, 2, 3, 0>(s[3], s[3]);
}

#[inline]
fn input(key: &[u32; KEY_WORDS], counter: u32, nonce: &[u32; NONCE_WORDS]) -> Rows {
    let c = super::CONSTANTS;
    [
        u32x4(c[0], c[1], c[2], c[3]),
        u32x4(key[0], key[1], key[2], key[3]),
        u32x4(key[4], key[5], key[6], key[7]),
        u32x4(counter, nonce[0], nonce[1], nonce[2]),
    ]
}

#[expect(
    clippy::inline_always,
    reason = "measured: inlined into the pass, the rounds keep the rows in locals"
)]
#[inline(always)]
#[expect(
    clippy::indexing_slicing,
    reason = "`Wasm32.simd_rounds_spec` proves every index in bounds"
)]
fn rounds<const N: usize>(s: &mut [Rows; N]) {
    let mut round = 0;
    // Bound: `DOUBLE_ROUNDS` iterations.
    while round < DOUBLE_ROUNDS {
        let mut k = 0;
        // Bound: `N` blocks.
        while k < N {
            quarter_rounds(&mut s[k]);
            diagonalize(&mut s[k]);
            quarter_rounds(&mut s[k]);
            undiagonalize(&mut s[k]);
            k += 1;
        }
        round += 1;
    }
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "`Wasm32.xor_rows_spec` proves every index in bounds"
)]
fn xor_rows(chunk: &mut [u8], rounds: &Rows, start: &Rows) {
    let mut row = 0;
    // Bound: four rows.
    while row < 4 {
        let word = u32x4_add(rounds[row], start[row]);
        let text = load(chunk, 16 * row);
        store(chunk, 16 * row, v128_xor(text, word));
        row += 1;
    }
}

#[expect(
    clippy::inline_always,
    reason = "measured: inlined into the pass loop, the rows stay in locals"
)]
#[inline(always)]
#[expect(
    clippy::indexing_slicing,
    reason = "`Wasm32.xor_pass_spec` proves every index in bounds"
)]
fn xor_pass(
    key: &[u32; KEY_WORDS],
    counter: u32,
    nonce: &[u32; NONCE_WORDS],
    buffer: &mut [u8],
    at: usize,
) {
    let first = input(key, counter, nonce);
    let mut s = [first; LANES];
    let mut k = 0;
    // Bound: `LANES` blocks.
    while k < LANES {
        s[k][3] = u32x4_add(first[3], u32x4(COUNTER_STEPS[k], 0, 0, 0));
        k += 1;
    }
    let start = s;
    rounds(&mut s);
    k = 0;
    // Bound: `LANES` blocks.
    while k < LANES {
        let block = at + BLOCK_BYTES * k;
        xor_rows(&mut buffer[block..block + BLOCK_BYTES], &s[k], &start[k]);
        k += 1;
    }
}

pub(crate) fn xor_passes(
    key: &[u32; KEY_WORDS],
    counter: u32,
    nonce: &[u32; NONCE_WORDS],
    buffer: &mut [u8],
) -> usize {
    const PASS_BYTES: usize = LANES * BLOCK_BYTES;
    let len = buffer.len();
    let mut counter = counter;
    let mut offset = 0;
    // Bound: four blocks per iteration, at most `len / 256` iterations, bounded by the buffer.
    while len - offset >= PASS_BYTES {
        xor_pass(key, counter, nonce, buffer, offset);
        counter = counter.wrapping_add(STEP);
        offset += PASS_BYTES;
    }
    offset
}
