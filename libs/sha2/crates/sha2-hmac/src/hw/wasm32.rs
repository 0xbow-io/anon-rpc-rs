use core::arch::wasm32::{u64x2, v128};

use crate::sha256::SHA256_BLOCK_LEN;
use crate::sha512::SHA512_BLOCK_LEN;

#[inline]
pub(crate) const fn sha256_available() -> bool {
    true
}

#[inline]
pub(crate) const fn sha512_available() -> bool {
    true
}

#[inline(never)]
pub(crate) fn sha256_compress(state: &mut [u32; 8], data: &[u8]) {
    assert!(
        data.len().is_multiple_of(SHA256_BLOCK_LEN),
        "the compression takes whole blocks"
    );
    for block in data.as_chunks::<SHA256_BLOCK_LEN>().0 {
        sha256::compress_block(state, block);
    }
}

#[inline]
pub(crate) fn sha256_compress_words(state: &mut [u32; 8], words: &[u32; 16]) {
    sha256::compress_words(state, words);
}

#[inline(never)]
pub(crate) fn sha512_compress(state: &mut [u64; 8], data: &[u8]) {
    assert!(
        data.len().is_multiple_of(SHA512_BLOCK_LEN),
        "the compression takes whole blocks"
    );
    for block in data.as_chunks::<SHA512_BLOCK_LEN>().0 {
        sha512::compress_block(state, block);
    }
}

#[inline]
#[expect(
    clippy::cast_possible_truncation,
    reason = "each cast takes the bits of one half"
)]
#[expect(
    clippy::indexing_slicing,
    reason = "`Simd256.load_words_spec` and `Simd512.load_words_spec` prove the range in bounds"
)]
fn load_bytes(block: &[u8], i: usize) -> v128 {
    let mut bytes = [0; 16];
    bytes.copy_from_slice(&block[16 * i..16 * i + 16]);
    let bits = u128::from_le_bytes(bytes);
    u64x2(bits as u64, (bits >> 64) as u64)
}

mod sha256 {
    use core::arch::wasm32::{
        i8x16_shuffle, u32x4, u32x4_add, u32x4_extract_lane, u32x4_shl, u32x4_shr, u32x4_shuffle,
        u64x2_shr, v128, v128_xor,
    };

    use super::load_bytes;
    use crate::sha256::{K, ROUNDS, SHA256_BLOCK_LEN, Vars, round};

    const ZERO: v128 = u32x4(0, 0, 0, 0);

    #[inline]
    fn load_words(block: &[u8], i: usize) -> v128 {
        let raw = load_bytes(block, i);
        i8x16_shuffle::<3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12>(raw, raw)
    }

    #[inline]
    fn small_sigma1_pair(doubled: v128) -> v128 {
        v128_xor(
            v128_xor(u64x2_shr(doubled, 17), u64x2_shr(doubled, 19)),
            u32x4_shr(doubled, 10),
        )
    }

    #[inline]
    fn small_sigma0(x: v128) -> v128 {
        let rotr7 = v128_xor(u32x4_shr(x, 7), u32x4_shl(x, 25));
        let rotr18 = v128_xor(u32x4_shr(x, 18), u32x4_shl(x, 14));
        v128_xor(v128_xor(rotr7, rotr18), u32x4_shr(x, 3))
    }

    #[inline]
    fn next_words(x0: v128, x1: v128, x2: v128, x3: v128) -> v128 {
        let w15 = u32x4_shuffle::<1, 2, 3, 4>(x0, x1);
        let w7 = u32x4_shuffle::<1, 2, 3, 4>(x2, x3);
        let partial = u32x4_add(u32x4_add(x0, w7), small_sigma0(w15));
        let low = small_sigma1_pair(u32x4_shuffle::<2, 2, 3, 3>(x3, x3));
        let first = u32x4_add(partial, u32x4_shuffle::<0, 2, 4, 4>(low, ZERO));
        let high = small_sigma1_pair(u32x4_shuffle::<0, 0, 1, 1>(first, first));
        u32x4_add(first, u32x4_shuffle::<4, 4, 0, 2>(high, ZERO))
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`Simd256.four_rounds_spec` proves the range in bounds"
    )]
    #[expect(
        clippy::inline_always,
        reason = "the rounds must inline at a constant `t`, or the variables go through memory"
    )]
    #[inline(always)]
    fn four_rounds(v: Vars, k: &[u32; ROUNDS], x: v128, t: usize) -> Vars {
        let kw = u32x4_add(x, u32x4(k[t], k[t + 1], k[t + 2], k[t + 3]));
        let v = round(v, u32x4_extract_lane::<0>(kw));
        let v = round(v, u32x4_extract_lane::<1>(kw));
        let v = round(v, u32x4_extract_lane::<2>(kw));
        round(v, u32x4_extract_lane::<3>(kw))
    }

    #[expect(
        clippy::inline_always,
        reason = "the rounds must inline at a constant `t`, or the variables go through memory"
    )]
    #[inline(always)]
    fn sixteen_rounds(v: Vars, k: &[u32; ROUNDS], x: [v128; 4], t: usize) -> (Vars, [v128; 4]) {
        let [x0, x1, x2, x3] = x;
        let v = four_rounds(v, k, x0, t);
        let x0 = next_words(x0, x1, x2, x3);
        let v = four_rounds(v, k, x1, t + 4);
        let x1 = next_words(x1, x2, x3, x0);
        let v = four_rounds(v, k, x2, t + 8);
        let x2 = next_words(x2, x3, x0, x1);
        let v = four_rounds(v, k, x3, t + 12);
        let x3 = next_words(x3, x0, x1, x2);
        (v, [x0, x1, x2, x3])
    }

    #[inline]
    pub(super) fn compress_block(state: &mut [u32; 8], block: &[u8; SHA256_BLOCK_LEN]) {
        let x = [
            load_words(block, 0),
            load_words(block, 1),
            load_words(block, 2),
            load_words(block, 3),
        ];
        compress_vectors(state, x);
    }

    #[inline]
    pub(super) fn compress_words(state: &mut [u32; 8], w: &[u32; 16]) {
        let x = [
            u32x4(w[0], w[1], w[2], w[3]),
            u32x4(w[4], w[5], w[6], w[7]),
            u32x4(w[8], w[9], w[10], w[11]),
            u32x4(w[12], w[13], w[14], w[15]),
        ];
        compress_vectors(state, x);
    }

    #[inline]
    fn compress_vectors(state: &mut [u32; 8], x: [v128; 4]) {
        let k = core::hint::black_box(&K);
        let v = Vars::new(state);
        let (v, x) = sixteen_rounds(v, k, x, 0);
        let (v, x) = sixteen_rounds(v, k, x, 16);
        let (v, x) = sixteen_rounds(v, k, x, 32);
        let [x0, x1, x2, x3] = x;
        let v = four_rounds(v, k, x0, 48);
        let v = four_rounds(v, k, x1, 52);
        let v = four_rounds(v, k, x2, 56);
        let v = four_rounds(v, k, x3, 60);
        v.add_to(state);
    }
}

mod sha512 {
    use core::arch::wasm32::{
        i8x16_shuffle, u64x2, u64x2_add, u64x2_extract_lane, u64x2_shl, u64x2_shr, u64x2_shuffle,
        v128, v128_xor,
    };

    use super::load_bytes;
    use crate::sha512::{K, ROUNDS, SHA512_BLOCK_LEN, Vars, round};

    #[inline]
    fn load_words(block: &[u8], i: usize) -> v128 {
        let raw = load_bytes(block, i);
        i8x16_shuffle::<7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8>(raw, raw)
    }

    #[inline]
    fn small_sigma0(x: v128) -> v128 {
        let rotr1 = v128_xor(u64x2_shr(x, 1), u64x2_shl(x, 63));
        let rotr8 = v128_xor(u64x2_shr(x, 8), u64x2_shl(x, 56));
        v128_xor(v128_xor(rotr1, rotr8), u64x2_shr(x, 7))
    }

    #[inline]
    fn small_sigma1(x: v128) -> v128 {
        let rotr19 = v128_xor(u64x2_shr(x, 19), u64x2_shl(x, 45));
        let rotr61 = v128_xor(u64x2_shr(x, 61), u64x2_shl(x, 3));
        v128_xor(v128_xor(rotr19, rotr61), u64x2_shr(x, 6))
    }

    #[inline]
    fn next_words(x0: v128, x1: v128, x4: v128, x5: v128, x7: v128) -> v128 {
        let w15 = u64x2_shuffle::<1, 2>(x0, x1);
        let w7 = u64x2_shuffle::<1, 2>(x4, x5);
        u64x2_add(
            u64x2_add(x0, w7),
            u64x2_add(small_sigma0(w15), small_sigma1(x7)),
        )
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`Simd512.two_rounds_spec` proves the range in bounds"
    )]
    #[expect(
        clippy::inline_always,
        reason = "the rounds must inline at a constant `t`, or the variables go through memory"
    )]
    #[inline(always)]
    fn two_rounds(v: Vars, k: &[u64; ROUNDS], x: v128, t: usize) -> Vars {
        let kw = u64x2_add(x, u64x2(k[t], k[t + 1]));
        let v = round(v, u64x2_extract_lane::<0>(kw));
        round(v, u64x2_extract_lane::<1>(kw))
    }

    #[expect(
        clippy::inline_always,
        reason = "the rounds must inline at a constant `t`, or the variables go through memory"
    )]
    #[inline(always)]
    fn sixteen_rounds(v: Vars, k: &[u64; ROUNDS], x: [v128; 8], t: usize) -> (Vars, [v128; 8]) {
        let [x0, x1, x2, x3, x4, x5, x6, x7] = x;
        let v = two_rounds(v, k, x0, t);
        let x0 = next_words(x0, x1, x4, x5, x7);
        let v = two_rounds(v, k, x1, t + 2);
        let x1 = next_words(x1, x2, x5, x6, x0);
        let v = two_rounds(v, k, x2, t + 4);
        let x2 = next_words(x2, x3, x6, x7, x1);
        let v = two_rounds(v, k, x3, t + 6);
        let x3 = next_words(x3, x4, x7, x0, x2);
        let v = two_rounds(v, k, x4, t + 8);
        let x4 = next_words(x4, x5, x0, x1, x3);
        let v = two_rounds(v, k, x5, t + 10);
        let x5 = next_words(x5, x6, x1, x2, x4);
        let v = two_rounds(v, k, x6, t + 12);
        let x6 = next_words(x6, x7, x2, x3, x5);
        let v = two_rounds(v, k, x7, t + 14);
        let x7 = next_words(x7, x0, x3, x4, x6);
        (v, [x0, x1, x2, x3, x4, x5, x6, x7])
    }

    #[inline]
    pub(super) fn compress_block(state: &mut [u64; 8], block: &[u8; SHA512_BLOCK_LEN]) {
        let x = [
            load_words(block, 0),
            load_words(block, 1),
            load_words(block, 2),
            load_words(block, 3),
            load_words(block, 4),
            load_words(block, 5),
            load_words(block, 6),
            load_words(block, 7),
        ];
        let k = core::hint::black_box(&K);
        let v = Vars::new(state);
        let (v, x) = sixteen_rounds(v, k, x, 0);
        let (v, x) = sixteen_rounds(v, k, x, 16);
        let (v, x) = sixteen_rounds(v, k, x, 32);
        let (v, x) = sixteen_rounds(v, k, x, 48);
        let [x0, x1, x2, x3, x4, x5, x6, x7] = x;
        let v = two_rounds(v, k, x0, 64);
        let v = two_rounds(v, k, x1, 66);
        let v = two_rounds(v, k, x2, 68);
        let v = two_rounds(v, k, x3, 70);
        let v = two_rounds(v, k, x4, 72);
        let v = two_rounds(v, k, x5, 74);
        let v = two_rounds(v, k, x6, 76);
        let v = two_rounds(v, k, x7, 78);
        v.add_to(state);
    }
}
