use core::arch::aarch64::{
    __crc32b, __crc32d, uint8x16_t, vaddq_u32, vaddvq_u32, vaddw_high_u8, vaddw_u8, vdupq_n_u16,
    vdupq_n_u32, vget_low_u8, vget_low_u16, vld1q_u8, vmlal_high_u16, vmlal_u16, vmovl_high_u8,
    vmovl_u8, vpadalq_u8, vpadalq_u16, vpaddlq_u8, vshlq_n_u32,
};

use crate::adler32::{MODULUS, RUN_BYTES};
use crate::crc32::lanes::{LANE_BYTES, skip_lane};

const BLOCK_BYTES: usize = 32;
const RUN_BLOCKS: usize = RUN_BYTES / BLOCK_BYTES;
const WORD_BYTES: usize = 8;
const LANE_WORDS: usize = LANE_BYTES / WORD_BYTES;
const _: () = assert!(RUN_BLOCKS >= 1);
const _: () = assert!(RUN_BLOCKS * BLOCK_BYTES <= RUN_BYTES);
const _: () = assert!(LANE_BYTES.is_multiple_of(WORD_BYTES));
const _: () = assert!(WORD_BYTES == u64::BITS as usize / 8);
const VECTOR_BYTES: usize = 16;
const ADLER_WEIGHTS: [[u8; VECTOR_BYTES]; 2] = [
    [
        32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17,
    ],
    [16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1],
];
const _: () = assert!(ADLER_WEIGHTS.len() * VECTOR_BYTES == BLOCK_BYTES);
#[expect(
    clippy::indexing_slicing,
    reason = "const evaluation checks every index"
)]
const _: () = {
    let mut at = 0;
    // Bound: `at` rises by one each pass up to the block's bytes.
    while at < BLOCK_BYTES {
        assert!(ADLER_WEIGHTS[at / VECTOR_BYTES][at % VECTOR_BYTES] as usize == BLOCK_BYTES - at);
        at += 1;
    }
};

fn crc_available() -> bool {
    #[cfg(target_feature = "crc")]
    {
        true
    }
    #[cfg(all(not(target_feature = "crc"), feature = "std"))]
    {
        std::arch::is_aarch64_feature_detected!("crc")
    }
    #[cfg(all(not(target_feature = "crc"), not(feature = "std")))]
    {
        false
    }
}

pub(super) fn crc32(crc: &mut u32, bytes: &[u8]) -> bool {
    if !crc_available() {
        return false;
    }
    // SAFETY: `crc_available` holds, so the CPU has the CRC32 instructions the kernel enables.
    // The kernel takes plain references and reads no memory through pointers.
    *crc = unsafe { crc32_kernel(*crc, bytes) };
    true
}

#[target_feature(enable = "crc")]
fn crc32_kernel(mut crc: u32, bytes: &[u8]) -> u32 {
    let (blocks, rest) = bytes.as_chunks::<{ 3 * LANE_BYTES }>();
    for block in blocks {
        crc = crc32_block(crc, block);
    }
    let (words, rest) = rest.as_chunks::<WORD_BYTES>();
    for word in words {
        crc = __crc32d(crc, u64::from_le_bytes(*word));
    }
    for &byte in rest {
        crc = __crc32b(crc, byte);
    }
    crc
}

#[target_feature(enable = "crc")]
fn crc32_block(crc: u32, block: &[u8; 3 * LANE_BYTES]) -> u32 {
    crc32_words(crc, block.as_chunks::<WORD_BYTES>().0)
}

#[target_feature(enable = "crc")]
#[expect(
    clippy::indexing_slicing,
    reason = "`at` stays below a lane's words, so each index stays below the block's words"
)]
fn crc32_words(crc: u32, words: &[[u8; WORD_BYTES]]) -> u32 {
    assert!(
        words.len() == 3 * LANE_WORDS,
        "a block holds three lanes of words"
    );
    let (mut crc, mut one, mut two) = (crc, 0, 0);
    let mut at = 0;
    // Bound: `at` rises by one each pass up to a lane's words.
    while at < LANE_WORDS {
        crc = __crc32d(crc, u64::from_le_bytes(words[at]));
        one = __crc32d(one, u64::from_le_bytes(words[LANE_WORDS + at]));
        two = __crc32d(two, u64::from_le_bytes(words[2 * LANE_WORDS + at]));
        at += 1;
    }
    crc = skip_lane(crc) ^ one;
    skip_lane(crc) ^ two
}

pub(super) fn adler32(check: &mut u32, bytes: &[u8]) -> usize {
    // SAFETY: the module is built only when the target enables `neon`, the one feature the
    // kernel enables. The kernel takes plain references and reads memory through a pointer only
    // in `load_bytes`.
    unsafe { adler32_kernel(check, bytes) }
}

#[target_feature(enable = "neon")]
fn adler32_kernel(check: &mut u32, bytes: &[u8]) -> usize {
    let (blocks, _) = bytes.as_chunks::<BLOCK_BYTES>();
    *check = adler32_blocks(*check, blocks);
    blocks.len() * BLOCK_BYTES
}

#[target_feature(enable = "neon")]
fn adler32_blocks(check: u32, blocks: &[[u8; BLOCK_BYTES]]) -> u32 {
    let modulus = u64::from(MODULUS);
    let (mut low, mut high) = (u64::from(check & 0xffff), u64::from(check >> 16));
    let mut rest = blocks;
    // Bound: each pass takes up to `RUN_BLOCKS` blocks, and at least one, until none are left.
    while !rest.is_empty() {
        let (run, after) = rest.split_at(rest.len().min(RUN_BLOCKS));
        rest = after;
        let (total, weighted) = adler32_run(run);
        let count = u64::try_from(BLOCK_BYTES * run.len()).unwrap_or(0);
        high = (high + count * low + u64::from(weighted)) % modulus;
        low = (low + u64::from(total)) % modulus;
    }
    u32::try_from(high << 16 | low).unwrap_or(0)
}

#[target_feature(enable = "neon")]
#[expect(
    clippy::indexing_slicing,
    reason = "a block holds two vectors, and the weights two halves"
)]
fn adler32_run(run: &[[u8; BLOCK_BYTES]]) -> (u32, u32) {
    let (mut earlier, mut ahead) = (vdupq_n_u32(0), vdupq_n_u32(0));
    let (mut column0, mut column1) = (vdupq_n_u16(0), vdupq_n_u16(0));
    let (mut column2, mut column3) = (vdupq_n_u16(0), vdupq_n_u16(0));
    for block in run {
        let halves = block.as_chunks::<VECTOR_BYTES>().0;
        let (a, b) = (load_bytes(&halves[0]), load_bytes(&halves[1]));
        ahead = vaddq_u32(ahead, earlier);
        earlier = vpadalq_u16(earlier, vpadalq_u8(vpaddlq_u8(a), b));
        column0 = vaddw_u8(column0, vget_low_u8(a));
        column1 = vaddw_high_u8(column1, a);
        column2 = vaddw_u8(column2, vget_low_u8(b));
        column3 = vaddw_high_u8(column3, b);
    }
    let (first, second) = (load_bytes(&ADLER_WEIGHTS[0]), load_bytes(&ADLER_WEIGHTS[1]));
    let (weight0, weight1) = (vmovl_u8(vget_low_u8(first)), vmovl_high_u8(first));
    let (weight2, weight3) = (vmovl_u8(vget_low_u8(second)), vmovl_high_u8(second));
    let mut weighted = vshlq_n_u32::<5>(ahead);
    weighted = vmlal_u16(weighted, vget_low_u16(column0), vget_low_u16(weight0));
    weighted = vmlal_high_u16(weighted, column0, weight0);
    weighted = vmlal_u16(weighted, vget_low_u16(column1), vget_low_u16(weight1));
    weighted = vmlal_high_u16(weighted, column1, weight1);
    weighted = vmlal_u16(weighted, vget_low_u16(column2), vget_low_u16(weight2));
    weighted = vmlal_high_u16(weighted, column2, weight2);
    weighted = vmlal_u16(weighted, vget_low_u16(column3), vget_low_u16(weight3));
    weighted = vmlal_high_u16(weighted, column3, weight3);
    (vaddvq_u32(earlier), vaddvq_u32(weighted))
}

#[target_feature(enable = "neon")]
fn load_bytes(bytes: &[u8; VECTOR_BYTES]) -> uint8x16_t {
    // SAFETY: `bytes` is 16 readable bytes, and `vld1q_u8` reads 16 bytes with no alignment
    // requirement.
    unsafe { vld1q_u8(bytes.as_ptr()) }
}

#[cfg(kani)]
mod proofs;
