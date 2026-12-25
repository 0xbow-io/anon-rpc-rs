use core::arch::wasm32::{
    u16x8, u16x8_add, u16x8_extadd_pairwise_u8x16, u16x8_extend_high_u8x16, u16x8_extend_low_u8x16,
    u16x8_splat, u32x4_add, u32x4_extadd_pairwise_u16x8, u32x4_extmul_high_u16x8,
    u32x4_extmul_low_u16x8, u32x4_extract_lane, u32x4_shl, u32x4_splat, u64x2, v128,
};

use crate::adler32::{MODULUS, RUN_BYTES};

const BLOCK_BYTES: usize = 32;
const BLOCK_SHIFT: u32 = BLOCK_BYTES.trailing_zeros();
const VECTOR_BYTES: usize = 16;
const COLUMN_LANES: usize = 8;
const COLUMNS: usize = BLOCK_BYTES / COLUMN_LANES;
const RUN_BLOCKS: usize = RUN_BYTES / BLOCK_BYTES;
const BLOCK_WEIGHT_MAX: u16 = 32;
const _: () = assert!(BLOCK_WEIGHT_MAX as usize == BLOCK_BYTES);
const _: () = assert!(1 << BLOCK_SHIFT == BLOCK_BYTES);
const _: () = assert!(2 * VECTOR_BYTES == BLOCK_BYTES);
const _: () = assert!(COLUMNS * COLUMN_LANES == BLOCK_BYTES);
const _: () = assert!(RUN_BLOCKS >= 1);
const _: () = assert!(RUN_BLOCKS * BLOCK_BYTES <= RUN_BYTES);
const _: () = assert!(255 * RUN_BLOCKS <= u16::MAX as usize);
const WEIGHTS: [[u16; COLUMN_LANES]; COLUMNS] = weights();

#[expect(
    clippy::indexing_slicing,
    reason = "const evaluation checks every index"
)]
const fn weights() -> [[u16; COLUMN_LANES]; COLUMNS] {
    let mut weights = [[0; COLUMN_LANES]; COLUMNS];
    let (mut at, mut weight) = (0, BLOCK_WEIGHT_MAX);
    // Bound: `at` rises by one each pass up to the block's bytes.
    while at < BLOCK_BYTES {
        weights[at / COLUMN_LANES][at % COLUMN_LANES] = weight;
        at += 1;
        weight -= 1;
    }
    weights
}

pub(super) fn adler32(check: &mut u32, bytes: &[u8]) -> usize {
    let (blocks, _) = bytes.as_chunks::<BLOCK_BYTES>();
    *check = blocks_sums(*check, blocks);
    blocks.len() * BLOCK_BYTES
}

fn blocks_sums(check: u32, blocks: &[[u8; BLOCK_BYTES]]) -> u32 {
    let modulus = u64::from(MODULUS);
    let (mut low, mut high) = (u64::from(check & 0xffff), u64::from(check >> 16));
    let mut rest = blocks;
    // Bound: each pass takes up to `RUN_BLOCKS` blocks, and at least one, until none are left.
    while !rest.is_empty() {
        let (run, after) = rest.split_at(rest.len().min(RUN_BLOCKS));
        rest = after;
        let (total, weighted) = run_sums(run);
        let count = u64::try_from(BLOCK_BYTES * run.len()).unwrap_or(0);
        high = (high + count * low + u64::from(weighted)) % modulus;
        low = (low + u64::from(total)) % modulus;
    }
    u32::try_from(high << 16 | low).unwrap_or(0)
}

#[expect(
    clippy::indexing_slicing,
    reason = "a block holds two vectors, and the weights four columns"
)]
fn run_sums(run: &[[u8; BLOCK_BYTES]]) -> (u32, u32) {
    assert!(run.len() <= RUN_BLOCKS, "a run fits the sums' bound");
    let (mut earlier, mut ahead) = (u32x4_splat(0), u32x4_splat(0));
    let (mut column0, mut column1) = (u16x8_splat(0), u16x8_splat(0));
    let (mut column2, mut column3) = (u16x8_splat(0), u16x8_splat(0));
    for block in run {
        let halves = block.as_chunks::<VECTOR_BYTES>().0;
        let (a, b) = (load(&halves[0]), load(&halves[1]));
        ahead = u32x4_add(ahead, earlier);
        let pairs = u16x8_add(
            u16x8_extadd_pairwise_u8x16(a),
            u16x8_extadd_pairwise_u8x16(b),
        );
        earlier = u32x4_add(earlier, u32x4_extadd_pairwise_u16x8(pairs));
        column0 = u16x8_add(column0, u16x8_extend_low_u8x16(a));
        column1 = u16x8_add(column1, u16x8_extend_high_u8x16(a));
        column2 = u16x8_add(column2, u16x8_extend_low_u8x16(b));
        column3 = u16x8_add(column3, u16x8_extend_high_u8x16(b));
    }
    let mut weighted = u32x4_shl(ahead, BLOCK_SHIFT);
    weighted = weigh(weighted, column0, vector_u16(WEIGHTS[0]));
    weighted = weigh(weighted, column1, vector_u16(WEIGHTS[1]));
    weighted = weigh(weighted, column2, vector_u16(WEIGHTS[2]));
    weighted = weigh(weighted, column3, vector_u16(WEIGHTS[3]));
    (lanes_sum(earlier), lanes_sum(weighted))
}

fn weigh(weighted: v128, column: v128, weight: v128) -> v128 {
    let weighted = u32x4_add(weighted, u32x4_extmul_low_u16x8(column, weight));
    u32x4_add(weighted, u32x4_extmul_high_u16x8(column, weight))
}

fn load(bytes: &[u8; VECTOR_BYTES]) -> v128 {
    let (low, high) = bytes.split_at(VECTOR_BYTES / 2);
    let word = |half: &[u8]| u64::from_le_bytes(half.try_into().unwrap_or_default());
    u64x2(word(low), word(high))
}

fn vector_u16(lanes: [u16; COLUMN_LANES]) -> v128 {
    let [l0, l1, l2, l3, l4, l5, l6, l7] = lanes;
    u16x8(l0, l1, l2, l3, l4, l5, l6, l7)
}

fn lanes_sum(vector: v128) -> u32 {
    u32x4_extract_lane::<0>(vector)
        .wrapping_add(u32x4_extract_lane::<1>(vector))
        .wrapping_add(u32x4_extract_lane::<2>(vector))
        .wrapping_add(u32x4_extract_lane::<3>(vector))
}
