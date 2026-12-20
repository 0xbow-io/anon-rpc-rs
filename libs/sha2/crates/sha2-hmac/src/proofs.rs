use core::arch::aarch64::{uint32x4_t, uint64x2_t};

use crate::hw::aarch64;

fn any_words() -> uint32x4_t {
    let words: [u32; 4] = kani::any();
    #[expect(
        unsafe_code,
        reason = "a `uint32x4_t` and a `[u32; 4]` have the same size and bits"
    )]
    // SAFETY: both types are 16 bytes and every bit pattern is valid for each.
    unsafe {
        core::mem::transmute::<[u32; 4], uint32x4_t>(words)
    }
}

fn any_pair() -> uint64x2_t {
    let words: [u64; 2] = kani::any();
    #[expect(
        unsafe_code,
        reason = "a `uint64x2_t` and a `[u64; 2]` have the same size and bits"
    )]
    // SAFETY: both types are 16 bytes and every bit pattern is valid for each.
    unsafe {
        core::mem::transmute::<[u64; 2], uint64x2_t>(words)
    }
}

fn words_of_two(_: uint32x4_t, _: uint32x4_t) -> uint32x4_t {
    any_words()
}

fn words_of_three(_: uint32x4_t, _: uint32x4_t, _: uint32x4_t) -> uint32x4_t {
    any_words()
}

fn pair_of_two(_: uint64x2_t, _: uint64x2_t) -> uint64x2_t {
    any_pair()
}

fn pair_of_three(_: uint64x2_t, _: uint64x2_t, _: uint64x2_t) -> uint64x2_t {
    any_pair()
}

const BLOCKS_MAX: usize = 2;

#[kani::proof]
#[kani::unwind(6)]
#[kani::stub(core::arch::aarch64::vaddq_u32, words_of_two)]
#[kani::stub(core::arch::aarch64::vsha256hq_u32, words_of_three)]
#[kani::stub(core::arch::aarch64::vsha256h2q_u32, words_of_three)]
#[kani::stub(core::arch::aarch64::vsha256su0q_u32, words_of_two)]
#[kani::stub(core::arch::aarch64::vsha256su1q_u32, words_of_three)]
fn sha256_compress_stays_in_bounds() {
    let data: [u8; 64 * BLOCKS_MAX] = kani::any();
    let blocks: usize = kani::any();
    kani::assume(blocks <= BLOCKS_MAX);
    aarch64::sha256_compress(&mut kani::any(), &data[..64 * blocks]);
}

#[kani::proof]
#[kani::unwind(6)]
#[kani::stub(core::arch::aarch64::vaddq_u32, words_of_two)]
#[kani::stub(core::arch::aarch64::vsha256hq_u32, words_of_three)]
#[kani::stub(core::arch::aarch64::vsha256h2q_u32, words_of_three)]
#[kani::stub(core::arch::aarch64::vsha256su0q_u32, words_of_two)]
#[kani::stub(core::arch::aarch64::vsha256su1q_u32, words_of_three)]
fn sha256_compress_pair_stays_in_bounds() {
    let (a, b): ([u8; 64], [u8; 64]) = (kani::any(), kani::any());
    aarch64::sha256_compress_pair(&mut kani::any(), &a, &mut kani::any(), &b);
}

const CHAIN_MAX: u32 = 2;

#[kani::proof]
#[kani::unwind(6)]
#[kani::stub(core::arch::aarch64::vaddq_u32, words_of_two)]
#[kani::stub(core::arch::aarch64::vsha256hq_u32, words_of_three)]
#[kani::stub(core::arch::aarch64::vsha256h2q_u32, words_of_three)]
#[kani::stub(core::arch::aarch64::vsha256su0q_u32, words_of_two)]
#[kani::stub(core::arch::aarch64::vsha256su1q_u32, words_of_three)]
fn sha256_hmac_chain_stays_in_bounds() {
    let count: u32 = kani::any();
    kani::assume(count <= CHAIN_MAX);
    aarch64::sha256_hmac_chain(
        &kani::any(),
        &kani::any(),
        &kani::any(),
        &kani::any(),
        count,
    );
}

#[kani::proof]
#[kani::unwind(6)]
#[kani::stub(core::arch::aarch64::vaddq_u64, pair_of_two)]
#[kani::stub(core::arch::aarch64::vsha512hq_u64, pair_of_three)]
#[kani::stub(core::arch::aarch64::vsha512h2q_u64, pair_of_three)]
#[kani::stub(core::arch::aarch64::vsha512su0q_u64, pair_of_two)]
#[kani::stub(core::arch::aarch64::vsha512su1q_u64, pair_of_three)]
fn sha512_compress_stays_in_bounds() {
    let data: [u8; 128 * BLOCKS_MAX] = kani::any();
    let blocks: usize = kani::any();
    kani::assume(blocks <= BLOCKS_MAX);
    aarch64::sha512_compress(&mut kani::any(), &data[..128 * blocks]);
}

#[kani::proof]
#[kani::unwind(6)]
#[kani::stub(core::arch::aarch64::vaddq_u64, pair_of_two)]
#[kani::stub(core::arch::aarch64::vsha512hq_u64, pair_of_three)]
#[kani::stub(core::arch::aarch64::vsha512h2q_u64, pair_of_three)]
#[kani::stub(core::arch::aarch64::vsha512su0q_u64, pair_of_two)]
#[kani::stub(core::arch::aarch64::vsha512su1q_u64, pair_of_three)]
fn sha512_compress_pair_stays_in_bounds() {
    let (a, b): ([u8; 128], [u8; 128]) = (kani::any(), kani::any());
    aarch64::sha512_compress_pair(&mut kani::any(), &a, &mut kani::any(), &b);
}

#[kani::proof]
#[kani::unwind(10)]
#[kani::stub(core::arch::aarch64::vaddq_u32, words_of_two)]
#[kani::stub(core::arch::aarch64::vsha256hq_u32, words_of_three)]
#[kani::stub(core::arch::aarch64::vsha256h2q_u32, words_of_three)]
#[kani::stub(core::arch::aarch64::vsha256su0q_u32, words_of_two)]
#[kani::stub(core::arch::aarch64::vsha256su1q_u32, words_of_three)]
fn sha256_hmac_tail_stays_in_bounds() {
    let used: usize = kani::any();
    kani::assume(used < 64 - 8);
    aarch64::sha256_hmac_tail(&kani::any(), &kani::any(), &kani::any(), used, kani::any());
}
