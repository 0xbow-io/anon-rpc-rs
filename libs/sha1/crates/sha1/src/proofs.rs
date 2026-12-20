use core::arch::aarch64::uint32x4_t;

use crate::{BLOCK_LEN, aarch64};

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

fn words_of_two(_: uint32x4_t, _: uint32x4_t) -> uint32x4_t {
    any_words()
}

fn words_of_three(_: uint32x4_t, _: uint32x4_t, _: uint32x4_t) -> uint32x4_t {
    any_words()
}

fn rounds(_: uint32x4_t, _: u32, _: uint32x4_t) -> uint32x4_t {
    any_words()
}

fn rotate(_: u32) -> u32 {
    kani::any()
}

const BLOCKS_MAX: usize = 2;

#[kani::proof]
#[kani::unwind(6)]
#[kani::stub(core::arch::aarch64::vaddq_u32, words_of_two)]
#[kani::stub(core::arch::aarch64::vsha1cq_u32, rounds)]
#[kani::stub(core::arch::aarch64::vsha1pq_u32, rounds)]
#[kani::stub(core::arch::aarch64::vsha1mq_u32, rounds)]
#[kani::stub(core::arch::aarch64::vsha1h_u32, rotate)]
#[kani::stub(core::arch::aarch64::vsha1su0q_u32, words_of_three)]
#[kani::stub(core::arch::aarch64::vsha1su1q_u32, words_of_two)]
fn compress_stays_in_bounds() {
    let data: [[u8; BLOCK_LEN]; BLOCKS_MAX] = kani::any();
    let blocks: usize = kani::any();
    kani::assume(blocks <= BLOCKS_MAX);
    aarch64::compress(&mut kani::any(), &data[..blocks]);
}
