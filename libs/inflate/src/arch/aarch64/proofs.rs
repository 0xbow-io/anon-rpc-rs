use core::arch::aarch64::{uint8x8_t, uint8x16_t, uint16x4_t, uint16x8_t, uint32x4_t};

use super::{BLOCK_BYTES, LANE_BYTES, adler32, crc32, load_bytes};

const CRC_BYTES_MAX: usize = 3 * LANE_BYTES + 15;
const CRC_TAIL_BYTES_MAX: usize = 63;
const ADLER_BYTES_MAX: usize = 3 * BLOCK_BYTES + 31;

fn crc_of_word(_: u32, _: u64) -> u32 {
    kani::any()
}

fn crc_of_byte(_: u32, _: u8) -> u32 {
    kani::any()
}

fn any_answer() -> bool {
    kani::any()
}

#[kani::proof]
#[kani::unwind(10)]
#[kani::stub(super::crc_available, any_answer)]
#[kani::stub(core::arch::aarch64::__crc32d, crc_of_word)]
#[kani::stub(core::arch::aarch64::__crc32b, crc_of_byte)]
fn crc32_tail_stays_in_bounds() {
    let data: [u8; CRC_TAIL_BYTES_MAX] = kani::any();
    let length: usize = kani::any();
    kani::assume(length <= CRC_TAIL_BYTES_MAX);
    crc32(&mut kani::any(), &data[..length]);
}

#[kani::proof]
#[kani::unwind(70)]
#[kani::stub(super::crc_available, any_answer)]
#[kani::stub(core::arch::aarch64::__crc32d, crc_of_word)]
#[kani::stub(core::arch::aarch64::__crc32b, crc_of_byte)]
fn crc32_block_stays_in_bounds() {
    let data: [u8; CRC_BYTES_MAX] = kani::any();
    crc32(&mut kani::any(), &data);
}

fn any_halves() -> uint16x8_t {
    let halves: [u16; 8] = kani::any();
    // SAFETY: both types are 16 bytes and every bit pattern is valid for each.
    unsafe { core::mem::transmute::<[u16; 8], uint16x8_t>(halves) }
}

fn any_words() -> uint32x4_t {
    let words: [u32; 4] = kani::any();
    // SAFETY: both types are 16 bytes and every bit pattern is valid for each.
    unsafe { core::mem::transmute::<[u32; 4], uint32x4_t>(words) }
}

fn halves_of_bytes(_: uint8x16_t) -> uint16x8_t {
    any_halves()
}

fn halves_of_low_bytes(_: uint8x8_t) -> uint16x8_t {
    any_halves()
}

fn halves_of_halves_and_low_bytes(_: uint16x8_t, _: uint8x8_t) -> uint16x8_t {
    any_halves()
}

fn halves_of_halves_and_bytes(_: uint16x8_t, _: uint8x16_t) -> uint16x8_t {
    any_halves()
}

fn words_of_words_and_halves(_: uint32x4_t, _: uint16x8_t) -> uint32x4_t {
    any_words()
}

fn words_of_two(_: uint32x4_t, _: uint32x4_t) -> uint32x4_t {
    any_words()
}

fn words_of_quarters(_: uint32x4_t, _: uint16x4_t, _: uint16x4_t) -> uint32x4_t {
    any_words()
}

fn words_of_halves(_: uint32x4_t, _: uint16x8_t, _: uint16x8_t) -> uint32x4_t {
    any_words()
}

fn sum_of_words(_: uint32x4_t) -> u32 {
    kani::any()
}

#[kani::proof]
#[kani::unwind(8)]
#[kani::stub(core::arch::aarch64::vpaddlq_u8, halves_of_bytes)]
#[kani::stub(core::arch::aarch64::vpadalq_u8, halves_of_halves_and_bytes)]
#[kani::stub(core::arch::aarch64::vpadalq_u16, words_of_words_and_halves)]
#[kani::stub(core::arch::aarch64::vaddq_u32, words_of_two)]
#[kani::stub(core::arch::aarch64::vmlal_u16, words_of_quarters)]
#[kani::stub(core::arch::aarch64::vmlal_high_u16, words_of_halves)]
#[kani::stub(core::arch::aarch64::vaddvq_u32, sum_of_words)]
#[kani::stub(core::arch::aarch64::vaddw_u8, halves_of_halves_and_low_bytes)]
#[kani::stub(core::arch::aarch64::vaddw_high_u8, halves_of_halves_and_bytes)]
#[kani::stub(core::arch::aarch64::vmovl_u8, halves_of_low_bytes)]
#[kani::stub(core::arch::aarch64::vmovl_high_u8, halves_of_bytes)]
fn adler32_stays_in_bounds() {
    let data: [u8; ADLER_BYTES_MAX] = kani::any();
    let length: usize = kani::any();
    kani::assume(length <= ADLER_BYTES_MAX);
    let done = adler32(&mut kani::any(), &data[..length]);
    assert!(done <= length);
    assert!(length - done < BLOCK_BYTES);
}

#[kani::proof]
fn load_reads_its_bytes() {
    let bytes: [u8; 16] = kani::any();
    // SAFETY: the target enables `neon`, the one feature `load_bytes` enables.
    let loaded = unsafe { load_bytes(&bytes) };
    // SAFETY: both types are 16 bytes and every bit pattern is valid for each.
    let read = unsafe { core::mem::transmute::<uint8x16_t, [u8; 16]>(loaded) };
    assert_eq!(read, bytes);
}
