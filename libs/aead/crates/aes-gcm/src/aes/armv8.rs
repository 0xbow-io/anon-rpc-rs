#![expect(
    unsafe_code,
    reason = "calls into target-feature functions and NEON loads"
)]

use core::arch::aarch64::{
    uint8x16_t, uint32x4_t, vaesdq_u8, vaeseq_u8, vaesimcq_u8, vaesmcq_u8, vdupq_laneq_u32,
    vdupq_n_u8, vdupq_n_u32, veorq_u8, veorq_u32, vextq_u32, vld1q_u8, vreinterpretq_u8_u32,
    vreinterpretq_u32_u8, vsetq_lane_u32, vshlq_n_u32, vsriq_n_u32, vst1q_u8,
};
use ct_wipe::Wipe;

use super::{Block, MAX_ROUND_KEYS};
use crate::ghash::pmull::{self, AGGREGATE};

pub(super) fn available() -> bool {
    #[cfg(target_feature = "aes")]
    {
        true
    }
    #[cfg(all(not(target_feature = "aes"), feature = "std"))]
    {
        std::arch::is_aarch64_feature_detected!("aes")
    }
    #[cfg(all(not(target_feature = "aes"), not(feature = "std")))]
    {
        false
    }
}

#[inline]
fn load(block: &Block) -> uint8x16_t {
    // SAFETY: `block` is 16 readable octets, and `vld1q_u8` has no alignment requirement.
    unsafe { vld1q_u8(block.as_ptr()) }
}

#[inline]
fn store(block: &mut Block, value: uint8x16_t) {
    // SAFETY: `block` is 16 writable octets, and `vst1q_u8` has no alignment requirement.
    unsafe { vst1q_u8(block.as_mut_ptr(), value) }
}

pub(crate) fn encrypt4(keys: &[Block; MAX_ROUND_KEYS], rounds: usize, blocks: &mut [Block; 4]) {
    assert!(
        available(),
        "the AES backend runs only where the CPU has the instructions"
    );
    // SAFETY: `available` found the `aes` feature, the only one `encrypt4_aes` enables.
    unsafe { encrypt4_aes(keys, rounds, blocks) }
}

#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`Armv8.encrypt4_aes_spec` proves every index in bounds"
)]
fn encrypt4_aes(keys: &[Block; MAX_ROUND_KEYS], rounds: usize, blocks: &mut [Block; 4]) {
    assert!(
        rounds == 10 || rounds == 14,
        "an Armv8 schedule holds a 16- or 32-octet key"
    );
    let mut rk = [vdupq_n_u8(0); MAX_ROUND_KEYS];
    let mut i = 0;
    // Bound: `rounds` is 10 or 14, asserted above.
    while i <= rounds {
        rk[i] = load(&keys[i]);
        i += 1;
    }
    let mut s = [
        load(&blocks[0]),
        load(&blocks[1]),
        load(&blocks[2]),
        load(&blocks[3]),
    ];
    let mut round = 0;
    // Bound: `rounds - 1` middle rounds, and `rounds` is at most 14.
    while round + 1 < rounds {
        s[0] = vaesmcq_u8(vaeseq_u8(s[0], rk[round]));
        s[1] = vaesmcq_u8(vaeseq_u8(s[1], rk[round]));
        s[2] = vaesmcq_u8(vaeseq_u8(s[2], rk[round]));
        s[3] = vaesmcq_u8(vaeseq_u8(s[3], rk[round]));
        round += 1;
    }
    let (last, key) = (rk[rounds - 1], rk[rounds]);
    store(&mut blocks[0], veorq_u8(vaeseq_u8(s[0], last), key));
    store(&mut blocks[1], veorq_u8(vaeseq_u8(s[1], last), key));
    store(&mut blocks[2], veorq_u8(vaeseq_u8(s[2], last), key));
    store(&mut blocks[3], veorq_u8(vaeseq_u8(s[3], last), key));
}

pub(crate) fn expand(key: &[u8]) -> [Block; MAX_ROUND_KEYS] {
    assert!(
        available(),
        "the AES backend runs only where the CPU has the instructions"
    );
    if key.len() == 16 {
        // SAFETY: `available` found the `aes` feature, the only one `expand128_aes` enables.
        return unsafe { expand128_aes(key) };
    }
    assert!(key.len() == 32, "the key has 16 or 32 octets");
    // SAFETY: `available` found the `aes` feature, the only one `expand256_aes` enables.
    unsafe { expand256_aes(key) }
}

#[inline]
#[target_feature(enable = "aes")]
fn sub_last_word(v: uint32x4_t) -> uint32x4_t {
    let state = vreinterpretq_u8_u32(vdupq_laneq_u32::<3>(v));
    vreinterpretq_u32_u8(vaeseq_u8(state, vdupq_n_u8(0)))
}

#[inline]
#[target_feature(enable = "aes")]
fn rot_word(v: uint32x4_t) -> uint32x4_t {
    vsriq_n_u32::<8>(vshlq_n_u32::<24>(v), v)
}

#[inline]
#[target_feature(enable = "aes")]
fn prefix_xor(v: uint32x4_t) -> uint32x4_t {
    let zero = vdupq_n_u32(0);
    let x = veorq_u32(v, vextq_u32::<3>(zero, v));
    veorq_u32(x, vextq_u32::<2>(zero, x))
}

#[inline]
#[target_feature(enable = "aes")]
fn load_words(octets: &[u8], at: usize) -> uint32x4_t {
    assert!(at + 16 <= octets.len(), "a round key is 16 octets");
    // SAFETY: the assertion keeps `at` within `octets`, since `at` is 0 or 16.
    let words = unsafe { octets.as_ptr().add(at) };
    // SAFETY: the assertion keeps the 16 octets from `at` inside `octets`, and `vld1q_u8` has
    // no alignment requirement.
    vreinterpretq_u32_u8(unsafe { vld1q_u8(words) })
}

#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`Armv8.expand128_spec` proves every index in bounds"
)]
fn expand128_aes(key: &[u8]) -> [Block; MAX_ROUND_KEYS] {
    let mut keys = [[0u8; 16]; MAX_ROUND_KEYS];
    let mut k = load_words(key, 0);
    store(&mut keys[0], vreinterpretq_u8_u32(k));
    let mut r = 1;
    // Bound: ten round keys after the first.
    while r <= 10 {
        let rcon = vdupq_n_u32(u32::from(super::RCON[r - 1]));
        let t = veorq_u32(rot_word(sub_last_word(k)), rcon);
        k = veorq_u32(prefix_xor(k), t);
        store(&mut keys[r], vreinterpretq_u8_u32(k));
        r += 1;
    }
    keys
}

#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`Armv8.expand256_spec` proves every index in bounds"
)]
fn expand256_aes(key: &[u8]) -> [Block; MAX_ROUND_KEYS] {
    let mut keys = [[0u8; 16]; MAX_ROUND_KEYS];
    let mut before = load_words(key, 0);
    let mut last = load_words(key, 16);
    store(&mut keys[0], vreinterpretq_u8_u32(before));
    store(&mut keys[1], vreinterpretq_u8_u32(last));
    let mut r = 2;
    // Bound: thirteen round keys after the first two.
    while r < MAX_ROUND_KEYS {
        let t = if r % 2 == 0 {
            let rcon = vdupq_n_u32(u32::from(super::RCON[r / 2 - 1]));
            veorq_u32(rot_word(sub_last_word(last)), rcon)
        } else {
            sub_last_word(last)
        };
        let next = veorq_u32(prefix_xor(before), t);
        store(&mut keys[r], vreinterpretq_u8_u32(next));
        before = last;
        last = next;
        r += 1;
    }
    keys
}

const CTR_LANES: usize = 8;
const CTR_STEP: u32 = 8;
const HALF_LANES: usize = CTR_LANES / 2;
const HALF_STEP: u32 = CTR_STEP / 2;
const _: () = assert!(
    CTR_STEP as usize == CTR_LANES,
    "the counter step is the lane count"
);

pub(crate) fn gctr(
    keys: &[Block; MAX_ROUND_KEYS],
    rounds: usize,
    j0: &Block,
    buffer: &mut [u8],
) -> Block {
    assert!(
        available(),
        "the AES backend runs only where the CPU has the instructions"
    );
    assert!(
        rounds == 10 || rounds == 14,
        "an Armv8 schedule holds a 16- or 32-octet key"
    );
    match rounds {
        // SAFETY: `available` found the `aes` feature, the only one `gctr_aes` enables.
        10 => unsafe { gctr_aes::<10>(keys, j0, buffer) },
        // SAFETY: as for 10 rounds.
        _ => unsafe { gctr_aes::<14>(keys, j0, buffer) },
    }
}

#[inline]
#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`Armv8.encrypt_block_spec` proves every index in bounds"
)]
fn encrypt_block<const NR: usize>(
    rk: &[uint8x16_t; MAX_ROUND_KEYS],
    block: uint8x16_t,
) -> uint8x16_t {
    let mut s = block;
    let mut round = 0;
    // Bound: `NR - 1` middle rounds.
    while round + 1 < NR {
        s = vaesmcq_u8(vaeseq_u8(s, rk[round]));
        round += 1;
    }
    veorq_u8(vaeseq_u8(s, rk[NR - 1]), rk[NR])
}

#[inline]
#[target_feature(enable = "aes")]
fn counter_block(base: uint32x4_t, first: u32, n: u32) -> uint8x16_t {
    vreinterpretq_u8_u32(vsetq_lane_u32::<3>(
        first.wrapping_add(n).swap_bytes(),
        base,
    ))
}

#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`Armv8.gctr_aes_spec` proves every index in bounds"
)]
fn gctr_aes<const NR: usize>(
    keys: &[Block; MAX_ROUND_KEYS],
    j0: &Block,
    buffer: &mut [u8],
) -> Block {
    assert!(
        NR == 10 || NR == 14,
        "an Armv8 schedule holds a 16- or 32-octet key"
    );
    let mut rk = [vdupq_n_u8(0); MAX_ROUND_KEYS];
    let mut i = 0;
    // Bound: `NR + 1` round keys.
    while i <= NR {
        rk[i] = load(&keys[i]);
        i += 1;
    }
    let base = vreinterpretq_u32_u8(load(j0));
    let first = u32::from_be_bytes([j0[12], j0[13], j0[14], j0[15]]);
    let mut tag_pad = [0u8; 16];
    store(
        &mut tag_pad,
        encrypt_block::<NR>(&rk, counter_block(base, first, 0)),
    );
    let len = buffer.len();
    let mut offset = 0;
    let mut n = 1u32;
    // Bound: eight blocks per iteration: at most `len / 128` iterations, bounded by the buffer.
    while len - offset >= 16 * CTR_LANES {
        let mut s = [vdupq_n_u8(0); CTR_LANES];
        let mut k = 0;
        let mut step = 0u32;
        // Bound: `CTR_LANES` blocks.
        while k < CTR_LANES {
            s[k] = counter_block(base, first, n.wrapping_add(step));
            k += 1;
            step += 1;
        }
        let mut round = 0;
        // Bound: `NR - 1` middle rounds.
        while round + 1 < NR {
            k = 0;
            // Bound: `CTR_LANES` blocks.
            while k < CTR_LANES {
                s[k] = vaesmcq_u8(vaeseq_u8(s[k], rk[round]));
                k += 1;
            }
            round += 1;
        }
        k = 0;
        // Bound: `CTR_LANES` blocks.
        while k < CTR_LANES {
            let pad = veorq_u8(vaeseq_u8(s[k], rk[NR - 1]), rk[NR]);
            let at = offset + 16 * k;
            store_at(buffer, at, veorq_u8(load_at(buffer, at), pad));
            k += 1;
        }
        n = n.wrapping_add(CTR_STEP);
        offset += 16 * CTR_LANES;
    }
    // Bound: at most seven iterations, the last whole blocks one at a time.
    while len - offset >= 16 {
        let pad = encrypt_block::<NR>(&rk, counter_block(base, first, n));
        store_at(buffer, offset, veorq_u8(load_at(buffer, offset), pad));
        n = n.wrapping_add(1);
        offset += 16;
    }
    xor_partial::<NR>(&rk, base, first, n, buffer, offset);
    tag_pad
}

#[inline]
#[target_feature(enable = "aes")]
fn xor_partial<const NR: usize>(
    rk: &[uint8x16_t; MAX_ROUND_KEYS],
    base: uint32x4_t,
    first: u32,
    n: u32,
    buffer: &mut [u8],
    offset: usize,
) {
    let len = buffer.len();
    if offset < len {
        let mut pad = [0u8; 16];
        store(
            &mut pad,
            encrypt_block::<NR>(rk, counter_block(base, first, n)),
        );
        xor_tail(buffer, offset, &pad);
        pad.wipe();
    }
}

#[inline(always)]
#[expect(
    clippy::inline_always,
    reason = "out of line, the loop costs `ctr_run` 13 instructions a call; the README says why"
)]
#[expect(
    clippy::indexing_slicing,
    reason = "`Armv8.gctr_tail_spec` proves every index in bounds"
)]
fn xor_tail(buffer: &mut [u8], offset: usize, pad: &Block) {
    let len = buffer.len();
    let mut i = 0;
    // Bound: one octet per iteration, fewer than 16 since the caller leaves less than a block.
    while offset + i < len {
        buffer[offset + i] ^= pad[i];
        i += 1;
    }
}

#[inline]
#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`Armv8.gctr_rest_spec` proves every index in bounds"
)]
fn gctr_rest<const NR: usize>(
    rk: &[uint8x16_t; MAX_ROUND_KEYS],
    base: uint32x4_t,
    first: u32,
    n: u32,
    buffer: &mut [u8],
    offset: usize,
) {
    let len = buffer.len();
    let mut n = n;
    let mut offset = offset;
    // Bound: the whole blocks from `offset`, one at a time.
    while len - offset >= 16 {
        let pad = encrypt_block::<NR>(rk, counter_block(base, first, n));
        store_at(buffer, offset, veorq_u8(load_at(buffer, offset), pad));
        n = n.wrapping_add(1);
        offset += 16;
    }
    if offset < len {
        let mut pad = [0u8; 16];
        store(
            &mut pad,
            encrypt_block::<NR>(rk, counter_block(base, first, n)),
        );
        let mut i = 0;
        // Bound: one octet per iteration, fewer than 16 since the loop above leaves less
        // than a block.
        while offset + i < len {
            buffer[offset + i] ^= pad[i];
            i += 1;
        }
        pad.wipe();
    }
}

const RUN_BYTES: usize = 16 * AGGREGATE;

#[expect(
    clippy::too_many_arguments,
    reason = "the AEAD's key, powers, counter, data and direction in one pass"
)]
pub(super) fn gcm(
    keys: &[Block; MAX_ROUND_KEYS],
    rounds: usize,
    powers: &[u128; AGGREGATE],
    j0: &Block,
    aad: &[u8],
    buffer: &mut [u8],
    lengths: &Block,
    open: bool,
) -> Block {
    assert!(
        available() && pmull::available(),
        "the fused pass runs only where the CPU has AES and PMULL"
    );
    assert!(
        rounds == 10 || rounds == 14,
        "an Armv8 schedule holds a 16- or 32-octet key"
    );
    match rounds {
        // SAFETY: `available` found the `aes` feature, the only one `gcm_aes` enables.
        10 => unsafe { gcm_aes::<10>(keys, powers, j0, aad, buffer, lengths, open) },
        // SAFETY: as for 10 rounds.
        _ => unsafe { gcm_aes::<14>(keys, powers, j0, aad, buffer, lengths, open) },
    }
}

#[inline(never)]
#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`Armv8Gcm.gcm_aes_spec` proves every index in bounds"
)]
fn gcm_aes<const NR: usize>(
    keys: &[Block; MAX_ROUND_KEYS],
    powers: &[u128; AGGREGATE],
    j0: &Block,
    aad: &[u8],
    buffer: &mut [u8],
    lengths: &Block,
    open: bool,
) -> Block {
    assert!(
        NR == 10 || NR == 14,
        "an Armv8 schedule holds a 16- or 32-octet key"
    );
    let mut rk = [vdupq_n_u8(0); MAX_ROUND_KEYS];
    let mut i = 0;
    // Bound: `NR + 1` round keys.
    while i <= NR {
        rk[i] = load(&keys[i]);
        i += 1;
    }
    let base = vreinterpretq_u32_u8(load(j0));
    let first = u32::from_be_bytes([j0[12], j0[13], j0[14], j0[15]]);
    let twisted = pmull::twisted(powers);
    let mut pending = pmull::start(powers, &twisted, aad);
    let mut y = pmull::state(&pending);
    let len = buffer.len();
    let mut offset = 0;
    let mut n = 1u32;
    // Bound: one run of eight blocks per iteration, `len / 128` iterations.
    while len - offset >= RUN_BYTES {
        let run = &mut buffer[offset..offset + RUN_BYTES];
        if open {
            y = pmull::run(&twisted, y, run);
        }
        let mut k = 0;
        // Bound: `AGGREGATE` blocks.
        while k < AGGREGATE {
            let pad = encrypt_block::<NR>(&rk, counter_block(base, first, n));
            store_at(run, 16 * k, veorq_u8(load_at(run, 16 * k), pad));
            n = n.wrapping_add(1);
            k += 1;
        }
        if !open && offset > 0 {
            y = pmull::run(&twisted, y, &buffer[offset - RUN_BYTES..offset]);
        }
        offset += RUN_BYTES;
    }
    if !open && offset > 0 {
        y = pmull::run(&twisted, y, &buffer[offset - RUN_BYTES..offset]);
    }
    if open {
        pending.y_absorb(y, &buffer[offset..]);
    }
    gctr_rest::<NR>(&rk, base, first, n, buffer, offset);
    if !open {
        pending.y_absorb(y, &buffer[offset..]);
    }
    let s = pmull::finish(&mut pending, lengths);
    let mut pad = [0u8; 16];
    store(
        &mut pad,
        encrypt_block::<NR>(&rk, counter_block(base, first, 0)),
    );
    let tag = (s ^ u128::from_be_bytes(pad)).to_be_bytes();
    pad.wipe();
    tag
}

fn load_at(buffer: &[u8], at: usize) -> uint8x16_t {
    assert!(at + 16 <= buffer.len(), "a block is 16 octets");
    // SAFETY: the assertion keeps `at` within `buffer`: `Armv8.gctr_aes_spec` and
    // `Armv8.gcm_aes_spec` prove that `at + 16` wraps at no call.
    let block = unsafe { buffer.as_ptr().add(at) };
    // SAFETY: the assertion keeps the 16 octets from `at` inside `buffer`, and `vld1q_u8` has
    // no alignment requirement.
    unsafe { vld1q_u8(block) }
}

fn store_at(buffer: &mut [u8], at: usize, value: uint8x16_t) {
    assert!(at + 16 <= buffer.len(), "a block is 16 octets");
    // SAFETY: the assertion keeps `at` within `buffer`: `Armv8.gctr_aes_spec` and
    // `Armv8.gcm_aes_spec` prove that `at + 16` wraps at no call.
    let block = unsafe { buffer.as_mut_ptr().add(at) };
    // SAFETY: the assertion keeps the 16 octets from `at` inside `buffer`, and `vst1q_u8` has
    // no alignment requirement.
    unsafe { vst1q_u8(block, value) }
}

#[inline(never)]
pub(crate) fn siv_ctr(
    keys: &[Block; MAX_ROUND_KEYS],
    rounds: usize,
    initial: &Block,
    buffer: &mut [u8],
) {
    assert!(
        available(),
        "the AES backend runs only where the CPU has the instructions"
    );
    assert!(
        rounds == 10 || rounds == 14,
        "an Armv8 schedule holds a 16- or 32-octet key"
    );
    match rounds {
        // SAFETY: `available` found the `aes` feature, the only one `siv_ctr_aes` enables.
        10 => unsafe { siv_ctr_aes::<10>(keys, initial, buffer) },
        // SAFETY: as for 10 rounds.
        _ => unsafe { siv_ctr_aes::<14>(keys, initial, buffer) },
    }
}

#[inline]
#[target_feature(enable = "aes")]
fn siv_counter_block(base: uint32x4_t, first: u32, n: u32) -> uint8x16_t {
    vreinterpretq_u8_u32(vsetq_lane_u32::<0>(first.wrapping_add(n), base))
}

#[inline]
#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`round` stays below `NR - 1`, below `MAX_ROUND_KEYS`, and `k` below `CTR_LANES`"
)]
fn siv_middle_rounds<const NR: usize>(
    rk: &[uint8x16_t; MAX_ROUND_KEYS],
    s: &mut [uint8x16_t; CTR_LANES],
) {
    let mut round = 0;
    // Bound: `NR - 1` middle rounds.
    while round + 1 < NR {
        let mut k = 0;
        // Bound: `CTR_LANES` blocks.
        while k < CTR_LANES {
            s[k] = vaesmcq_u8(vaeseq_u8(s[k], rk[round]));
            k += 1;
        }
        round += 1;
    }
}

#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`NR` is 10 or 14, asserted, `k` stays below `CTR_LANES`, and every block read or \
              written lies below `len`, which each loop checks"
)]
fn siv_ctr_aes<const NR: usize>(
    keys: &[Block; MAX_ROUND_KEYS],
    initial: &Block,
    buffer: &mut [u8],
) {
    assert!(
        NR == 10 || NR == 14,
        "an Armv8 schedule holds a 16- or 32-octet key"
    );
    let mut rk = [vdupq_n_u8(0); MAX_ROUND_KEYS];
    let mut i = 0;
    // Bound: `NR + 1` round keys.
    while i <= NR {
        rk[i] = load(&keys[i]);
        i += 1;
    }
    let base = vreinterpretq_u32_u8(load(initial));
    let first = u32::from_le_bytes([initial[0], initial[1], initial[2], initial[3]]);
    let len = buffer.len();
    let mut offset = 0;
    let mut n = 0u32;
    // Bound: eight blocks per iteration: at most `len / 128` iterations, bounded by the buffer.
    while len - offset >= 16 * CTR_LANES {
        let mut s = [vdupq_n_u8(0); CTR_LANES];
        let mut k = 0;
        let mut step = 0u32;
        // Bound: `CTR_LANES` blocks.
        while k < CTR_LANES {
            s[k] = siv_counter_block(base, first, n.wrapping_add(step));
            k += 1;
            step += 1;
        }
        siv_middle_rounds::<NR>(&rk, &mut s);
        k = 0;
        // Bound: `CTR_LANES` blocks.
        while k < CTR_LANES {
            let pad = veorq_u8(vaeseq_u8(s[k], rk[NR - 1]), rk[NR]);
            let at = offset + 16 * k;
            store_at(buffer, at, veorq_u8(load_at(buffer, at), pad));
            k += 1;
        }
        n = n.wrapping_add(CTR_STEP);
        offset += 16 * CTR_LANES;
    }
    // Bound: at most seven iterations, the last whole blocks one at a time.
    while len - offset >= 16 {
        let pad = encrypt_block::<NR>(&rk, siv_counter_block(base, first, n));
        store_at(buffer, offset, veorq_u8(load_at(buffer, offset), pad));
        n = n.wrapping_add(1);
        offset += 16;
    }
    if offset < len {
        let mut pad = [0u8; 16];
        store(
            &mut pad,
            encrypt_block::<NR>(&rk, siv_counter_block(base, first, n)),
        );
        xor_tail(buffer, offset, &pad);
        pad.wipe();
    }
}

#[inline(never)]
pub(crate) fn encrypt_one(keys: &[Block; MAX_ROUND_KEYS], rounds: usize, block: &Block) -> Block {
    assert!(
        available(),
        "the AES backend runs only where the CPU has the instructions"
    );
    assert!(
        rounds == 10 || rounds == 14,
        "an Armv8 schedule holds a 16- or 32-octet key"
    );
    match rounds {
        // SAFETY: `available` found the `aes` feature, the only one `encrypt_one_aes` enables.
        10 => unsafe { encrypt_one_aes::<10>(keys, block) },
        // SAFETY: as for 10 rounds.
        _ => unsafe { encrypt_one_aes::<14>(keys, block) },
    }
}

#[inline]
#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`NR` is 10 or 14, asserted, and the key array has 15 slots; Kani's \
              `armv8_encrypt_one_stays_in_bounds` checks each"
)]
fn encrypt_one_aes<const NR: usize>(keys: &[Block; MAX_ROUND_KEYS], block: &Block) -> Block {
    assert!(
        NR == 10 || NR == 14,
        "an Armv8 schedule holds a 16- or 32-octet key"
    );
    let mut rk = [vdupq_n_u8(0); MAX_ROUND_KEYS];
    let mut i = 0;
    // Bound: `NR + 1` round keys.
    while i <= NR {
        rk[i] = load(&keys[i]);
        i += 1;
    }
    let mut out = [0u8; 16];
    store(&mut out, encrypt_block::<NR>(&rk, load(block)));
    out
}

#[inline(never)]
pub(crate) fn ctr_xor(
    keys: &[Block; MAX_ROUND_KEYS],
    rounds: usize,
    counter: &Block,
    data: &mut [u8],
) {
    assert!(
        available(),
        "the AES backend runs only where the CPU has the instructions"
    );
    assert!(
        rounds == 10 || rounds == 14,
        "an Armv8 schedule holds a 16- or 32-octet key"
    );
    match rounds {
        10 => ctr_xor_rounds::<10>(keys, counter, data),
        _ => ctr_xor_rounds::<14>(keys, counter, data),
    }
}

#[inline]
fn ctr_xor_rounds<const NR: usize>(
    keys: &[Block; MAX_ROUND_KEYS],
    counter: &Block,
    data: &mut [u8],
) {
    assert!(
        data.len().is_multiple_of(16) && (32..=64).contains(&data.len()),
        "two to four whole blocks"
    );
    match data.len() / 16 {
        // SAFETY: `ctr_xor` asserted the `aes` feature, the only one `ctr_xor_aes` enables.
        2 => unsafe { ctr_xor_aes::<NR, 2>(keys, counter, data) },
        // SAFETY: as for two blocks.
        3 => unsafe { ctr_xor_aes::<NR, 3>(keys, counter, data) },
        // SAFETY: as for two blocks.
        _ => unsafe { ctr_xor_aes::<NR, 4>(keys, counter, data) },
    }
}

#[inline]
#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`NR` is 10 or 14 and `N` 2 to 4, asserted, so every index is below the \
              arrays' lengths; Kani's `armv8_ctr_xor_stays_in_bounds` checks each"
)]
fn ctr_xor_aes<const NR: usize, const N: usize>(
    keys: &[Block; MAX_ROUND_KEYS],
    counter: &Block,
    data: &mut [u8],
) {
    assert!(
        NR == 10 || NR == 14,
        "an Armv8 schedule holds a 16- or 32-octet key"
    );
    assert!(
        (2..=4).contains(&N) && data.len() == 16 * N,
        "`N` whole blocks"
    );
    let mut rk = [vdupq_n_u8(0); MAX_ROUND_KEYS];
    let mut i = 0;
    // Bound: `NR + 1` round keys.
    while i <= NR {
        rk[i] = load(&keys[i]);
        i += 1;
    }
    let base = vreinterpretq_u32_u8(load(counter));
    let first = u32::from_be_bytes([counter[12], counter[13], counter[14], counter[15]]);
    ctr_group::<NR, N>(&rk, base, first, 0, data);
}

#[inline(never)]
pub(crate) fn ctr_run(
    keys: &[Block; MAX_ROUND_KEYS],
    rounds: usize,
    counter: &Block,
    buffer: &mut [u8],
) -> Block {
    assert!(
        available(),
        "the AES backend runs only where the CPU has the instructions"
    );
    assert!(
        rounds == 10 || rounds == 14,
        "an Armv8 schedule holds a 16- or 32-octet key"
    );
    match rounds {
        // SAFETY: `available` found the `aes` feature, the only one `ctr_run_aes` enables.
        10 => unsafe { ctr_run_aes::<10>(keys, counter, buffer) },
        // SAFETY: as for 10 rounds.
        _ => unsafe { ctr_run_aes::<14>(keys, counter, buffer) },
    }
}

#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`Armv8.ctr_run_aes_spec` proves every index in bounds"
)]
fn ctr_run_aes<const NR: usize>(
    keys: &[Block; MAX_ROUND_KEYS],
    counter: &Block,
    buffer: &mut [u8],
) -> Block {
    assert!(
        NR == 10 || NR == 14,
        "an Armv8 schedule holds a 16- or 32-octet key"
    );
    let mut rk = [vdupq_n_u8(0); MAX_ROUND_KEYS];
    let mut i = 0;
    // Bound: `NR + 1` round keys.
    while i <= NR {
        rk[i] = load(&keys[i]);
        i += 1;
    }
    let base = vreinterpretq_u32_u8(load(counter));
    let first = u32::from_be_bytes([counter[12], counter[13], counter[14], counter[15]]);
    let (offset, n) = ctr_blocks::<NR>(&rk, base, first, 0, buffer);
    let mut pad = [0u8; 16];
    if offset < buffer.len() {
        store(
            &mut pad,
            encrypt_block::<NR>(&rk, counter_block(base, first, n)),
        );
        xor_tail(buffer, offset, &pad);
    }
    pad
}

#[inline]
#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`Armv8.ctr_blocks_spec` proves every slice in bounds"
)]
fn ctr_blocks<const NR: usize>(
    rk: &[uint8x16_t; MAX_ROUND_KEYS],
    base: uint32x4_t,
    first: u32,
    start: u32,
    buffer: &mut [u8],
) -> (usize, u32) {
    let len = buffer.len();
    let mut offset = 0;
    let mut n = start;
    // Bound: eight blocks per iteration: at most `len / 128` iterations, bounded by the buffer.
    while len - offset >= 16 * CTR_LANES {
        ctr_group::<NR, CTR_LANES>(
            rk,
            base,
            first,
            n,
            &mut buffer[offset..offset + 16 * CTR_LANES],
        );
        n = n.wrapping_add(CTR_STEP);
        offset += 16 * CTR_LANES;
    }
    let (half, after) = ctr_half::<NR>(rk, base, first, n, buffer, offset);
    offset = half;
    n = after;
    // Bound: at most three iterations, the last whole blocks one at a time.
    while len - offset >= 16 {
        ctr_group::<NR, 1>(rk, base, first, n, &mut buffer[offset..offset + 16]);
        n = n.wrapping_add(1);
        offset += 16;
    }
    (offset, n)
}

#[inline]
#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`Armv8.ctr_half_spec` proves the slice in bounds"
)]
fn ctr_half<const NR: usize>(
    rk: &[uint8x16_t; MAX_ROUND_KEYS],
    base: uint32x4_t,
    first: u32,
    n: u32,
    buffer: &mut [u8],
    offset: usize,
) -> (usize, u32) {
    if buffer.len() - offset >= 16 * HALF_LANES {
        ctr_group::<NR, HALF_LANES>(
            rk,
            base,
            first,
            n,
            &mut buffer[offset..offset + 16 * HALF_LANES],
        );
        return (offset + 16 * HALF_LANES, n.wrapping_add(HALF_STEP));
    }
    (offset, n)
}

#[inline]
#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`NR` is 10 or 14 and `N` is 1, 4 or 8, asserted, so every index is below the \
              arrays' lengths; `Armv8.ctr_group_spec` proves each"
)]
fn ctr_group<const NR: usize, const N: usize>(
    rk: &[uint8x16_t; MAX_ROUND_KEYS],
    base: uint32x4_t,
    first: u32,
    n: u32,
    lanes: &mut [u8],
) {
    assert!(
        NR == 10 || NR == 14,
        "an Armv8 schedule holds a 16- or 32-octet key"
    );
    assert!(
        (1..=CTR_LANES).contains(&N) && lanes.len() == 16 * N,
        "`N` whole blocks"
    );
    let mut s = [vdupq_n_u8(0); N];
    let mut k = 0;
    let mut step = 0u32;
    // Bound: `N` blocks.
    while k < N {
        s[k] = counter_block(base, first, n.wrapping_add(step));
        k += 1;
        step += 1;
    }
    let mut round = 0;
    // Bound: `NR - 1` middle rounds.
    while round + 1 < NR {
        k = 0;
        // Bound: `N` blocks.
        while k < N {
            s[k] = vaesmcq_u8(vaeseq_u8(s[k], rk[round]));
            k += 1;
        }
        round += 1;
    }
    k = 0;
    // Bound: `N` blocks.
    while k < N {
        let pad = veorq_u8(vaeseq_u8(s[k], rk[NR - 1]), rk[NR]);
        store_at(lanes, 16 * k, veorq_u8(load_at(lanes, 16 * k), pad));
        k += 1;
    }
}

pub(crate) fn invert(keys: &[Block; MAX_ROUND_KEYS], rounds: usize) -> [Block; MAX_ROUND_KEYS] {
    assert!(
        available(),
        "the AES backend runs only where the CPU has the instructions"
    );
    assert!(
        rounds == 10 || rounds == 14,
        "an Armv8 schedule holds a 16- or 32-octet key"
    );
    // SAFETY: `available` found the `aes` feature, the only one `invert_aes` enables.
    unsafe { invert_aes(keys, rounds) }
}

#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`rounds` is 10 or 14, asserted by `invert`, and both arrays have 15 slots; Kani's \
              `armv8_invert_and_decrypt_one_stay_in_bounds` checks each"
)]
fn invert_aes(keys: &[Block; MAX_ROUND_KEYS], rounds: usize) -> [Block; MAX_ROUND_KEYS] {
    let mut inverse = [[0u8; 16]; MAX_ROUND_KEYS];
    inverse[0] = keys[rounds];
    inverse[rounds] = keys[0];
    let mut i = 1;
    // Bound: `rounds - 1` middle round keys, and `rounds` is at most 14.
    while i < rounds {
        store(&mut inverse[i], vaesimcq_u8(load(&keys[rounds - i])));
        i += 1;
    }
    inverse
}

#[inline]
pub(crate) fn decrypt_one(inverse: &[Block], rounds: usize, block: &mut Block) {
    assert!(
        available(),
        "the AES backend runs only where the CPU has the instructions"
    );
    assert!(
        rounds == 10 || rounds == 14,
        "an Armv8 schedule holds a 16- or 32-octet key"
    );
    assert!(inverse.len() > rounds, "a round key per round and one more");
    match rounds {
        // SAFETY: `available` found the `aes` feature, the only one `decrypt_one_aes` enables.
        10 => unsafe { decrypt_one_aes::<10>(inverse, block) },
        // SAFETY: as for 10 rounds.
        _ => unsafe { decrypt_one_aes::<14>(inverse, block) },
    }
}

#[inline]
#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`NR` is 10 or 14 and the keys number more than `NR`, both asserted; Kani's \
              `armv8_invert_and_decrypt_one_stay_in_bounds` checks each"
)]
fn decrypt_one_aes<const NR: usize>(inverse: &[Block], block: &mut Block) {
    assert!(
        NR == 10 || NR == 14,
        "an Armv8 schedule holds a 16- or 32-octet key"
    );
    assert!(inverse.len() > NR, "a round key per round and one more");
    let mut s = load(block);
    let mut round = 0;
    // Bound: `NR - 1` middle rounds.
    while round + 1 < NR {
        s = vaesimcq_u8(vaesdq_u8(s, load(&inverse[round])));
        round += 1;
    }
    store(
        block,
        veorq_u8(vaesdq_u8(s, load(&inverse[NR - 1])), load(&inverse[NR])),
    );
}
