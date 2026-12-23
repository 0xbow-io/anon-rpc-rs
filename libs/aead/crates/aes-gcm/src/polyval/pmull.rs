#![expect(
    unsafe_code,
    reason = "calls into target-feature functions and NEON loads and stores"
)]

use core::arch::aarch64::{
    uint64x2_t, vcopyq_laneq_u64, vdupq_n_u64, veorq_u64, vextq_u64, vgetq_lane_u64, vld1q_u8,
    vmull_high_p64, vmull_p64, vreinterpretq_p64_u64, vreinterpretq_u8_u64, vreinterpretq_u64_p128,
    vreinterpretq_u64_u8, vst1q_u8,
};

use ct_wipe::Wipe;

pub(super) const AGGREGATE: usize = 4;
const POLY: u64 = 0xc200_0000_0000_0000;

pub(super) fn available() -> bool {
    #[cfg(target_feature = "aes")]
    {
        true
    }
    #[cfg(all(not(target_feature = "aes"), feature = "std"))]
    {
        std::arch::is_aarch64_feature_detected!("pmull")
    }
    #[cfg(all(not(target_feature = "aes"), not(feature = "std")))]
    {
        false
    }
}

pub(super) struct Powers<const N: usize>([[u8; 16]; N]);

impl<const N: usize> Drop for Powers<N> {
    fn drop(&mut self) {
        self.0.wipe();
    }
}

pub(super) fn powers<const N: usize>(h: &[u8; 16]) -> Powers<N> {
    assert!(
        available(),
        "the PMULL backend runs only where the CPU has the instruction"
    );
    // SAFETY: `available` found `PMULL`, which the `aes` target feature enables.
    unsafe { powers_pmull(h) }
}

pub(super) fn hash<const N: usize>(powers: &Powers<N>, data: &[u8]) -> [u8; 16] {
    assert!(
        available(),
        "the PMULL backend runs only where the CPU has the instruction"
    );
    // SAFETY: `available` found `PMULL`, which the `aes` target feature enables.
    unsafe { hash_pmull(powers, data) }
}

#[inline]
#[target_feature(enable = "aes")]
fn load(data: &[u8], at: usize) -> uint64x2_t {
    assert!(at + 16 <= data.len(), "a block is 16 octets");
    // SAFETY: the assertion keeps `at` within `data`, and every caller passes `at` below
    // `data.len()`, so `at + 16` doesn't wrap.
    let block = unsafe { data.as_ptr().add(at) };
    // SAFETY: the assertion keeps the 16 octets from `at` inside `data`, and `vld1q_u8` has no
    // alignment requirement.
    vreinterpretq_u64_u8(unsafe { vld1q_u8(block) })
}

#[inline]
#[target_feature(enable = "aes")]
fn store(x: uint64x2_t) -> [u8; 16] {
    let mut out = [0u8; 16];
    let octets = vreinterpretq_u8_u64(x);
    // SAFETY: `out` holds the 16 octets `vst1q_u8` writes, and it has no alignment requirement.
    unsafe { vst1q_u8(out.as_mut_ptr(), octets) };
    out
}

#[inline]
#[target_feature(enable = "aes")]
fn low(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
    vreinterpretq_u64_p128(vmull_p64(vgetq_lane_u64::<0>(a), vgetq_lane_u64::<0>(b)))
}

#[inline]
#[target_feature(enable = "aes")]
fn high(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
    vreinterpretq_u64_p128(vmull_high_p64(
        vreinterpretq_p64_u64(a),
        vreinterpretq_p64_u64(b),
    ))
}

#[inline]
#[target_feature(enable = "aes")]
fn factors(h: uint64x2_t) -> (uint64x2_t, uint64x2_t) {
    let d = veorq_u64(vextq_u64::<1>(h, h), low(h, vdupq_n_u64(POLY)));
    (vcopyq_laneq_u64::<1, 1>(d, h), vextq_u64::<1>(d, h))
}

#[inline]
#[target_feature(enable = "aes")]
fn accumulate(
    sums: &mut (uint64x2_t, uint64x2_t),
    block: uint64x2_t,
    p: uint64x2_t,
    q: uint64x2_t,
) {
    let rest = veorq_u64(high(block, p), low(block, q));
    let fold = veorq_u64(low(block, p), high(block, q));
    sums.0 = veorq_u64(sums.0, rest);
    sums.1 = veorq_u64(sums.1, fold);
}

#[inline]
#[target_feature(enable = "aes")]
fn reduce(sums: (uint64x2_t, uint64x2_t)) -> uint64x2_t {
    let (r, f) = sums;
    let folded = veorq_u64(vextq_u64::<1>(f, f), low(f, vdupq_n_u64(POLY)));
    veorq_u64(r, folded)
}

#[inline]
#[target_feature(enable = "aes")]
fn mul(m: uint64x2_t, h: uint64x2_t) -> uint64x2_t {
    let (p, q) = factors(h);
    let zero = vdupq_n_u64(0);
    let mut sums = (zero, zero);
    accumulate(&mut sums, m, p, q);
    reduce(sums)
}

#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`i` stays below `N`, and `2 * N` octet blocks fill the array"
)]
fn powers_pmull<const N: usize>(h: &[u8; 16]) -> Powers<N> {
    const { assert!(N > 0 && N <= 2 * AGGREGATE && N.is_multiple_of(2)) };
    let h1 = load(h, 0);
    let mut out = Powers([[0u8; 16]; N]);
    let mut power = h1;
    let mut i = 0;
    // Bound: `N / 2` powers, at most `AGGREGATE`.
    while i < N / 2 {
        let (p, q) = factors(power);
        out.0[2 * i] = store(p);
        out.0[2 * i + 1] = store(q);
        power = mul(power, h1);
        i += 1;
    }
    out
}

#[inline]
#[target_feature(enable = "aes")]
fn group(
    factors: &[uint64x2_t; 2 * AGGREGATE],
    y: uint64x2_t,
    data: &[u8],
    at: usize,
) -> uint64x2_t {
    let zero = vdupq_n_u64(0);
    let mut sums = (zero, zero);
    let [p1, q1, p2, q2, p3, q3, p4, q4] = *factors;
    accumulate(&mut sums, veorq_u64(load(data, at), y), p4, q4);
    accumulate(&mut sums, load(data, at + 16), p3, q3);
    accumulate(&mut sums, load(data, at + 32), p2, q2);
    accumulate(&mut sums, load(data, at + 48), p1, q1);
    reduce(sums)
}

#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`k` stays below the group's size, at most `N / 2`, so every factor index is below `N`"
)]
fn hash_pmull<const N: usize>(powers: &Powers<N>, data: &[u8]) -> [u8; 16] {
    assert!(data.len().is_multiple_of(16), "whole blocks");
    let zero = vdupq_n_u64(0);
    let factors: [uint64x2_t; N] = core::array::from_fn(|i| load(&powers.0[i], 0));
    let size = N / 2;
    let len = data.len();
    let mut y = zero;
    let mut offset = 0;
    if let Ok(all) = <&[uint64x2_t; 2 * AGGREGATE]>::try_from(factors.as_slice()) {
        // Bound: four blocks per iteration, `len / 64` iterations.
        while len - offset >= 16 * AGGREGATE {
            y = group(all, y, data, offset);
            offset += 16 * AGGREGATE;
        }
    }
    // Bound: `size` blocks per iteration, then one short group; at most `len / 16` iterations.
    while offset < len {
        let blocks = ((len - offset) / 16).min(size);
        let mut sums = (zero, zero);
        let mut k = 0;
        // Bound: `blocks`, at most `size`.
        while k < blocks {
            let mut m = load(data, offset + 16 * k);
            if k == 0 {
                m = veorq_u64(m, y);
            }
            let power = blocks - 1 - k;
            accumulate(&mut sums, m, factors[2 * power], factors[2 * power + 1]);
            k += 1;
        }
        y = reduce(sums);
        offset += 16 * blocks;
    }
    store(y)
}
