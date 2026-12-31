#![expect(
    unsafe_code,
    reason = "calls into target-feature functions and NEON loads and stores"
)]

use core::arch::aarch64::{
    uint64x2_t, vaddq_u8, vcopyq_laneq_u64, vdupq_n_u8, vdupq_n_u64, veorq_u64, vextq_u64,
    vgetq_lane_u64, vld1q_u8, vmull_high_p64, vmull_p64, vqtbl1q_u8, vreinterpretq_p64_u64,
    vreinterpretq_u8_u64, vreinterpretq_u64_p128, vreinterpretq_u64_u8, vst1q_u8,
};

use ct_wipe::Wipe;

pub(super) const AGGREGATE: usize = 4;
const POLY: u64 = 0xc200_0000_0000_0000;
const OFFSETS: [u8; 16] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];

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

#[expect(
    clippy::inline_always,
    reason = "the dispatch folds into the caller so its blocks need no copy"
)]
#[inline(always)]
pub(super) fn hash<const N: usize>(powers: &Powers<N>, lead: &[[u8; 16]], rest: &[u8]) -> [u8; 16] {
    assert!(
        available(),
        "the PMULL backend runs only where the CPU has the instruction"
    );
    // SAFETY: `available` found `PMULL`, which the `aes` target feature enables.
    unsafe { hash_pmull(powers, lead, rest) }
}

pub(super) fn hash_segments<const N: usize>(
    powers: &Powers<N>,
    aad: &[u8],
    text: &[u8],
    last: &[u8; 16],
) -> [u8; 16] {
    assert!(
        available(),
        "the PMULL backend runs only where the CPU has the instruction"
    );
    // SAFETY: `available` found `PMULL`, which the `aes` target feature enables.
    unsafe { hash_segments_pmull(powers, aad, text, last) }
}

#[inline]
#[target_feature(enable = "aes")]
fn load(block: &[u8; 16]) -> uint64x2_t {
    // SAFETY: `block` holds the 16 octets `vld1q_u8` reads, and it has no alignment requirement.
    vreinterpretq_u64_u8(unsafe { vld1q_u8(block.as_ptr()) })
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
    let h1 = load(h);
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
    blocks: &[[u8; 16]; AGGREGATE],
) -> uint64x2_t {
    let zero = vdupq_n_u64(0);
    let mut sums = (zero, zero);
    let [p1, q1, p2, q2, p3, q3, p4, q4] = *factors;
    let [b1, b2, b3, b4] = blocks;
    accumulate(&mut sums, veorq_u64(load(b1), y), p4, q4);
    accumulate(&mut sums, load(b2), p3, q3);
    accumulate(&mut sums, load(b3), p2, q2);
    accumulate(&mut sums, load(b4), p1, q1);
    reduce(sums)
}

#[inline]
#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`i` stays below `N`, and `N` is at least 2, asserted"
)]
fn hash_pmull<const N: usize>(powers: &Powers<N>, lead: &[[u8; 16]], rest: &[u8]) -> [u8; 16] {
    const { assert!(N >= 2) };
    let mut factors = [vdupq_n_u64(0); N];
    let mut i = 0;
    // Bound: `N` factors.
    while i < N {
        factors[i] = load(&powers.0[i]);
        i += 1;
    }
    let (blocks, partial) = rest.as_chunks::<16>();
    let mut y = absorb(&factors, vdupq_n_u64(0), lead);
    y = absorb(&factors, y, blocks);
    if let (Some(end), false) = (rest.last_chunk::<16>(), partial.is_empty()) {
        let offsets = vaddq_u8(
            vreinterpretq_u8_u64(load(&OFFSETS)),
            vdupq_n_u8(u8::try_from(16 - partial.len()).unwrap_or(0)),
        );
        let last = vqtbl1q_u8(vreinterpretq_u8_u64(load(end)), offsets);
        y = product(&[(
            veorq_u64(vreinterpretq_u64_u8(last), y),
            factors[0],
            factors[1],
        )]);
    } else if !partial.is_empty() {
        let mut last = [0u8; 16];
        if let Some(head) = last.get_mut(..partial.len()) {
            head.copy_from_slice(partial);
        }
        y = absorb(&factors, y, core::array::from_ref(&last));
        last.wipe();
    }
    store(y)
}

#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`i` stays below `N`, the length of both arrays"
)]
fn hash_segments_pmull<const N: usize>(
    powers: &Powers<N>,
    aad: &[u8],
    text: &[u8],
    last: &[u8; 16],
) -> [u8; 16] {
    const { assert!(N >= 2) };
    let mut factors = [vdupq_n_u64(0); N];
    let mut i = 0;
    // Bound: `N` factors.
    while i < N {
        factors[i] = load(&powers.0[i]);
        i += 1;
    }
    let y = absorb_padded(&factors, vdupq_n_u64(0), aad);
    let y = absorb_padded(&factors, y, text);
    store(absorb(&factors, y, core::array::from_ref(last)))
}

#[inline]
#[target_feature(enable = "aes")]
fn absorb_padded<const N: usize>(
    factors: &[uint64x2_t; N],
    y: uint64x2_t,
    data: &[u8],
) -> uint64x2_t {
    let (blocks, partial) = data.as_chunks::<16>();
    let mut y = absorb(factors, y, blocks);
    if !partial.is_empty() {
        let mut last = [0u8; 16];
        if let Some(head) = last.get_mut(..partial.len()) {
            head.copy_from_slice(partial);
        }
        y = absorb(factors, y, core::array::from_ref(&last));
        last.wipe();
    }
    y
}

#[inline]
#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`N` is at least 2, asserted, `i` stays below `blocks.len()`, and each arm of the \
              match indexes below the length it matched"
)]
fn absorb<const N: usize>(
    factors: &[uint64x2_t; N],
    mut y: uint64x2_t,
    blocks: &[[u8; 16]],
) -> uint64x2_t {
    const { assert!(N >= 2) };
    let Ok(all) = <&[uint64x2_t; 2 * AGGREGATE]>::try_from(factors.as_slice()) else {
        let (p1, q1) = (factors[0], factors[1]);
        let mut i = 0;
        // Bound: one turn per block.
        while i < blocks.len() {
            y = product(&[(veorq_u64(load(&blocks[i]), y), p1, q1)]);
            i += 1;
        }
        return y;
    };
    let (groups, rest) = blocks.as_chunks::<AGGREGATE>();
    let mut i = 0;
    // Bound: one turn per group of four blocks.
    while i < groups.len() {
        y = group(all, y, &groups[i]);
        i += 1;
    }
    let [p1, q1, p2, q2, p3, q3, ..] = *all;
    match rest.len() {
        1 => product(&[(veorq_u64(load(&rest[0]), y), p1, q1)]),
        2 => product(&[
            (veorq_u64(load(&rest[0]), y), p2, q2),
            (load(&rest[1]), p1, q1),
        ]),
        3 => product(&[
            (veorq_u64(load(&rest[0]), y), p3, q3),
            (load(&rest[1]), p2, q2),
            (load(&rest[2]), p1, q1),
        ]),
        _ => y,
    }
}

#[inline]
#[target_feature(enable = "aes")]
fn product(terms: &[(uint64x2_t, uint64x2_t, uint64x2_t)]) -> uint64x2_t {
    let zero = vdupq_n_u64(0);
    let mut sums = (zero, zero);
    for &(m, p, q) in terms {
        accumulate(&mut sums, m, p, q);
    }
    reduce(sums)
}
