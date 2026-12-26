#![expect(
    unsafe_code,
    reason = "calls into target-feature functions and NEON loads"
)]

use core::arch::aarch64::{
    uint64x2_t, vdupq_n_u64, veorq_u64, vextq_u64, vgetq_lane_u64, vld1q_u8, vmull_high_p64,
    vmull_p64, vreinterpretq_p64_u64, vreinterpretq_u64_p128, vreinterpretq_u64_u8, vrev64q_u8,
    vsetq_lane_u64,
};

use super::soft::halves;

pub(crate) fn available() -> bool {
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

#[inline]
pub(super) fn clmul(x: u128, h: u128) -> (u128, u128) {
    assert!(
        available(),
        "the PMULL backend runs only where the CPU has the instruction"
    );
    // SAFETY: `available` found `PMULL`, which the `aes` target feature enables.
    unsafe { clmul_pmull(x, h) }
}

#[target_feature(enable = "aes")]
fn clmul_pmull(x: u128, h: u128) -> (u128, u128) {
    let (x1, x0) = halves(x);
    let (h1, h0) = halves(h);
    let high = vmull_p64(x1, h1);
    let low = vmull_p64(x0, h0);
    let middle = vmull_p64(x1 ^ x0, h1 ^ h0) ^ high ^ low;
    (high ^ (middle >> 64), low ^ (middle << 64))
}

pub(super) fn powers(h: u128) -> [u128; AGGREGATE] {
    assert!(
        available(),
        "the PMULL backend runs only where the CPU has the instruction"
    );
    // SAFETY: `available` found `PMULL`, which the `aes` target feature enables.
    unsafe { powers_pmull(h) }
}

#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`Pmull.powers_pmull_spec` proves every index in bounds"
)]
fn powers_pmull(h: u128) -> [u128; AGGREGATE] {
    let mul = |x: u128, y: u128| {
        let (high, low) = clmul_pmull(x, y);
        super::reduce(high, low)
    };
    let mut out = [0u128; AGGREGATE];
    out[0] = h;
    out[1] = mul(h, h);
    out[2] = mul(out[1], h);
    out[3] = mul(out[1], out[1]);
    let mut i = AGGREGATE / 2;
    // Bound: `H^5` to `H^8`, four iterations.
    while i < AGGREGATE {
        out[i] = mul(out[3], out[i - AGGREGATE / 2]);
        i += 1;
    }
    out
}

pub(crate) const AGGREGATE: usize = 8;

#[inline]
#[target_feature(enable = "aes")]
fn load_block(data: &[u8], at: usize) -> uint64x2_t {
    assert!(at + 16 <= data.len(), "a block is 16 octets");
    // SAFETY: the assertion keeps `at` within `data`: `Pmull.hash_pmull_spec` proves that `at + 16`
    // wraps at no call.
    let block = unsafe { data.as_ptr().add(at) };
    // SAFETY: the assertion keeps the 16 octets from `at` inside `data`, and `vld1q_u8` has no
    // alignment requirement.
    let octets = unsafe { vld1q_u8(block) };
    vreinterpretq_u64_u8(vrev64q_u8(octets))
}

#[inline]
#[target_feature(enable = "aes")]
fn split(x: u128) -> uint64x2_t {
    let (high, low) = halves(x);
    vsetq_lane_u64::<1>(low, vdupq_n_u64(high))
}

#[inline]
#[target_feature(enable = "aes")]
fn factor(x: uint64x2_t) -> (uint64x2_t, uint64x2_t) {
    (x, veorq_u64(x, vextq_u64::<1>(x, x)))
}

#[inline]
#[target_feature(enable = "aes")]
fn accumulate(sums: &mut [uint64x2_t; 3], x: uint64x2_t, h: (uint64x2_t, uint64x2_t)) {
    let (x, x_mid) = factor(x);
    let high = vmull_p64(vgetq_lane_u64::<0>(x), vgetq_lane_u64::<0>(h.0));
    let low = vmull_high_p64(vreinterpretq_p64_u64(x), vreinterpretq_p64_u64(h.0));
    let middle = vmull_p64(vgetq_lane_u64::<0>(x_mid), vgetq_lane_u64::<0>(h.1));
    sums[0] = veorq_u64(sums[0], vreinterpretq_u64_p128(high));
    sums[1] = veorq_u64(sums[1], vreinterpretq_u64_p128(low));
    sums[2] = veorq_u64(sums[2], vreinterpretq_u64_p128(middle));
}

#[inline]
#[target_feature(enable = "aes")]
fn reduce_sums(sums: &[uint64x2_t; 3]) -> u128 {
    let zero = vdupq_n_u64(0);
    let middle = veorq_u64(sums[2], veorq_u64(sums[0], sums[1]));
    let high = veorq_u64(sums[0], vextq_u64::<1>(middle, zero));
    let low = veorq_u64(sums[1], vextq_u64::<1>(zero, middle));
    let join = |v: uint64x2_t| {
        u128::from(vgetq_lane_u64::<0>(v)) | (u128::from(vgetq_lane_u64::<1>(v)) << 64)
    };
    super::reduce(join(high), join(low))
}

pub(super) fn hash(
    powers: &[u128; AGGREGATE],
    aad: &[u8],
    ciphertext: &[u8],
    lengths: &[u8; 16],
) -> u128 {
    assert!(
        available(),
        "the PMULL backend runs only where the CPU has the instruction"
    );
    // SAFETY: `available` found `PMULL`, which the `aes` target feature enables.
    unsafe { hash_pmull(powers, aad, ciphertext, lengths) }
}

pub(crate) struct Pending {
    h: [(uint64x2_t, uint64x2_t); AGGREGATE],
    blocks: [uint64x2_t; AGGREGATE],
    count: usize,
    y: uint64x2_t,
}

impl Pending {
    #[inline]
    #[target_feature(enable = "aes")]
    #[expect(
        clippy::indexing_slicing,
        reason = "`Pmull.flush_spec` proves every index in bounds"
    )]
    fn flush(&mut self) {
        let n = self.count;
        if n == 0 {
            return;
        }
        let zero = vdupq_n_u64(0);
        let mut sums = [zero; 3];
        accumulate(&mut sums, veorq_u64(self.blocks[0], self.y), self.h[n - 1]);
        let mut k = 1;
        // Bound: `n` is the queue's count, at most `AGGREGATE`.
        while k < n {
            accumulate(&mut sums, self.blocks[k], self.h[n - 1 - k]);
            k += 1;
        }
        self.y = split(reduce_sums(&sums));
        self.count = 0;
    }

    #[inline]
    #[target_feature(enable = "aes")]
    #[expect(
        clippy::indexing_slicing,
        reason = "`Pmull.push_spec` proves every index in bounds"
    )]
    fn push(&mut self, block: uint64x2_t) {
        self.blocks[self.count] = block;
        self.count += 1;
        if self.count == AGGREGATE {
            self.flush();
        }
    }

    #[inline]
    #[target_feature(enable = "aes")]
    #[expect(
        clippy::indexing_slicing,
        reason = "`Pmull.absorb_spec` proves every index in bounds"
    )]
    fn absorb(&mut self, data: &[u8]) {
        let len = data.len();
        let mut offset = 0;
        // Bound: at most seven iterations. This fills the queue first, so the runs of eight that
        // follow start on an empty one.
        while self.count != 0 && len - offset >= 16 {
            self.push(load_block(data, offset));
            offset += 16;
        }
        let runs = (len - offset) - (len - offset) % (16 * AGGREGATE);
        if runs > 0 {
            self.y = bulk(&self.h, self.y, &data[offset..offset + runs]);
            offset += runs;
        }
        // Bound: at most `len / 16` iterations.
        while len - offset >= 16 {
            self.push(load_block(data, offset));
            offset += 16;
        }
        if offset < len {
            let mut last = [0u8; 16];
            last[..len - offset].copy_from_slice(&data[offset..]);
            self.push(load_block(&last, 0));
        }
    }

    #[inline]
    #[target_feature(enable = "aes")]
    #[expect(
        clippy::indexing_slicing,
        reason = "`PmullFused.absorb_fused_spec` proves every index in bounds"
    )]
    fn absorb_fused(&mut self, data: &[u8]) {
        let len = data.len();
        let mut offset = 0;
        // Bound: at most `len / 16` iterations.
        while len - offset >= 16 {
            self.push(load_block(data, offset));
            offset += 16;
        }
        if offset < len {
            let mut last = [0u8; 16];
            last[..len - offset].copy_from_slice(&data[offset..]);
            self.push(load_block(&last, 0));
        }
    }
}

#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`Pmull.bulk_spec` proves every index in bounds"
)]
fn bulk(h: &[(uint64x2_t, uint64x2_t); AGGREGATE], y: uint64x2_t, data: &[u8]) -> uint64x2_t {
    assert!(
        data.len().is_multiple_of(16 * AGGREGATE),
        "whole runs of eight blocks"
    );
    let h = *h;
    let zero = vdupq_n_u64(0);
    let len = data.len();
    let mut y = y;
    let mut offset = 0;
    // Bound: eight blocks per iteration, `len / 128` iterations.
    while offset < len {
        let mut sums = [zero; 3];
        accumulate(
            &mut sums,
            veorq_u64(load_block(data, offset), y),
            h[AGGREGATE - 1],
        );
        let mut k = 1;
        // Bound: `AGGREGATE - 1` iterations.
        while k < AGGREGATE {
            accumulate(
                &mut sums,
                load_block(data, offset + 16 * k),
                h[AGGREGATE - 1 - k],
            );
            k += 1;
        }
        y = split(reduce_sums(&sums));
        offset += 16 * AGGREGATE;
    }
    y
}

#[inline]
#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`Pmull.accumulate_short_spec` proves every index in bounds"
)]
fn accumulate_short(
    sums: &mut [uint64x2_t; 3],
    powers: &[u128; AGGREGATE],
    data: &[u8],
    k: usize,
    blocks: usize,
) -> usize {
    let len = data.len();
    let mut k = k;
    let mut offset = 0;
    // Bound: at most eight iterations, since the caller's input has at most eight blocks.
    while len - offset >= 16 {
        accumulate(
            sums,
            load_block(data, offset),
            factor(split(powers[blocks - 1 - k])),
        );
        offset += 16;
        k += 1;
    }
    if offset < len {
        let mut last = [0u8; 16];
        last[..len - offset].copy_from_slice(&data[offset..]);
        accumulate(
            sums,
            load_block(&last, 0),
            factor(split(powers[blocks - 1 - k])),
        );
        k += 1;
    }
    k
}

#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`Pmull.hash_pmull_spec` proves every index in bounds"
)]
fn hash_pmull(
    powers: &[u128; AGGREGATE],
    aad: &[u8],
    ciphertext: &[u8],
    lengths: &[u8; 16],
) -> u128 {
    let zero = vdupq_n_u64(0);
    let blocks = aad.len().div_ceil(16) + ciphertext.len().div_ceil(16) + 1;
    if blocks <= AGGREGATE {
        let mut sums = [zero; 3];
        let mut k = accumulate_short(&mut sums, powers, aad, 0, blocks);
        k = accumulate_short(&mut sums, powers, ciphertext, k, blocks);
        k = accumulate_short(&mut sums, powers, lengths, k, blocks);
        assert!(k == blocks, "every block was multiplied once");
        return reduce_sums(&sums);
    }
    let mut pending = Pending {
        h: [(zero, zero); AGGREGATE],
        blocks: [zero; AGGREGATE],
        count: 0,
        y: zero,
    };
    let mut i = 0;
    // Bound: at most `AGGREGATE` iterations.
    while i < AGGREGATE && i < blocks {
        pending.h[i] = factor(split(powers[i]));
        i += 1;
    }
    pending.absorb(aad);
    pending.absorb(ciphertext);
    pending.push(load_block(lengths, 0));
    pending.flush();
    let y = pending.y;
    u128::from(vgetq_lane_u64::<1>(y)) | (u128::from(vgetq_lane_u64::<0>(y)) << 64)
}

const TWIST: u128 = (0xc2 << 120) | 1;
const FOLD: u64 = 0xc200_0000_0000_0000;

fn twist(h: u128) -> u128 {
    let mask = 0u128.wrapping_sub(h >> 127);
    (h << 1) ^ (mask & TWIST)
}

pub(crate) struct Twisted {
    h: [uint64x2_t; AGGREGATE],
    swapped: [uint64x2_t; AGGREGATE],
}

#[inline]
#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`PmullFused.twisted_spec` proves every index in bounds"
)]
pub(crate) fn twisted(powers: &[u128; AGGREGATE]) -> Twisted {
    let zero = vdupq_n_u64(0);
    let mut out = Twisted {
        h: [zero; AGGREGATE],
        swapped: [zero; AGGREGATE],
    };
    let mut i = 0;
    // Bound: `AGGREGATE` powers.
    while i < AGGREGATE {
        let h = split(twist(powers[i]));
        out.h[i] = h;
        out.swapped[i] = vextq_u64::<1>(h, h);
        i += 1;
    }
    out
}

#[inline]
#[target_feature(enable = "aes")]
fn product(sums: &mut [uint64x2_t; 3], x: uint64x2_t, h: uint64x2_t, swapped: uint64x2_t) {
    let high = vmull_p64(vgetq_lane_u64::<0>(x), vgetq_lane_u64::<0>(h));
    let low = vmull_high_p64(vreinterpretq_p64_u64(x), vreinterpretq_p64_u64(h));
    let cross0 = vmull_p64(vgetq_lane_u64::<0>(x), vgetq_lane_u64::<0>(swapped));
    let cross1 = vmull_high_p64(vreinterpretq_p64_u64(x), vreinterpretq_p64_u64(swapped));
    sums[0] = veorq_u64(sums[0], vreinterpretq_u64_p128(high));
    sums[1] = veorq_u64(sums[1], vreinterpretq_u64_p128(low));
    sums[2] = veorq_u64(
        sums[2],
        veorq_u64(
            vreinterpretq_u64_p128(cross0),
            vreinterpretq_u64_p128(cross1),
        ),
    );
}

#[inline]
#[target_feature(enable = "aes")]
fn reduce_twisted(sums: &[uint64x2_t; 3]) -> uint64x2_t {
    let zero = vdupq_n_u64(0);
    let fold = vdupq_n_u64(FOLD);
    let high = veorq_u64(sums[0], vextq_u64::<1>(sums[2], zero));
    let low = veorq_u64(sums[1], vextq_u64::<1>(zero, sums[2]));
    let first = vmull_high_p64(
        vreinterpretq_p64_u64(vextq_u64::<1>(sums[1], sums[1])),
        vreinterpretq_p64_u64(fold),
    );
    let first = vreinterpretq_u64_p128(first);
    let folded = veorq_u64(low, vextq_u64::<1>(first, first));
    let second = vmull_high_p64(vreinterpretq_p64_u64(folded), vreinterpretq_p64_u64(fold));
    let out = veorq_u64(high, veorq_u64(folded, vreinterpretq_u64_p128(second)));
    vextq_u64::<1>(out, out)
}

#[inline]
#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`PmullFused.run_spec` proves every index in bounds"
)]
pub(crate) fn run(twisted: &Twisted, y: uint64x2_t, data: &[u8]) -> uint64x2_t {
    assert!(data.len() == 16 * AGGREGATE, "a run is eight blocks");
    let zero = vdupq_n_u64(0);
    let mut x = [zero; AGGREGATE];
    let mut k = 0;
    // Bound: `AGGREGATE` blocks.
    while k < AGGREGATE {
        x[k] = load_block(data, 16 * k);
        k += 1;
    }
    let mut sums = [zero; 3];
    k = 1;
    // Bound: `AGGREGATE - 1` blocks after the first.
    while k < AGGREGATE {
        product(
            &mut sums,
            x[k],
            twisted.h[AGGREGATE - 1 - k],
            twisted.swapped[AGGREGATE - 1 - k],
        );
        k += 1;
    }
    product(
        &mut sums,
        veorq_u64(x[0], y),
        twisted.h[AGGREGATE - 1],
        twisted.swapped[AGGREGATE - 1],
    );
    reduce_twisted(&sums)
}

#[inline]
#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`PmullFused.start_spec` proves every index in bounds"
)]
pub(crate) fn start(powers: &[u128; AGGREGATE], twisted: &Twisted, aad: &[u8]) -> Pending {
    let zero = vdupq_n_u64(0);
    let mut pending = Pending {
        h: [(zero, zero); AGGREGATE],
        blocks: [zero; AGGREGATE],
        count: 0,
        y: zero,
    };
    let mut i = 0;
    // Bound: `AGGREGATE` powers.
    while i < AGGREGATE {
        pending.h[i] = factor(split(powers[i]));
        i += 1;
    }
    let len = aad.len();
    let mut offset = 0;
    // Bound: one run of eight blocks per iteration, `len / 128` iterations.
    while len - offset >= 16 * AGGREGATE {
        pending.y = run(twisted, pending.y, &aad[offset..offset + 16 * AGGREGATE]);
        offset += 16 * AGGREGATE;
    }
    pending.absorb_fused(&aad[offset..]);
    pending.flush();
    pending
}

#[inline]
#[target_feature(enable = "aes")]
pub(crate) fn state(pending: &Pending) -> uint64x2_t {
    pending.y
}

impl Pending {
    #[inline]
    #[target_feature(enable = "aes")]
    pub(crate) fn y_absorb(&mut self, y: uint64x2_t, data: &[u8]) {
        self.y = y;
        self.absorb_fused(data);
    }
}

#[inline]
#[target_feature(enable = "aes")]
pub(crate) fn finish(pending: &mut Pending, lengths: &[u8; 16]) -> u128 {
    pending.push(load_block(lengths, 0));
    pending.flush();
    let y = pending.y;
    u128::from(vgetq_lane_u64::<1>(y)) | (u128::from(vgetq_lane_u64::<0>(y)) << 64)
}
