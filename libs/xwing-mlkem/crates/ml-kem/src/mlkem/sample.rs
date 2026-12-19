use ct_wipe::Wipe;

use crate::keccak::x2::SpongeX2;
use crate::keccak::{SHAKE_DS, SHAKE128_RATE, SHAKE256_RATE, Shake128};

use super::poly::{N, Poly, Q};

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `rejection_fill_spec` proves every index in range"
)]
fn rejection_fill(p: &mut Poly, filled: usize, block: &[u8; SHAKE128_RATE]) -> usize {
    let mut filled = filled;
    let mut i = 0;
    // Bound: `i` rises by one each pass to the 56 triples of one SHAKE128 block.
    while i < SHAKE128_RATE / 3 && filled < N {
        let (b0, b1, b2) = (
            u16::from(block[3 * i]),
            u16::from(block[3 * i + 1]),
            u16::from(block[3 * i + 2]),
        );
        let d1 = (b0 | (b1 << 8)) & 0x0fff;
        let d2 = (b1 >> 4) | (b2 << 4);
        if d1 < Q.cast_unsigned() {
            p.0[filled] = d1.cast_signed();
            filled += 1;
        }
        if d2 < Q.cast_unsigned() && filled < N {
            p.0[filled] = d2.cast_signed();
            filled += 1;
        }
        i += 1;
    }
    filled
}

const _: () = assert!(SHAKE128_RATE.is_multiple_of(3));

const SAMPLE_NTT_MAX_BLOCKS: usize = 5;

const _: () = assert!(SAMPLE_NTT_MAX_BLOCKS * SHAKE128_RATE == 280 * 3);

pub(crate) fn sample_ntt(rho: &[u8; 32], j: u8, i: u8) -> Poly {
    let mut input = [0u8; 34];
    input[..32].copy_from_slice(rho);
    input[32] = j;
    input[33] = i;
    let mut xof = Shake128::new();
    xof.update(&input);
    let mut reader = xof.finalize();
    let mut p = Poly::ZERO;
    let mut filled = 0;
    let mut block = [0u8; SHAKE128_RATE];
    let mut blocks = 0;
    while filled < N && blocks < SAMPLE_NTT_MAX_BLOCKS {
        reader.squeeze_block(&mut block);
        filled = rejection_fill(&mut p, filled, &block);
        blocks += 1;
    }
    assert!(
        filled == N,
        "SampleNTT fills a polynomial within its block bound"
    );
    p
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `sample_ntt_x2_spec` proves every index in range"
)]
pub(crate) fn sample_ntt_x2(rho: &[u8; 32], ji: [(u8, u8); 2]) -> [Poly; 2] {
    let mut inputs = [[0u8; 34]; 2];
    let mut k = 0;
    // Bound: `k` rises by one each pass to the constant `2`.
    while k < 2 {
        let mut b = 0;
        // Bound: `b` rises by one each pass to the constant `32`.
        while b < 32 {
            inputs[k][b] = rho[b];
            b += 1;
        }
        inputs[k][32] = ji[k].0;
        inputs[k][33] = ji[k].1;
        k += 1;
    }
    let mut xof = SpongeX2::<SHAKE128_RATE>::absorb_final([&inputs[0], &inputs[1]], SHAKE_DS);
    let (mut p0, mut p1) = (Poly::ZERO, Poly::ZERO);
    let (mut filled0, mut filled1) = (0, 0);
    let (mut b0, mut b1) = ([0u8; SHAKE128_RATE], [0u8; SHAKE128_RATE]);
    let mut blocks = 0;
    while (filled0 < N || filled1 < N) && blocks < SAMPLE_NTT_MAX_BLOCKS {
        xof.squeeze_blocks(&mut b0, &mut b1);
        filled0 = rejection_fill(&mut p0, filled0, &b0);
        filled1 = rejection_fill(&mut p1, filled1, &b1);
        blocks += 1;
    }
    assert!(
        filled0 == N && filled1 == N,
        "SampleNTT fills a polynomial within its block bound"
    );
    [p0, p1]
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `cbd2_spec` proves every index in range"
)]
pub(crate) fn cbd2<const L: usize>(bytes: &[u8; L], out: &mut Poly) {
    assert!(L >= 128);
    let mut group = 0;
    // Bound: `group` rises by one each pass to the constant `N / 8`.
    while group < N / 8 {
        let bits = u32::from_le_bytes([
            bytes[4 * group],
            bytes[4 * group + 1],
            bytes[4 * group + 2],
            bytes[4 * group + 3],
        ]);
        let sums = (bits & 0x5555_5555) + ((bits >> 1) & 0x5555_5555);
        let mut k = 0;
        // Bound: `k` rises by one each pass to the constant `8`.
        while k < 8 {
            let x = (sums >> (4 * k)) & 3;
            let y = (sums >> (4 * k + 2)) & 3;
            out.0[8 * group + k] = i16::from(x.to_le_bytes()[0]) - i16::from(y.to_le_bytes()[0]);
            k += 1;
        }
        group += 1;
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `prf_cbd2_x2_spec` proves every index in range"
)]
fn prf_cbd2_x2<const K: usize>(seed: &[u8; 32], n: usize, noise: &mut [[Poly; K]; 2]) {
    let mut inputs = [[0u8; 33]; 2];
    inputs[0][..32].copy_from_slice(seed);
    inputs[0][32] = nonce_byte(n);
    inputs[1][..32].copy_from_slice(seed);
    inputs[1][32] = nonce_byte(n + 1);
    let mut xof = SpongeX2::<SHAKE256_RATE>::absorb_final([&inputs[0], &inputs[1]], SHAKE_DS);
    let (mut b0, mut b1) = ([0u8; SHAKE256_RATE], [0u8; SHAKE256_RATE]);
    xof.squeeze_blocks(&mut b0, &mut b1);
    cbd2(&b0, &mut noise[n / K][n % K]);
    cbd2(&b1, &mut noise[(n + 1) / K][(n + 1) % K]);
    inputs.wipe();
    b0.wipe();
    b1.wipe();
}

pub(crate) fn noise_vectors<const K: usize>(seed: &[u8; 32], noise: &mut [[Poly; K]; 2]) {
    let mut n = 0;
    // Bound: `n` rises by one each pass to the constant `2 * K`.
    while n < 2 * K {
        prf_cbd2_x2(seed, n, noise);
        n += 2;
    }
}

#[expect(
    clippy::cast_possible_truncation,
    reason = "nonces are at most 2k for k of at most 4"
)]
pub(crate) const fn nonce_byte(nonce: usize) -> u8 {
    assert!(nonce <= 8, "a nonce is at most 2k");
    nonce as u8
}

pub(crate) fn prf_cbd2(seed: &[u8; 32], nonce: u8, out: &mut Poly) {
    let mut input = [0u8; 33];
    input[..32].copy_from_slice(seed);
    input[32] = nonce;
    let mut xof = crate::keccak::Shake256::new();
    xof.update(&input);
    let mut bytes = [0u8; 128];
    xof.finalize().squeeze(&mut bytes);
    cbd2(&bytes, out);
    input.wipe();
    bytes.wipe();
}
