use keccak_kmac::x2::SpongeX2;
use keccak_kmac::x4::SpongeX4;
use keccak_kmac::{Domain, SHAKE128_RATE, SHAKE256_RATE, Shake128, Shake256, Shake256Reader};

use crate::params::{N, Q, RHO_BYTES};

const TABLE3_REJ_NTT_POLY_BYTES: usize = 894;
const TABLE3_REJ_NTT_POLY_ITERATIONS: usize = 298;
const TABLE3_SAMPLE_IN_BALL_BYTES: usize = 221;

pub(crate) const REJ_NTT_POLY_MAX_BLOCKS: usize = 6;

const _: () = assert!(REJ_NTT_POLY_MAX_BLOCKS * SHAKE128_RATE >= TABLE3_REJ_NTT_POLY_BYTES);
const _: () =
    assert!(REJ_NTT_POLY_MAX_BLOCKS * TRIPLES_PER_BLOCK >= TABLE3_REJ_NTT_POLY_ITERATIONS);

pub(crate) const SAMPLE_IN_BALL_MAX_BLOCKS: usize = 2;

const _: () = assert!(SAMPLE_IN_BALL_MAX_BLOCKS * SHAKE256_RATE >= TABLE3_SAMPLE_IN_BALL_BYTES);

const TRIPLES_PER_BLOCK: usize = SHAKE128_RATE / 3;

const _: () = assert!(SHAKE128_RATE.is_multiple_of(3));

pub(crate) const A_SEED_BYTES: usize = RHO_BYTES + 2;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct SamplingBound;

#[inline]
#[expect(
    clippy::cast_possible_truncation,
    reason = "FIPS 204 Algorithm 32 encodes r and s with IntegerToBytes(·, 1), their low byte"
)]
pub(crate) fn a_seed(rho: &[u8; RHO_BYTES], r: usize, s: usize) -> [u8; A_SEED_BYTES] {
    let mut seed = [0u8; A_SEED_BYTES];
    seed[..RHO_BYTES].copy_from_slice(rho);
    seed[RHO_BYTES] = s as u8;
    seed[RHO_BYTES + 1] = r as u8;
    seed
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `fill_spec` proves every index in range"
)]
fn rej_ntt_fill(block: &[u8; SHAKE128_RATE], poly: &mut [i32; N], filled: usize) -> usize {
    let mut filled = filled;
    let mut t = 0;
    // Bound: `t` rises by one to TRIPLES_PER_BLOCK.
    while t < TRIPLES_PER_BLOCK && filled < N {
        let z = i32::from(block[3 * t])
            | (i32::from(block[3 * t + 1]) << 8)
            | (i32::from(block[3 * t + 2] & 0x7f) << 16);
        if z < Q {
            poly[filled] = z;
            filled += 1;
        }
        t += 1;
    }
    filled
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `rej_ntt_poly_x4_spec` proves every index in range"
)]
pub(crate) fn rej_ntt_poly_x4(
    seeds: &[[u8; A_SEED_BYTES]; 4],
    out: &mut [[i32; N]; 4],
) -> Result<(), SamplingBound> {
    let mut sponge = SpongeX4::<SHAKE128_RATE>::absorb_final(
        [&seeds[0][..], &seeds[1][..], &seeds[2][..], &seeds[3][..]],
        Domain::SHAKE,
    );
    let mut blocks = [[0u8; SHAKE128_RATE]; 4];
    let mut filled = [0usize; 4];
    let mut round = 0;
    while round < REJ_NTT_POLY_MAX_BLOCKS {
        sponge.squeeze_blocks(&mut blocks);
        let mut lane = 0;
        // Bound: `lane` rises by one to four.
        while lane < 4 {
            filled[lane] = rej_ntt_fill(&blocks[lane], &mut out[lane], filled[lane]);
            lane += 1;
        }
        if filled == [N; 4] {
            return Ok(());
        }
        round += 1;
    }
    Err(SamplingBound)
}

pub(crate) fn rej_ntt_poly_x2(
    seeds: &[[u8; A_SEED_BYTES]; 4],
    out: &mut [[i32; N]; 4],
) -> Result<(), SamplingBound> {
    let mut sponge =
        SpongeX2::<SHAKE128_RATE>::absorb_final([&seeds[0][..], &seeds[1][..]], Domain::SHAKE);
    let mut block_a = [0u8; SHAKE128_RATE];
    let mut block_b = [0u8; SHAKE128_RATE];
    let mut filled_a = 0;
    let mut filled_b = 0;
    let mut round = 0;
    while round < REJ_NTT_POLY_MAX_BLOCKS {
        sponge.squeeze_blocks(&mut block_a, &mut block_b);
        filled_a = rej_ntt_fill(&block_a, &mut out[0], filled_a);
        filled_b = rej_ntt_fill(&block_b, &mut out[1], filled_b);
        if filled_a == N && filled_b == N {
            return Ok(());
        }
        round += 1;
    }
    Err(SamplingBound)
}

pub(crate) fn rej_ntt_poly(
    seed: &[u8; A_SEED_BYTES],
    out: &mut [i32; N],
) -> Result<(), SamplingBound> {
    let mut absorber = Shake128::new();
    absorber.update(seed);
    let mut reader = absorber.finalize();
    let mut block = [0u8; SHAKE128_RATE];
    let mut filled = 0;
    let mut round = 0;
    while round < REJ_NTT_POLY_MAX_BLOCKS {
        reader.squeeze_block(&mut block);
        filled = rej_ntt_fill(&block, out, filled);
        if filled == N {
            return Ok(());
        }
        round += 1;
    }
    Err(SamplingBound)
}

const SIGN_BYTES: usize = 8;

struct BallStream {
    reader: Shake256Reader,
    block: [u8; SHAKE256_RATE],
    blocks: usize,
    pos: usize,
}

impl BallStream {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `next_spec` proves every index in range"
    )]
    fn next(&mut self) -> Result<u8, SamplingBound> {
        if self.pos == SHAKE256_RATE {
            if self.blocks == SAMPLE_IN_BALL_MAX_BLOCKS {
                return Err(SamplingBound);
            }
            self.reader.squeeze_block(&mut self.block);
            self.blocks += 1;
            self.pos = 0;
        }
        let byte = self.block[self.pos];
        self.pos += 1;
        Ok(byte)
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `signs_spec` proves every index in range"
    )]
    fn signs(&mut self) -> Result<u64, SamplingBound> {
        let mut bytes = [0u8; SIGN_BYTES];
        let mut b = 0;
        // Bound: `b` rises by one to SIGN_BYTES, or `next` refuses.
        while b < SIGN_BYTES {
            bytes[b] = self.next()?;
            b += 1;
        }
        Ok(u64::from_le_bytes(bytes))
    }

    fn index_at_most(&mut self, i: usize) -> Result<usize, SamplingBound> {
        let mut j = usize::from(self.next()?);
        // Bound: each pass reads one byte, and `next` refuses once SAMPLE_IN_BALL_MAX_BLOCKS blocks are read.
        while j > i {
            j = usize::from(self.next()?);
        }
        Ok(j)
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `sample_in_ball_spec` proves every index in range"
)]
pub(crate) fn sample_in_ball(
    c_tilde: &[u8],
    tau: usize,
    c: &mut [i32; N],
) -> Result<(), SamplingBound> {
    assert!(tau > 0 && tau < N);
    let mut absorber = Shake256::new();
    absorber.update(c_tilde);
    let mut stream = BallStream {
        reader: absorber.finalize(),
        block: [0u8; SHAKE256_RATE],
        blocks: 0,
        pos: SHAKE256_RATE,
    };
    let signs = stream.signs()?;
    *c = [0; N];
    let mut i = N - tau;
    // Bound: `i` rises by one to N, or a draw refuses.
    while i < N {
        let j = stream.index_at_most(i)?;
        c[i] = c[j];
        let bit = (signs >> (i + tau - N)) & 1;
        c[j] = 1 - 2 * i32::from(bit == 1);
        i += 1;
    }
    Ok(())
}
