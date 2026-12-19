use core::fmt;

use ct_wipe::Wipe;
use ecc_25519::{FIELD_BYTES, FieldElement};
use ecc_field::dit;

use crate::{clamp, ladder};

const CHUNK: usize = 32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LengthMismatch {
    pub points: usize,
    pub outputs: usize,
}

impl fmt::Display for LengthMismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "x25519 batch has {} points but {} output slots",
            self.points, self.outputs
        )
    }
}

impl core::error::Error for LengthMismatch {}

pub fn x25519_batch(
    scalar: &[u8; FIELD_BYTES],
    points: &[[u8; FIELD_BYTES]],
    out: &mut [[u8; FIELD_BYTES]],
) -> Result<(), LengthMismatch> {
    if points.len() != out.len() {
        return Err(LengthMismatch {
            points: points.len(),
            outputs: out.len(),
        });
    }
    out.copy_from_slice(points);
    x25519_batch_in_place(scalar, out);
    Ok(())
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `x25519_batch_in_place_spec` proves every index in range"
)]
pub fn x25519_batch_in_place(scalar: &[u8; FIELD_BYTES], points: &mut [[u8; FIELD_BYTES]]) {
    let _dit = dit::Guard::set();
    let mut k = clamp(scalar);
    let mut start = 0;
    // Bound: `start` moves at least one point further each pass and stops at the slice's length.
    while start < points.len() {
        let end = if points.len() - start < CHUNK {
            points.len()
        } else {
            start + CHUNK
        };
        run_chunk(&k, &mut points[start..end]);
        start = end;
    }
    k.wipe();
}

#[must_use]
pub fn x25519_batch_array<const N: usize>(
    scalar: &[u8; FIELD_BYTES],
    points: &[[u8; FIELD_BYTES]; N],
) -> [[u8; FIELD_BYTES]; N] {
    let mut out = *points;
    x25519_batch_in_place(scalar, &mut out);
    out
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `run_chunk_spec` proves every index in range"
)]
fn run_chunk(k: &[u8; FIELD_BYTES], io: &mut [[u8; FIELD_BYTES]]) {
    let len = io.len();
    assert!(len <= CHUNK, "a chunk of at most 32 points");
    let mut x = [FieldElement::ZERO; CHUNK];
    let mut z = [FieldElement::ZERO; CHUNK];
    let mut i = lane_ladders(k, io, &mut x, &mut z);
    // Bound: `i` rises by one each pass and stops at `len`.
    while i < len {
        (x[i], z[i]) = ladder(k, &FieldElement::from_bytes(&io[i]));
        i += 1;
    }
    invert_batch(&mut x, &mut z, len);
    i = 0;
    // Bound: `i` rises by one each pass and stops at `len`.
    while i < len {
        io[i] = x[i].mul(&z[i]).to_bytes();
        i += 1;
    }
    x.wipe();
    z.wipe();
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `invert_batch_spec` proves every index in range"
)]
fn invert_batch(x: &mut [FieldElement; CHUNK], z: &mut [FieldElement; CHUNK], n: usize) {
    let mut prefix = [FieldElement::ZERO; CHUNK];
    let mut acc = FieldElement::ONE;
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `n`.
    while i < n {
        let is_zero = z[i].is_zero();
        z[i] = FieldElement::select(&z[i], &FieldElement::ONE, is_zero);
        x[i] = FieldElement::select(&x[i], &FieldElement::ZERO, is_zero);
        prefix[i] = acc;
        acc = acc.mul(&z[i]);
        i += 1;
    }
    let mut inv = acc.invert();
    // Bound: `i` falls by one each pass and stops at 0.
    while i > 0 {
        i -= 1;
        let inverse = inv.mul(&prefix[i]);
        inv = inv.mul(&z[i]);
        z[i] = inverse;
    }
    prefix.wipe();
    acc.wipe();
    inv.wipe();
}

#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `lane_ladders_spec` proves every index in range"
)]
fn lane_ladders(
    k: &[u8; FIELD_BYTES],
    io: &[[u8; FIELD_BYTES]],
    x: &mut [FieldElement; CHUNK],
    z: &mut [FieldElement; CHUNK],
) -> usize {
    use crate::lanes::{LANES, Lanes4, ladder};

    let mut done = 0;
    // Bound: `done` rises by `LANES` each pass and stops when fewer points than that are left.
    while io.len() - done >= LANES {
        let mut us = [FieldElement::ZERO; LANES];
        let mut lane = 0;
        // Bound: `lane` rises by one each pass and stops at `LANES`.
        while lane < LANES {
            us[lane] = FieldElement::from_bytes(&io[done + lane]);
            lane += 1;
        }
        let (mut x2, mut z2) = ladder(k, &Lanes4::from_elements(&us));
        let mut xs = x2.to_elements();
        let mut zs = z2.to_elements();
        lane = 0;
        // Bound: `lane` rises by one each pass and stops at `LANES`.
        while lane < LANES {
            x[done + lane] = xs[lane];
            z[done + lane] = zs[lane];
            lane += 1;
        }
        x2.wipe();
        z2.wipe();
        xs.wipe();
        zs.wipe();
        done += LANES;
    }
    done
}

#[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
fn lane_ladders(
    _k: &[u8; FIELD_BYTES],
    _io: &[[u8; FIELD_BYTES]],
    _x: &mut [FieldElement; CHUNK],
    _z: &mut [FieldElement; CHUNK],
) -> usize {
    0
}
