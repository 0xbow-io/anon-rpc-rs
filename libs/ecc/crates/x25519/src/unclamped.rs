use ct_choice::hide;
use ct_wipe::Wipe;
use ecc_25519::{EdwardsPoint, FIELD_BYTES, FieldElement, Scalar, scalar};
use ecc_field::dit;

use crate::{clamp, ladder_step, position_bits};

pub const INTEGER_BITS: usize = 8 * FIELD_BYTES;
const SCALAR_BITS: usize = 253;
const COFACTOR_SHIFT: u32 = 3;

#[must_use]
pub fn x25519_unclamped(k: &Scalar, u: &[u8; FIELD_BYTES]) -> [u8; FIELD_BYTES] {
    let _dit = dit::Guard::set();
    let mut bytes = scalar::to_bytes(k);
    let out = multiply::<{ SCALAR_BITS + 1 }>(&bytes, u);
    bytes.wipe();
    out
}

#[must_use]
pub fn x25519_base_unclamped(k: &Scalar) -> [u8; FIELD_BYTES] {
    let _dit = dit::Guard::set();
    let mut bytes = scalar::to_bytes(k);
    let mut point = EdwardsPoint::mul_base(&bytes);
    let out = point.to_montgomery();
    bytes.wipe();
    point.wipe();
    out
}

#[must_use]
pub fn x25519_integer(k: &[u8; FIELD_BYTES], u: &[u8; FIELD_BYTES]) -> [u8; FIELD_BYTES] {
    multiply::<{ INTEGER_BITS + 1 }>(k, u)
}

#[must_use]
pub fn cofactor_integer(k: &Scalar) -> [u8; FIELD_BYTES] {
    let _dit = dit::Guard::set();
    let mut bytes = scalar::to_bytes(k);
    let out = shift_left(&bytes);
    bytes.wipe();
    out
}

pub struct ClampedChain(Scalar);

impl ClampedChain {
    #[must_use]
    #[cfg_attr(
        any(feature = "sim", feature = "fuzz"),
        expect(
            clippy::used_underscore_binding,
            reason = "only the simulation and fuzz builds check the range"
        )
    )]
    pub fn new(private_key: &[u8; FIELD_BYTES]) -> Self {
        let _dit = dit::Guard::set();
        let mut clamped = clamp(private_key);
        let mut eighth = shift_right(&clamped);
        let (k, _below) = scalar::from_canonical_bytes(&eighth);
        #[cfg(any(feature = "sim", feature = "fuzz"))]
        assert!(
            _below.to_bool(),
            "a clamped scalar over 8 is below 2^252, so below L"
        );
        clamped.wipe();
        eighth.wipe();
        Self(k)
    }

    pub fn blind(&mut self, factor: &[u8; FIELD_BYTES]) {
        let _dit = dit::Guard::set();
        let mut clamped = clamp(factor);
        let mut b = scalar::from_bytes_reduced(&clamped);
        self.0 = self.0.mul(&b);
        clamped.wipe();
        b.wipe();
    }

    #[must_use]
    pub fn x25519(&self, u: &[u8; FIELD_BYTES]) -> [u8; FIELD_BYTES] {
        let _dit = dit::Guard::set();
        let mut integer = cofactor_integer(&self.0);
        let out = x25519_integer(&integer, u);
        integer.wipe();
        out
    }
}

impl Drop for ClampedChain {
    fn drop(&mut self) {
        self.0.wipe();
    }
}

fn multiply<const N: usize>(k: &[u8; FIELD_BYTES], u: &[u8; FIELD_BYTES]) -> [u8; FIELD_BYTES] {
    let _dit = dit::Guard::set();
    let x1 = FieldElement::from_bytes(u);
    let (mut x2, mut z2) = ladder::<N>(k, &x1);
    let out = x2.mul(&z2.invert()).to_bytes();
    x2.wipe();
    z2.wipe();
    out
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `unclamped_swap_words_spec` proves every index in range"
)]
fn swap_words<const N: usize>(k: &[u8; FIELD_BYTES], swaps: &mut [u32; N]) {
    assert!(
        N == SCALAR_BITS + 1 || N == INTEGER_BITS + 1,
        "a ladder reads 253 or 256 bits"
    );
    #[cfg(any(feature = "sim", feature = "fuzz"))]
    assert!(
        N == INTEGER_BITS + 1 || k[FIELD_BYTES - 1] >> 5 == 0,
        "a scalar modulo L is below 2^253"
    );
    let mut previous = 0u32;
    let mut t = N - 1;
    // Bound: `t` falls by one each pass and stops at 0.
    while t > 0 {
        let byte = hide(u64::from(k[(t - 1) / 8])).to_le_bytes()[0];
        let bit = u32::from((byte >> ((t - 1) % 8)) & 1);
        swaps[t] = (bit ^ previous) | position_bits(t);
        previous = bit;
        t -= 1;
    }
    swaps[0] = previous | position_bits(0);
    core::hint::black_box(swaps);
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `unclamped_swap_at_spec` proves every index in range"
)]
fn swap_at<const N: usize>(swaps: &[u32; N], step: usize) -> u64 {
    u64::from((swaps[step] ^ position_bits(step)) & 1)
}

fn ladder<const N: usize>(
    k: &[u8; FIELD_BYTES],
    x1: &FieldElement,
) -> (FieldElement, FieldElement) {
    let mut x2 = FieldElement::ONE;
    let mut z2 = FieldElement::ZERO;
    let mut x3 = *x1;
    let mut z3 = FieldElement::ONE;
    let mut swaps = [0u32; N];
    swap_words::<N>(k, &mut swaps);
    let mut step = N - 1;
    // Bound: `step` falls by one each pass and stops at 0.
    while step > 0 {
        let swap = swap_at::<N>(&swaps, step);
        FieldElement::swap(&mut x2, &mut x3, swap);
        FieldElement::swap(&mut z2, &mut z3, swap);
        ladder_step(x1, &mut x2, &mut z2, &mut x3, &mut z3);
        step -= 1;
    }
    let swap = swap_at::<N>(&swaps, 0);
    swaps.wipe();
    FieldElement::swap(&mut x2, &mut x3, swap);
    FieldElement::swap(&mut z2, &mut z3, swap);
    (x2, z2)
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `shift_right_spec` proves every index in range"
)]
fn shift_right(bytes: &[u8; FIELD_BYTES]) -> [u8; FIELD_BYTES] {
    let mut out = [0u8; FIELD_BYTES];
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `FIELD_BYTES`.
    while i < FIELD_BYTES {
        let above = if i + 1 < FIELD_BYTES { bytes[i + 1] } else { 0 };
        out[i] = (bytes[i] >> COFACTOR_SHIFT) | (above << (8 - COFACTOR_SHIFT));
        i += 1;
    }
    out
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `shift_left_spec` proves every index in range"
)]
fn shift_left(bytes: &[u8; FIELD_BYTES]) -> [u8; FIELD_BYTES] {
    let mut out = [0u8; FIELD_BYTES];
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `FIELD_BYTES`.
    while i < FIELD_BYTES {
        let below = if i > 0 { bytes[i - 1] } else { 0 };
        out[i] = (bytes[i] << COFACTOR_SHIFT) | (below >> (8 - COFACTOR_SHIFT));
        i += 1;
    }
    out
}
