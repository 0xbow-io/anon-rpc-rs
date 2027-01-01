#![no_std]
#![forbid(unsafe_code)]
#![cfg_attr(
    not(test),
    deny(
        clippy::expect_used,
        clippy::get_unwrap,
        clippy::indexing_slicing,
        clippy::multiple_unsafe_ops_per_block,
        clippy::panic,
        clippy::todo,
        clippy::undocumented_unsafe_blocks,
        clippy::unimplemented,
        clippy::unreachable,
        clippy::unwrap_used
    )
)]

use ct_choice::hide;
use ct_wipe::Wipe;
use ecc_25519::{EdwardsPoint, FIELD_BYTES, FieldElement};
use ecc_field::{Choice, dit};

mod batch;
#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
mod lanes;
mod unclamped;

pub use batch::{LengthMismatch, x25519_batch, x25519_batch_array, x25519_batch_in_place};
pub use ecc_25519::Scalar;
pub use unclamped::{
    ClampedChain, INTEGER_BITS, cofactor_integer, x25519_base_unclamped, x25519_integer,
    x25519_unclamped,
};

pub const BASE_POINT: [u8; FIELD_BYTES] = {
    let mut u = [0u8; FIELD_BYTES];
    u[0] = 9;
    u
};

const TOP_STEP: usize = 253;
const LOW_BITS: usize = 3;

#[must_use]
pub const fn clamp(scalar: &[u8; FIELD_BYTES]) -> [u8; FIELD_BYTES] {
    let mut k = *scalar;
    k[0] &= 0b1111_1000;
    k[FIELD_BYTES - 1] &= 0x7f;
    k[FIELD_BYTES - 1] |= 0x40;
    k
}

#[expect(clippy::cast_possible_truncation, reason = "`t & 0xff` fits 32 bits")]
const fn position_bits(t: usize) -> u32 {
    ((t & 0xff) as u32 + 1).wrapping_mul(0x9e37_79b9) & 0xffff_fffe
}

#[must_use]
pub fn x25519(scalar: &[u8; FIELD_BYTES], u: &[u8; FIELD_BYTES]) -> [u8; FIELD_BYTES] {
    let _dit = dit::Guard::set();
    let mut k = clamp(scalar);
    let x1 = FieldElement::from_bytes(u);
    let (mut x2, mut z2) = ladder(&k, &x1);
    let out = x2.mul(&z2.invert()).to_bytes();
    k.wipe();
    x2.wipe();
    z2.wipe();
    out
}

#[must_use]
pub fn x25519_base(scalar: &[u8; FIELD_BYTES]) -> [u8; FIELD_BYTES] {
    let _dit = dit::Guard::set();
    let mut k = clamp(scalar);
    let mut point = EdwardsPoint::mul_base(&k);
    let out = point.to_montgomery();
    k.wipe();
    point.wipe();
    out
}

#[must_use]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `is_contributory_spec` proves every index in range"
)]
pub fn is_contributory(shared: &[u8; FIELD_BYTES]) -> Choice {
    let mut acc = 0u64;
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `FIELD_BYTES`.
    while i < FIELD_BYTES {
        acc |= u64::from(shared[i]);
        i += 1;
    }
    Choice::from_eq(acc, 0).complement()
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `swap_words_spec` proves every index in range"
)]
fn swap_words(k: &[u8; FIELD_BYTES], swaps: &mut [u32; TOP_STEP + 1]) {
    #[cfg(any(feature = "sim", feature = "fuzz"))]
    assert!(
        k[FIELD_BYTES - 1] >> 6 == 1,
        "a clamped scalar has bit 255 clear and bit 254 set, so the ladder starts swapped"
    );
    let mut previous = 1u32;
    let mut t = TOP_STEP;
    // Bound: `t` falls by one each pass and stops below `LOW_BITS`.
    while t >= LOW_BITS {
        let byte = hide(u64::from(k[t / 8])).to_le_bytes()[0];
        let bit = u32::from((byte >> (t % 8)) & 1);
        swaps[t] = (bit ^ previous) | position_bits(t);
        previous = bit;
        t -= 1;
    }
    swaps[LOW_BITS - 1] = previous | position_bits(LOW_BITS - 1);
    core::hint::black_box(swaps);
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `swap_at_spec` proves every index in range"
)]
fn swap_at(swaps: &[u32; TOP_STEP + 1], step: usize) -> u32 {
    (swaps[step] ^ position_bits(step)) & 1
}

fn ladder(k: &[u8; FIELD_BYTES], x1: &FieldElement) -> (FieldElement, FieldElement) {
    let mut x2 = *x1;
    let mut z2 = FieldElement::ONE;
    double(&mut x2, &mut z2);
    let mut x3 = *x1;
    let mut z3 = FieldElement::ONE;
    #[cfg(any(feature = "sim", feature = "fuzz"))]
    assert_pair_after_bit_254(x1, (&x2, &z2), (&x3, &z3));
    let mut swaps = [0u32; TOP_STEP + 1];
    swap_words(k, &mut swaps);
    let mut step = TOP_STEP;
    // Bound: `step` falls by one each pass and stops below `LOW_BITS`.
    while step >= LOW_BITS {
        let swap = u64::from(swap_at(&swaps, step));
        FieldElement::swap(&mut x2, &mut x3, swap);
        FieldElement::swap(&mut z2, &mut z3, swap);
        ladder_step(x1, &mut x2, &mut z2, &mut x3, &mut z3);
        step -= 1;
    }
    let swap = u64::from(swap_at(&swaps, LOW_BITS - 1));
    swaps.wipe();
    FieldElement::swap(&mut x2, &mut x3, swap);
    FieldElement::swap(&mut z2, &mut z3, swap);
    let mut doubling = 0;
    // Bound: `doubling` rises by one each pass and stops at `LOW_BITS`.
    while doubling < LOW_BITS {
        double(&mut x2, &mut z2);
        doubling += 1;
    }
    (x2, z2)
}

#[cfg(any(feature = "sim", feature = "fuzz"))]
fn assert_pair_after_bit_254(
    x1: &FieldElement,
    (x2, z2): (&FieldElement, &FieldElement),
    (x3, z3): (&FieldElement, &FieldElement),
) {
    let mut doubled = (*x1, FieldElement::ONE);
    let mut single = (FieldElement::ONE, FieldElement::ZERO);
    ladder_step(
        x1,
        &mut doubled.0,
        &mut doubled.1,
        &mut single.0,
        &mut single.1,
    );
    assert!(
        x2.mul(&doubled.1).ct_eq(&doubled.0.mul(z2)).to_bool(),
        "after bit 254 the first point is 2P"
    );
    assert!(
        x3.mul(&single.1).ct_eq(&single.0.mul(z3)).to_bool(),
        "after bit 254 the second point is P"
    );
}

fn double(x2: &mut FieldElement, z2: &mut FieldElement) {
    let aa = x2.add_for_mul(z2).square();
    let bb = x2.sub_for_mul(z2).square();
    let spread = aa.sub_for_mul(&bb);
    *x2 = aa.mul(&bb);
    *z2 = aa.add_for_mul(&spread.mul_a24()).mul_sum(&spread);
}

fn ladder_step(
    x1: &FieldElement,
    x2: &mut FieldElement,
    z2: &mut FieldElement,
    x3: &mut FieldElement,
    z3: &mut FieldElement,
) {
    let sum2 = x2.add_for_mul(z2);
    let diff2 = x2.sub_for_mul(z2);
    let sum3 = x3.add_for_mul(z3);
    let diff3 = x3.sub_for_mul(z3);
    let da = diff3.mul_sum(&sum2);
    let cb = sum3.mul_sum(&diff2);
    let aa = sum2.square();
    let bb = diff2.square();
    *x3 = da.add_for_mul(&cb).square();
    *z3 = x1.mul(&da.sub_for_mul(&cb).square());
    let spread = aa.sub_for_mul(&bb);
    *x2 = aa.mul(&bb);
    *z2 = spread.mul_sum(&aa.add_for_mul(&spread.mul_a24()));
}
