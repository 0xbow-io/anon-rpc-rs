use curve25519_dalek_4::constants::{EIGHT_TORSION, X25519_BASEPOINT};
use curve25519_dalek_4::edwards::EdwardsPoint;
use curve25519_dalek_4::montgomery::MontgomeryPoint;
use curve25519_dalek_4::scalar::Scalar as TheirScalar;
use ecc_25519::scalar;
use x25519::{ClampedChain, x25519_base_unclamped, x25519_integer, x25519_unclamped};

use crate::common::{Counts, Names, comparator_self_test, hex, offset};

type Bytes = [u8; 32];

pub const FACTORS_MAX: usize = 5;
pub const INPUT_BYTES: usize = 64 + 32 + 32 + 32 + 2 + 32 * FACTORS_MAX;

const P_BE: Bytes = hex(b"7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed");

pub const CHECKS: [&str; 7] = [
    "scalar-wide",
    "scalar-reduced",
    "scalar-mul",
    "unclamped",
    "unclamped-base",
    "integer",
    "clamped-chain",
];
const SCALAR_WIDE: usize = 0;
const SCALAR_REDUCED: usize = 1;
const SCALAR_MUL: usize = 2;
const UNCLAMPED: usize = 3;
const UNCLAMPED_BASE: usize = 4;
const INTEGER: usize = 5;
const CLAMPED_CHAIN: usize = 6;

pub const CANARIES: [&str; 3] = [
    "unclamped-clamps",
    "integer-drops-bit-255",
    "chain-skips-last-factor",
];
const CLAMPS: usize = 0;
const DROPS_BIT_255: usize = 1;
const SKIPS_LAST: usize = 2;

pub static NAMES: Names = Names {
    checks: &CHECKS,
    canaries: &CANARIES,
    expected: &[],
};

struct Input {
    wide: [u8; 64],
    integer: Bytes,
    other: Bytes,
    point_raw: Bytes,
    form: u8,
    factor_count: usize,
    factors: [Bytes; FACTORS_MAX],
    key: Bytes,
}

fn take<const W: usize>(data: &mut &[u8]) -> [u8; W] {
    let mut out = [0u8; W];
    let (head, rest) = data.split_at(data.len().min(W));
    out[..head.len()].copy_from_slice(head);
    *data = rest;
    out
}

fn read(mut data: &[u8]) -> Input {
    let wide = take::<64>(&mut data);
    let integer = take::<32>(&mut data);
    let other = take::<32>(&mut data);
    let point_raw = take::<32>(&mut data);
    let [form, count] = take::<2>(&mut data);
    let mut factors = [[0u8; 32]; FACTORS_MAX];
    for factor in &mut factors {
        *factor = take::<32>(&mut data);
    }
    let key = take::<32>(&mut data);
    Input {
        wide,
        integer,
        other,
        point_raw,
        form,
        factor_count: 1 + usize::from(count) % FACTORS_MAX,
        factors,
        key,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Shape {
    Any,
    PrimeOrder,
    Torsioned,
}

fn shaped(raw: Bytes, form: u8) -> (Bytes, Shape) {
    let torsion = EIGHT_TORSION[usize::from(raw[1]) % EIGHT_TORSION.len()];
    let multiple = TheirScalar::from_bytes_mod_order(raw);
    let multiple = if multiple == TheirScalar::ZERO { TheirScalar::ONE } else { multiple };
    let prime = EdwardsPoint::mul_base(&multiple);
    match form % 8 {
        0 | 1 => (prime.to_montgomery().to_bytes(), Shape::PrimeOrder),
        2 | 3 => ((prime + torsion).to_montgomery().to_bytes(), Shape::Torsioned),
        4 => (torsion.to_montgomery().to_bytes(), Shape::Torsioned),
        5 => {
            let mut out = offset(&P_BE, raw[0]);
            out.reverse();
            (out, Shape::Any)
        }
        6 => {
            let mut out = raw;
            out[31] |= 0x80;
            (out, Shape::Any)
        }
        _ => (raw, Shape::Any),
    }
}

pub fn check(data: &[u8], counts: &mut Counts) {
    let input = read(data);
    comparator_self_test(&input.integer);
    counts.inputs += 1;
    let (point, shape) = shaped(input.point_raw, input.form);
    let (ours, theirs) = scalars(&input, counts);
    multiplications(&ours, &theirs, &point, shape, counts);
    integer(&input.integer, &point, shape, counts);
    if shape != Shape::Any {
        chain(&input, &point, shape, counts);
    }
}

fn scalars(input: &Input, counts: &mut Counts) -> (x25519::Scalar, TheirScalar) {
    counts.evaluate(SCALAR_WIDE);
    let ours = scalar::from_wide_bytes(&input.wide);
    let theirs = TheirScalar::from_bytes_mod_order_wide(&input.wide);
    counts.agree(SCALAR_WIDE, "curve25519-dalek 4.1.3", &scalar::to_bytes(&ours), theirs.as_bytes());
    counts.evaluate(SCALAR_REDUCED);
    let other = scalar::from_bytes_reduced(&input.other);
    let their_other = TheirScalar::from_bytes_mod_order(input.other);
    counts.agree(
        SCALAR_REDUCED,
        "curve25519-dalek 4.1.3",
        &scalar::to_bytes(&other),
        their_other.as_bytes(),
    );
    counts.evaluate(SCALAR_MUL);
    let product = ours.mul(&other);
    let their_product = theirs * their_other;
    counts.agree(
        SCALAR_MUL,
        "curve25519-dalek 4.1.3",
        &scalar::to_bytes(&product),
        their_product.as_bytes(),
    );
    if input.form & 0x10 == 0 {
        (ours, theirs)
    } else {
        (product, their_product)
    }
}

fn multiplications(
    ours: &x25519::Scalar,
    theirs: &TheirScalar,
    point: &Bytes,
    shape: Shape,
    counts: &mut Counts,
) {
    counts.evaluate(UNCLAMPED);
    let expected = (MontgomeryPoint(*point) * theirs).to_bytes();
    counts.agree(UNCLAMPED, "MontgomeryPoint * Scalar", &x25519_unclamped(ours, point), &expected);
    counts.evaluate(UNCLAMPED_BASE);
    counts.agree(
        UNCLAMPED_BASE,
        "X25519_BASEPOINT * Scalar",
        &x25519_base_unclamped(ours),
        &(X25519_BASEPOINT * theirs).to_bytes(),
    );
    let clamped = TheirScalar::from_bytes_mod_order(x25519::clamp(&theirs.to_bytes()));
    counts.canary(
        CLAMPS,
        shape == Shape::PrimeOrder && clamped != *theirs && clamped != -theirs,
        &x25519::x25519(&theirs.to_bytes(), point),
        &expected,
    );
}

fn bits_be(k: &Bytes) -> impl Iterator<Item = bool> + '_ {
    (0..256).rev().map(move |i| (k[i / 8] >> (i % 8)) & 1 == 1)
}

fn integer(k: &Bytes, point: &Bytes, shape: Shape, counts: &mut Counts) {
    counts.evaluate(INTEGER);
    let expected = MontgomeryPoint(*point).mul_bits_be(bits_be(k)).to_bytes();
    counts.agree(INTEGER, "MontgomeryPoint::mul_bits_be", &x25519_integer(k, point), &expected);
    let mut dropped = *k;
    dropped[31] &= 0x7f;
    let full = wide_integer(k);
    let low = wide_integer(&dropped);
    counts.canary(
        DROPS_BIT_255,
        shape == Shape::PrimeOrder && full != low && full != -low,
        &x25519_integer(&dropped, point),
        &expected,
    );
}

fn wide_integer(k: &Bytes) -> TheirScalar {
    let mut wide = [0u8; 64];
    wide[..32].copy_from_slice(k);
    TheirScalar::from_bytes_mod_order_wide(&wide)
}

fn chain(input: &Input, point: &Bytes, shape: Shape, counts: &mut Counts) {
    counts.evaluate(CLAMPED_CHAIN);
    let factors = &input.factors[..input.factor_count];
    let mut chained = x25519_dalek::x25519(input.key, *point);
    let mut collapsed = ClampedChain::new(&input.key);
    let mut before_last = None;
    for (i, factor) in factors.iter().enumerate() {
        if i + 1 == factors.len() {
            before_last = Some(collapsed.x25519(point));
        }
        chained = x25519_dalek::x25519(*factor, chained);
        collapsed.blind(factor);
    }
    counts.agree(CLAMPED_CHAIN, "chained x25519-dalek", &collapsed.x25519(point), &chained);
    let last = TheirScalar::from_bytes_mod_order(x25519::clamp(&factors[factors.len() - 1]));
    counts.canary(
        SKIPS_LAST,
        shape == Shape::PrimeOrder && last != TheirScalar::ONE && last != -TheirScalar::ONE,
        &before_last.expect("at least one factor"),
        &chained,
    );
}
