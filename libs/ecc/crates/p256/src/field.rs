use ecc_field::{Choice, Fe, FieldParams, Modulus, limbs_from_be_bytes};

pub(crate) const LIMBS: usize = 4;

pub const FIELD_BYTES: usize = 32;

const P: [u64; LIMBS] = [
    0xffff_ffff_ffff_ffff,
    0x0000_0000_ffff_ffff,
    0x0000_0000_0000_0000,
    0xffff_ffff_0000_0001,
];

const N: [u64; LIMBS] = [
    0xf3b9_cac2_fc63_2551,
    0xbce6_faad_a717_9e84,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_0000_0000,
];

const SQRT_EXPONENT: [u64; LIMBS] = [
    0x0000_0000_0000_0000,
    0x0000_0000_4000_0000,
    0x4000_0000_0000_0000,
    0x3fff_ffff_c000_0000,
];

#[derive(Clone, Copy, Debug)]
pub struct BaseField;

impl FieldParams<LIMBS> for BaseField {
    const MODULUS: Modulus<LIMBS> = Modulus::new(P);
}

#[derive(Clone, Copy, Debug)]
pub struct ScalarField;

impl FieldParams<LIMBS> for ScalarField {
    const MODULUS: Modulus<LIMBS> = Modulus::new(N);
}

pub type FieldElement = Fe<LIMBS, BaseField>;

pub type Scalar = Fe<LIMBS, ScalarField>;

pub(crate) const fn order() -> &'static [u64; LIMBS] {
    &N
}

pub(crate) fn sqrt(a: &FieldElement) -> (FieldElement, Choice) {
    let root = a.pow_vartime(&SQRT_EXPONENT);
    (root, root.square().ct_eq(a))
}

pub(crate) const fn limbs_of(bytes: &[u8; FIELD_BYTES]) -> [u64; LIMBS] {
    limbs_from_be_bytes(bytes)
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `sub_limbs_spec` proves every index in range"
)]
const fn sub_limbs(a: &[u64; LIMBS], b: &[u64; LIMBS]) -> ([u64; LIMBS], u64) {
    let mut out = [0u64; LIMBS];
    let mut borrow = 0u64;
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `LIMBS`.
    while i < LIMBS {
        let (d, b1) = a[i].overflowing_sub(b[i]);
        let (d, b2) = d.overflowing_sub(borrow);
        out[i] = d;
        borrow = (b1 | b2) as u64;
        i += 1;
    }
    (out, borrow)
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `reduce_once_spec` proves every index in range"
)]
pub(crate) fn reduce_once(value: &[u64; LIMBS], modulus: &[u64; LIMBS]) -> [u64; LIMBS] {
    let (reduced, borrow) = sub_limbs(value, modulus);
    let keep = Choice::from_bit(borrow).mask();
    let mut out = [0u64; LIMBS];
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `LIMBS`.
    while i < LIMBS {
        out[i] = reduced[i] ^ (keep & (reduced[i] ^ value[i]));
        i += 1;
    }
    out
}

pub(crate) fn scalar_reduced(bytes: &[u8; FIELD_BYTES]) -> Scalar {
    let (scalar, below) = Scalar::from_canonical(&reduce_once(&limbs_of(bytes), &N));
    assert!(below.to_bool(), "a value below 2n reduces below n");
    scalar
}
