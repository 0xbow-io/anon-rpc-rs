use ecc_field::{Choice, Fe, FieldParams, Modulus, limbs_from_be_bytes};

pub(crate) use crate::base_field::FieldElement;

pub(crate) const LIMBS: usize = 4;

pub const FIELD_BYTES: usize = 32;

pub(crate) const P: [u64; LIMBS] = [
    0xffff_fffe_ffff_fc2f,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
];

pub(crate) const P_MODULUS: Modulus<LIMBS> = Modulus::new(P);

const N: [u64; LIMBS] = [
    0xbfd2_5e8c_d036_4141,
    0xbaae_dce6_af48_a03b,
    0xffff_ffff_ffff_fffe,
    0xffff_ffff_ffff_ffff,
];

pub(crate) const HALF_N: [u64; LIMBS] = [
    0xdfe9_2f46_681b_20a0,
    0x5d57_6e73_57a4_501d,
    0xffff_ffff_ffff_ffff,
    0x7fff_ffff_ffff_ffff,
];

#[derive(Clone, Copy, Debug)]
pub struct ScalarField;

impl FieldParams<LIMBS> for ScalarField {
    const MODULUS: Modulus<LIMBS> = Modulus::new(N);
}

pub type Scalar = Fe<LIMBS, ScalarField>;

pub(crate) const fn order() -> &'static [u64; LIMBS] {
    &N
}

pub(crate) fn sqrt(a: &FieldElement) -> (FieldElement, Choice) {
    let root = a.sqrt_candidate();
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

pub(crate) const fn scalar_reduced(bytes: &[u8; FIELD_BYTES]) -> Scalar {
    Scalar::from_limbs_reduced(&limbs_of(bytes))
}

pub(crate) fn is_high(value: &[u64; LIMBS]) -> Choice {
    Choice::from_bit(sub_limbs(&HALF_N, value).1)
}
