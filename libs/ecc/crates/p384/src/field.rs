use ecc_field::{Choice, Fe, FieldParams, Modulus};

pub(crate) const LIMBS: usize = 6;

pub const FIELD_BYTES: usize = 48;

const P: [u64; LIMBS] = [
    0x0000_0000_ffff_ffff,
    0xffff_ffff_0000_0000,
    0xffff_ffff_ffff_fffe,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
];

const N: [u64; LIMBS] = [
    0xecec_196a_ccc5_2973,
    0x581a_0db2_48b0_a77a,
    0xc763_4d81_f437_2ddf,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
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

#[cfg_attr(not(target_arch = "wasm32"), inline(never))]
#[cfg_attr(target_arch = "wasm32", inline)]
pub(crate) const fn mul(a: &FieldElement, b: &FieldElement) -> FieldElement {
    a.mul(b)
}

#[cfg_attr(not(target_arch = "wasm32"), inline(never))]
#[cfg_attr(target_arch = "wasm32", inline)]
pub(crate) const fn square(a: &FieldElement) -> FieldElement {
    a.square()
}

const fn squarings(a: &FieldElement, count: usize) -> FieldElement {
    let mut out = *a;
    let mut done = 0;
    // Bound: `done` rises by one each pass and stops at `count`, a constant of each call.
    while done < count {
        out = square(&out);
        done += 1;
    }
    out
}

struct Ones {
    x1: FieldElement,
    x30: FieldElement,
    x32: FieldElement,
    x255: FieldElement,
}

const fn ones(a: &FieldElement) -> Ones {
    let x1 = *a;
    let x2 = mul(&squarings(&x1, 1), &x1);
    let x3 = mul(&squarings(&x2, 1), &x1);
    let x6 = mul(&squarings(&x3, 3), &x3);
    let x12 = mul(&squarings(&x6, 6), &x6);
    let x15 = mul(&squarings(&x12, 3), &x3);
    let x30 = mul(&squarings(&x15, 15), &x15);
    let x32 = mul(&squarings(&x30, 2), &x2);
    let x60 = mul(&squarings(&x30, 30), &x30);
    let x120 = mul(&squarings(&x60, 60), &x60);
    let x240 = mul(&squarings(&x120, 120), &x120);
    let x255 = mul(&squarings(&x240, 15), &x15);
    Ones { x1, x30, x32, x255 }
}

pub(crate) const fn invert(a: &FieldElement) -> FieldElement {
    let runs = ones(a);
    let t = mul(&squarings(&runs.x255, 33), &runs.x32);
    let t = mul(&squarings(&t, 94), &runs.x30);
    mul(&squarings(&t, 2), &runs.x1)
}

pub(crate) fn sqrt(a: &FieldElement) -> (FieldElement, Choice) {
    let runs = ones(a);
    let t = mul(&squarings(&runs.x255, 33), &runs.x32);
    let t = mul(&squarings(&t, 64), &runs.x1);
    let root = squarings(&t, 30);
    (root, square(&root).ct_eq(a))
}
