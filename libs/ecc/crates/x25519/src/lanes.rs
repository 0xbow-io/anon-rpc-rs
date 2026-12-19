use core::arch::wasm32::{
    i32x4_add, i32x4_mul, i32x4_shuffle, i32x4_sub, i64x2_add, i64x2_shl, u32x4,
    u32x4_extract_lane, u32x4_splat, u64x2_extmul_high_u32x4, u64x2_extmul_low_u32x4, u64x2_shr,
    v128, v128_and, v128_xor,
};

use ecc_25519::{FIELD_BYTES, FieldElement};

use crate::{LOW_BITS, TOP_STEP, swap_at, swap_words};

pub(crate) const LANES: usize = 4;
const LIMBS: usize = 10;
const MASK26: u32 = (1 << 26) - 1;
const MASK25: u32 = (1 << 25) - 1;

const TWO_P: [u32; LIMBS] = [
    2 * (MASK26 - 18),
    2 * MASK25,
    2 * MASK26,
    2 * MASK25,
    2 * MASK26,
    2 * MASK25,
    2 * MASK26,
    2 * MASK25,
    2 * MASK26,
    2 * MASK25,
];

#[derive(Clone, Copy)]
struct Wide(v128, v128);

impl Wide {
    #[inline]
    fn product(a: v128, b: v128) -> Self {
        Self(u64x2_extmul_low_u32x4(a, b), u64x2_extmul_high_u32x4(a, b))
    }

    #[inline]
    fn add(self, other: Self) -> Self {
        Self(i64x2_add(self.0, other.0), i64x2_add(self.1, other.1))
    }

    #[inline]
    fn shr(self, bits: u32) -> Self {
        Self(u64x2_shr(self.0, bits), u64x2_shr(self.1, bits))
    }

    #[inline]
    fn shl(self, bits: u32) -> Self {
        Self(i64x2_shl(self.0, bits), i64x2_shl(self.1, bits))
    }

    #[inline]
    fn low(self, mask: u32) -> v128 {
        v128_and(
            i32x4_shuffle::<0, 2, 4, 6>(self.0, self.1),
            u32x4_splat(mask),
        )
    }
}

macro_rules! mac {
    ($x0:ident $y0:ident $(; $x:ident $y:ident)* $(;)?) => {{
        let acc = Wide::product($x0, $y0);
        $(let acc = acc.add(Wide::product($x, $y));)*
        acc
    }};
}

#[derive(Clone, Copy)]
pub(crate) struct Lanes4([v128; LIMBS]);

impl Lanes4 {
    const ONE: [u32; LIMBS] = [1, 0, 0, 0, 0, 0, 0, 0, 0, 0];

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `from_elements_spec` proves every index in range"
    )]
    pub(crate) fn from_elements(elements: &[FieldElement; LANES]) -> Self {
        let mut out = [u32x4_splat(0); LIMBS];
        let mut limb = 0;
        // Bound: `limb` rises by one each pass and stops at `LIMBS`.
        while limb < LIMBS {
            out[limb] = u32x4(
                elements[0].0[limb],
                elements[1].0[limb],
                elements[2].0[limb],
                elements[3].0[limb],
            );
            limb += 1;
        }
        Self(out)
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `to_elements_spec` proves every index in range"
    )]
    pub(crate) fn to_elements(self) -> [FieldElement; LANES] {
        let mut out = [FieldElement::ZERO; LANES];
        let mut limb = 0;
        // Bound: `limb` rises by one each pass and stops at `LIMBS`.
        while limb < LIMBS {
            out[0].0[limb] = u32x4_extract_lane::<0>(self.0[limb]);
            out[1].0[limb] = u32x4_extract_lane::<1>(self.0[limb]);
            out[2].0[limb] = u32x4_extract_lane::<2>(self.0[limb]);
            out[3].0[limb] = u32x4_extract_lane::<3>(self.0[limb]);
            limb += 1;
        }
        out
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `splat_spec` proves every index in range"
    )]
    fn splat(limbs: &[u32; LIMBS]) -> Self {
        let mut out = [u32x4_splat(0); LIMBS];
        let mut limb = 0;
        // Bound: `limb` rises by one each pass and stops at `LIMBS`.
        while limb < LIMBS {
            out[limb] = u32x4_splat(limbs[limb]);
            limb += 1;
        }
        Self(out)
    }

    #[inline]
    fn carry(z: &[Wide; LIMBS]) -> Self {
        let [
            z0,
            mut z1,
            mut z2,
            mut z3,
            mut z4,
            mut z5,
            mut z6,
            mut z7,
            mut z8,
            mut z9,
        ] = *z;
        z1 = z1.add(z0.shr(26));
        let r0 = z0.low(MASK26);
        z2 = z2.add(z1.shr(25));
        let r1 = z1.low(MASK25);
        z3 = z3.add(z2.shr(26));
        let r2 = z2.low(MASK26);
        z4 = z4.add(z3.shr(25));
        let r3 = z3.low(MASK25);
        z5 = z5.add(z4.shr(26));
        let r4 = z4.low(MASK26);
        z6 = z6.add(z5.shr(25));
        let r5 = z5.low(MASK25);
        z7 = z7.add(z6.shr(26));
        let r6 = z6.low(MASK26);
        z8 = z8.add(z7.shr(25));
        let r7 = z7.low(MASK25);
        z9 = z9.add(z8.shr(26));
        let r8 = z8.low(MASK26);
        let c9 = z9.shr(25);
        let r9 = z9.low(MASK25);
        let c9_19 = c9.add(c9.shl(1)).add(c9.shl(4));
        let z0 = c9_19.add(Wide::product(r0, u32x4_splat(1)));
        let r0 = z0.low(MASK26);
        let r1 = i32x4_add(r1, z0.shr(26).low(u32::MAX));
        Self([r0, r1, r2, r3, r4, r5, r6, r7, r8, r9])
    }

    #[inline]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `lanes_add_spec` proves every index in range"
    )]
    fn add(&self, other: &Self) -> Self {
        let mut out = self.0;
        let mut limb = 0;
        // Bound: `limb` rises by one each pass and stops at `LIMBS`.
        while limb < LIMBS {
            out[limb] = i32x4_add(out[limb], other.0[limb]);
            limb += 1;
        }
        Self(out)
    }

    #[inline]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `lanes_sub_spec` proves every index in range"
    )]
    fn sub(&self, other: &Self) -> Self {
        let mut out = self.0;
        let mut limb = 0;
        // Bound: `limb` rises by one each pass and stops at `LIMBS`.
        while limb < LIMBS {
            out[limb] = i32x4_sub(
                i32x4_add(out[limb], u32x4_splat(TWO_P[limb])),
                other.0[limb],
            );
            limb += 1;
        }
        Self(out)
    }

    #[inline]
    fn mul(&self, other: &Self) -> Self {
        let [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] = self.0;
        let [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] = other.0;
        let (a1_2, a3_2, a5_2, a7_2, a9_2) = (
            i32x4_add(a1, a1),
            i32x4_add(a3, a3),
            i32x4_add(a5, a5),
            i32x4_add(a7, a7),
            i32x4_add(a9, a9),
        );
        let nineteen = u32x4_splat(19);
        let b1_19 = i32x4_mul(b1, nineteen);
        let b2_19 = i32x4_mul(b2, nineteen);
        let b3_19 = i32x4_mul(b3, nineteen);
        let b4_19 = i32x4_mul(b4, nineteen);
        let b5_19 = i32x4_mul(b5, nineteen);
        let b6_19 = i32x4_mul(b6, nineteen);
        let b7_19 = i32x4_mul(b7, nineteen);
        let b8_19 = i32x4_mul(b8, nineteen);
        let b9_19 = i32x4_mul(b9, nineteen);
        let z0 = mac![
            a0 b0; a1_2 b9_19; a2 b8_19; a3_2 b7_19; a4 b6_19; a5_2 b5_19; a6 b4_19; a7_2 b3_19;
            a8 b2_19; a9_2 b1_19
        ];
        let z1 = mac![
            a0 b1; a1 b0; a2 b9_19; a3 b8_19; a4 b7_19; a5 b6_19; a6 b5_19; a7 b4_19; a8 b3_19;
            a9 b2_19
        ];
        let z2 = mac![
            a0 b2; a1_2 b1; a2 b0; a3_2 b9_19; a4 b8_19; a5_2 b7_19; a6 b6_19; a7_2 b5_19; a8 b4_19;
            a9_2 b3_19
        ];
        let z3 = mac![
            a0 b3; a1 b2; a2 b1; a3 b0; a4 b9_19; a5 b8_19; a6 b7_19; a7 b6_19; a8 b5_19; a9 b4_19
        ];
        let z4 = mac![
            a0 b4; a1_2 b3; a2 b2; a3_2 b1; a4 b0; a5_2 b9_19; a6 b8_19; a7_2 b7_19; a8 b6_19;
            a9_2 b5_19
        ];
        let z5 = mac![
            a0 b5; a1 b4; a2 b3; a3 b2; a4 b1; a5 b0; a6 b9_19; a7 b8_19; a8 b7_19; a9 b6_19
        ];
        let z6 = mac![
            a0 b6; a1_2 b5; a2 b4; a3_2 b3; a4 b2; a5_2 b1; a6 b0; a7_2 b9_19; a8 b8_19; a9_2 b7_19
        ];
        let z7 = mac![
            a0 b7; a1 b6; a2 b5; a3 b4; a4 b3; a5 b2; a6 b1; a7 b0; a8 b9_19; a9 b8_19
        ];
        let z8 = mac![
            a0 b8; a1_2 b7; a2 b6; a3_2 b5; a4 b4; a5_2 b3; a6 b2; a7_2 b1; a8 b0; a9_2 b9_19
        ];
        let z9 = mac![
            a0 b9; a1 b8; a2 b7; a3 b6; a4 b5; a5 b4; a6 b3; a7 b2; a8 b1; a9 b0
        ];
        Self::carry(&[z0, z1, z2, z3, z4, z5, z6, z7, z8, z9])
    }

    #[inline]
    fn square(&self) -> Self {
        let [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] = self.0;
        let a0_2 = i32x4_add(a0, a0);
        let a1_2 = i32x4_add(a1, a1);
        let a2_2 = i32x4_add(a2, a2);
        let a3_2 = i32x4_add(a3, a3);
        let a4_2 = i32x4_add(a4, a4);
        let a5_2 = i32x4_add(a5, a5);
        let a6_2 = i32x4_add(a6, a6);
        let a7_2 = i32x4_add(a7, a7);
        let a8_2 = i32x4_add(a8, a8);
        let a9_2 = i32x4_add(a9, a9);
        let nineteen = u32x4_splat(19);
        let thirty_eight = u32x4_splat(38);
        let a5_19 = i32x4_mul(a5, nineteen);
        let a6_19 = i32x4_mul(a6, nineteen);
        let a7_19 = i32x4_mul(a7, nineteen);
        let a8_19 = i32x4_mul(a8, nineteen);
        let a9_19 = i32x4_mul(a9, nineteen);
        let a7_38 = i32x4_mul(a7, thirty_eight);
        let a9_38 = i32x4_mul(a9, thirty_eight);
        let z0 = mac![
            a0 a0; a1_2 a9_38; a2_2 a8_19; a3_2 a7_38; a4_2 a6_19; a5_2 a5_19
        ];
        let z1 = mac![
            a0_2 a1; a2_2 a9_19; a3_2 a8_19; a4_2 a7_19; a5_2 a6_19
        ];
        let z2 = mac![
            a0_2 a2; a1_2 a1; a3_2 a9_38; a4_2 a8_19; a5_2 a7_38; a6 a6_19
        ];
        let z3 = mac![
            a0_2 a3; a1_2 a2; a4_2 a9_19; a5_2 a8_19; a6_2 a7_19
        ];
        let z4 = mac![
            a0_2 a4; a1_2 a3_2; a2 a2; a5_2 a9_38; a6_2 a8_19; a7_2 a7_19
        ];
        let z5 = mac![
            a0_2 a5; a1_2 a4; a2_2 a3; a6_2 a9_19; a7_2 a8_19
        ];
        let z6 = mac![
            a0_2 a6; a1_2 a5_2; a2_2 a4; a3_2 a3; a7_2 a9_38; a8 a8_19
        ];
        let z7 = mac![
            a0_2 a7; a1_2 a6; a2_2 a5; a3_2 a4; a8_2 a9_19
        ];
        let z8 = mac![
            a0_2 a8; a1_2 a7_2; a2_2 a6; a3_2 a5_2; a4 a4; a9_2 a9_19
        ];
        let z9 = mac![
            a0_2 a9; a1_2 a8; a2_2 a7; a3_2 a6; a4_2 a5
        ];
        Self::carry(&[z0, z1, z2, z3, z4, z5, z6, z7, z8, z9])
    }

    #[inline]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `lanes_mul_a24_spec` proves every index in range"
    )]
    fn mul_a24(&self) -> Self {
        let a24 = u32x4_splat(121_665);
        let mut z = [Wide(u32x4_splat(0), u32x4_splat(0)); LIMBS];
        let mut limb = 0;
        // Bound: `limb` rises by one each pass and stops at `LIMBS`.
        while limb < LIMBS {
            z[limb] = Wide::product(self.0[limb], a24);
            limb += 1;
        }
        Self::carry(&z)
    }

    #[inline]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `lanes_swap_spec` proves every index in range"
    )]
    fn swap(a: &mut Self, b: &mut Self, bit: u32) {
        let mask = u32x4_splat(0u32.wrapping_sub(bit));
        let mut limb = 0;
        // Bound: `limb` rises by one each pass and stops at `LIMBS`.
        while limb < LIMBS {
            let t = v128_and(v128_xor(a.0[limb], b.0[limb]), mask);
            a.0[limb] = v128_xor(a.0[limb], t);
            b.0[limb] = v128_xor(b.0[limb], t);
            limb += 1;
        }
    }

    pub(crate) fn wipe(&mut self) {
        *self = Self::splat(&[0; LIMBS]);
        ct_wipe::barrier(self);
    }
}

pub(crate) fn ladder(k: &[u8; FIELD_BYTES], x1: &Lanes4) -> (Lanes4, Lanes4) {
    let one = Lanes4::splat(&Lanes4::ONE);
    let mut x2 = *x1;
    let mut z2 = one;
    double(&mut x2, &mut z2);
    let mut x3 = *x1;
    let mut z3 = one;
    let mut swaps = [0u32; TOP_STEP + 1];
    swap_words(k, &mut swaps);
    let mut step = TOP_STEP;
    // Bound: `step` falls by one each pass and stops below `LOW_BITS`.
    while step >= LOW_BITS {
        let swap = swap_at(&swaps, step);
        Lanes4::swap(&mut x2, &mut x3, swap);
        Lanes4::swap(&mut z2, &mut z3, swap);
        ladder_step(x1, &mut x2, &mut z2, &mut x3, &mut z3);
        step -= 1;
    }
    let swap = swap_at(&swaps, LOW_BITS - 1);
    ct_wipe::Wipe::wipe(&mut swaps);
    Lanes4::swap(&mut x2, &mut x3, swap);
    Lanes4::swap(&mut z2, &mut z3, swap);
    x3.wipe();
    z3.wipe();
    let mut doubling = 0;
    // Bound: `doubling` rises by one each pass and stops at `LOW_BITS`.
    while doubling < LOW_BITS {
        double(&mut x2, &mut z2);
        doubling += 1;
    }
    (x2, z2)
}

fn double(x2: &mut Lanes4, z2: &mut Lanes4) {
    let aa = x2.add(z2).square();
    let bb = x2.sub(z2).square();
    let spread = aa.sub(&bb);
    *x2 = aa.mul(&bb);
    *z2 = aa.add(&spread.mul_a24()).mul(&spread);
}

fn ladder_step(x1: &Lanes4, x2: &mut Lanes4, z2: &mut Lanes4, x3: &mut Lanes4, z3: &mut Lanes4) {
    let sum2 = x2.add(z2);
    let diff2 = x2.sub(z2);
    let sum3 = x3.add(z3);
    let diff3 = x3.sub(z3);
    let da = diff3.mul(&sum2);
    let cb = sum3.mul(&diff2);
    let aa = sum2.square();
    let bb = diff2.square();
    *x3 = da.add(&cb).square();
    *z3 = x1.mul(&da.sub(&cb).square());
    let spread = aa.sub(&bb);
    *x2 = aa.mul(&bb);
    *z2 = spread.mul(&aa.add(&spread.mul_a24()));
}
