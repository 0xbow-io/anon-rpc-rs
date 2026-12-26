use ct_choice::CtEq;
use ecc_field::{Choice, Modulus};

pub const FIELD_BYTES: usize = 32;

#[cfg(not(target_pointer_width = "64"))]
mod radix25;
#[cfg(target_pointer_width = "64")]
mod radix51;

#[cfg(not(target_pointer_width = "64"))]
use radix25::{LIMBS, Limb};
#[cfg(target_pointer_width = "64")]
use radix51::{LIMBS, Limb};

const P: Modulus<4> = Modulus::new([
    0xffff_ffff_ffff_ffed,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0x7fff_ffff_ffff_ffff,
]);

pub(crate) const WORDS: usize = 4;

const MAX_SQUARINGS: u32 = 100;

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `bits_spec` proves every index in range"
)]
const fn bits(words: &[u64; WORDS], offset: usize, width: usize) -> u64 {
    let word = offset / 64;
    let shift = offset % 64;
    let mut out = words[word] >> shift;
    if shift + width > 64 {
        out |= words[word + 1] << (64 - shift);
    }
    out & ((1 << width) - 1)
}

#[derive(Clone, Copy)]
pub struct FieldElement(#[doc(hidden)] pub [Limb; LIMBS]);

impl core::fmt::Debug for FieldElement {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("FieldElement(..)")
    }
}

impl FieldElement {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `fe_words_spec` proves every index in range"
    )]
    pub(crate) const fn words(&self) -> [u64; WORDS] {
        let bytes = self.to_bytes();
        let mut words = [0u64; WORDS];
        let mut i = 0;
        // Bound: `i` rises by one each pass and stops at `FIELD_BYTES`.
        while i < FIELD_BYTES {
            words[i / 8] |= (bytes[i] as u64) << (8 * (i % 8));
            i += 1;
        }
        words
    }

    #[must_use]
    pub const fn neg(&self) -> Self {
        Self::ZERO.sub(self)
    }

    const fn square_n(&self, n: u32) -> Self {
        assert!(n >= 1 && n <= MAX_SQUARINGS, "a run of 1 to 100 squarings");
        let mut out = self.square();
        let mut i = 1;
        // Bound: `i` rises by one each pass and stops at `n`.
        while i < n {
            out = out.square();
            i += 1;
        }
        out
    }

    const fn pow_two_fifty(&self) -> Self {
        let z2 = self.square();
        let z9 = z2.square_n(2).mul(self);
        let z11 = z9.mul(&z2);
        let run_5 = z11.square().mul(&z9);
        let run_10 = run_5.square_n(5).mul(&run_5);
        let run_20 = run_10.square_n(10).mul(&run_10);
        let run_40 = run_20.square_n(20).mul(&run_20);
        let run_50 = run_40.square_n(10).mul(&run_10);
        let run_100 = run_50.square_n(50).mul(&run_50);
        let run_200 = run_100.square_n(100).mul(&run_100);
        run_200.square_n(50).mul(&run_50)
    }

    #[must_use]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `fe_invert` proves every index in range"
    )]
    pub fn invert(&self) -> Self {
        let bytes = self.to_bytes();
        let mut value = [0u64; 4];
        let mut i = 0;
        // Bound: `i` rises by one each pass and stops at `FIELD_BYTES`.
        while i < FIELD_BYTES {
            value[i / 8] |= u64::from(bytes[i]) << (8 * (i % 8));
            i += 1;
        }
        let inverse = P.invert(&value);
        let mut out = [0u8; FIELD_BYTES];
        let mut i = 0;
        // Bound: `i` rises by one each pass and stops at `FIELD_BYTES`.
        while i < FIELD_BYTES {
            out[i] = inverse[i / 8].to_le_bytes()[i % 8];
            i += 1;
        }
        Self::from_bytes(&out)
    }

    const fn pow_p58(&self) -> Self {
        let run_250 = self.pow_two_fifty();
        run_250.square_n(2).mul(self)
    }

    #[must_use]
    pub fn sqrt_ratio(u: &Self, v: &Self) -> (Self, Choice) {
        let v3 = v.square().mul(v);
        let v7 = v3.square().mul(v);
        let w = u.mul(&v3).mul(&u.mul(&v7).pow_p58());
        let check = v.mul(&w.square());
        let plain = check.ct_eq(u);
        let flipped = check.ct_eq(&u.neg());
        let root = Self::select(&w, &w.mul(&SQRT_M1), flipped);
        (root, plain.or(flipped))
    }

    #[must_use]
    pub fn is_negative(&self) -> Choice {
        Choice::from_bit(u64::from(self.to_bytes()[0] & 1))
    }

    #[must_use]
    pub fn is_zero(&self) -> Choice {
        self.ct_eq(&Self::ZERO)
    }

    #[must_use]
    pub fn ct_eq(&self, other: &Self) -> Choice {
        Choice::from_eq(self.to_bytes().ct_difference(&other.to_bytes()), 0)
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `eq_vartime_spec` proves every index in range"
    )]
    pub(crate) const fn eq_vartime(&self, other: &Self) -> bool {
        let (a, b) = (self.to_bytes(), other.to_bytes());
        let mut i = 0;
        // Bound: `i` rises by one each pass and stops at `FIELD_BYTES`.
        while i < FIELD_BYTES {
            if a[i] != b[i] {
                return false;
            }
            i += 1;
        }
        true
    }
}

#[doc(hidden)]
#[derive(Clone, Copy)]
pub struct Sum(FieldElement);

#[doc(hidden)]
impl FieldElement {
    #[inline]
    pub const fn add_for_mul(&self, other: &Self) -> Sum {
        Sum(self.add_uncarried(other))
    }

    #[inline]
    pub const fn sub_for_mul(&self, other: &Self) -> Sum {
        Sum(self.sub_uncarried(other))
    }
}

#[doc(hidden)]
impl Sum {
    #[inline]
    pub const fn of(value: &FieldElement) -> Self {
        Self(*value)
    }

    #[inline]
    pub const fn mul(&self, other: &FieldElement) -> FieldElement {
        self.0.mul(other)
    }

    #[inline]
    pub const fn mul_sum(&self, other: &Self) -> FieldElement {
        self.0.mul(&other.0)
    }

    #[inline]
    pub const fn square(&self) -> FieldElement {
        self.0.square()
    }

    #[inline]
    pub const fn mul_a24(&self) -> FieldElement {
        self.0.mul_a24()
    }
}

const SQRT_M1: FieldElement = FieldElement::from_bytes(&[
    0xb0, 0xa0, 0x0e, 0x4a, 0x27, 0x1b, 0xee, 0xc4, 0x78, 0xe4, 0x2f, 0xad, 0x06, 0x18, 0x43, 0x2f,
    0xa7, 0xd7, 0xfb, 0x3d, 0x99, 0x00, 0x4d, 0x2b, 0x0b, 0xdf, 0xc1, 0x4f, 0x80, 0x24, 0x83, 0x2b,
]);

const _: () = assert!(
    SQRT_M1.square().eq_vartime(&FieldElement::ONE.neg()),
    "SQRT_M1 squares to −1"
);
