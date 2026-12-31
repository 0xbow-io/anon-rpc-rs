use core::marker::PhantomData;

use crate::be_bytes::{limbs_from_be_bytes, limbs_to_be_bytes};
use crate::limbs::{eq_mask, is_zero_mask, lt_mask, select};
use crate::modulus::{Modulus, low_words};
use crate::mont;
use crate::safegcd::{ModulusSixWords, invert_four_words, invert_six_words, modulus_six_words};
use ct_choice::Choice;

pub trait FieldParams<const N: usize>: 'static {
    const MODULUS: Modulus<N>;
}

pub struct Fe<const N: usize, F> {
    limbs: [u64; N],
    field: PhantomData<F>,
}

impl<const N: usize, F> Clone for Fe<N, F> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<const N: usize, F> Copy for Fe<N, F> {}

impl<const N: usize, F> core::fmt::Debug for Fe<N, F> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("Fe(..)")
    }
}

impl<const N: usize, F: FieldParams<N>> Fe<N, F> {
    pub const ZERO: Self = Self::from_montgomery([0; N]);
    pub const ONE: Self = Self::from_montgomery(F::MODULUS.one);
    const SAFEGCD_SIX_WORDS: ModulusSixWords = modulus_six_words(&low_words(&F::MODULUS.p));

    const fn from_montgomery(value: [u64; N]) -> Self {
        Self {
            limbs: value,
            field: PhantomData,
        }
    }

    #[cfg(feature = "sim")]
    pub(crate) fn limbs_mut(&mut self) -> &mut [u64; N] {
        &mut self.limbs
    }

    #[must_use]
    pub const fn from_canonical_const(value: &[u64; N]) -> Self {
        assert!(
            lt_mask(value, &F::MODULUS.p) != 0,
            "a constant is below the modulus"
        );
        Self::from_montgomery(mont::mul(value, &F::MODULUS.r2, &F::MODULUS))
    }

    #[must_use]
    pub fn from_canonical(value: &[u64; N]) -> (Self, Choice) {
        let below = lt_mask(value, &F::MODULUS.p);
        let reduced = select(&[0; N], value, below);
        let out = Self::from_montgomery(mont::mul(&reduced, &F::MODULUS.r2, &F::MODULUS));
        (out, Choice::from_mask(below))
    }

    #[must_use]
    pub const fn from_limbs_reduced(value: &[u64; N]) -> Self {
        Self::from_montgomery(mont::mul(&F::MODULUS.r2, value, &F::MODULUS))
    }

    #[must_use]
    pub fn from_montgomery_form(value: &[u64; N]) -> (Self, Choice) {
        let below = lt_mask(value, &F::MODULUS.p);
        let reduced = select(&[0; N], value, below);
        (Self::from_montgomery(reduced), Choice::from_mask(below))
    }

    #[must_use]
    pub const fn to_canonical(&self) -> [u64; N] {
        let mut unit = [0u64; N];
        unit[0] = 1;
        mont::mul(&self.limbs, &unit, &F::MODULUS)
    }

    #[must_use]
    pub fn from_be_bytes(bytes: &[u8]) -> (Self, Choice) {
        Self::from_canonical(&limbs_from_be_bytes(bytes))
    }

    pub const fn write_be_bytes(&self, out: &mut [u8]) {
        limbs_to_be_bytes(&self.to_canonical(), out);
    }

    #[must_use]
    pub const fn add(&self, other: &Self) -> Self {
        Self::from_montgomery(mont::add_mod(&self.limbs, &other.limbs, &F::MODULUS.p))
    }

    #[must_use]
    pub const fn sub(&self, other: &Self) -> Self {
        Self::from_montgomery(mont::sub_mod(&self.limbs, &other.limbs, &F::MODULUS.p))
    }

    #[must_use]
    pub const fn double(&self) -> Self {
        self.add(self)
    }

    #[must_use]
    pub const fn neg(&self) -> Self {
        Self::ZERO.sub(self)
    }

    #[must_use]
    pub const fn mul(&self, other: &Self) -> Self {
        Self::from_montgomery(mont::mul(&self.limbs, &other.limbs, &F::MODULUS))
    }

    #[must_use]
    pub const fn square(&self) -> Self {
        Self::from_montgomery(mont::square(&self.limbs, &F::MODULUS))
    }

    #[must_use]
    pub const fn pow_vartime(&self, exponent: &[u64; N]) -> Self {
        Self::from_montgomery(mont::pow(&self.limbs, exponent, &F::MODULUS))
    }

    #[must_use]
    pub fn invert(&self) -> Self {
        if N > 6 {
            return self.pow_vartime(&F::MODULUS.p_minus_2);
        }
        let value = self.to_canonical();
        let inverse = if N > 4 {
            low_words(&invert_six_words(
                &low_words(&value),
                &Self::SAFEGCD_SIX_WORDS,
            ))
        } else {
            low_words(&invert_four_words(&low_words(&value), &F::MODULUS.safegcd))
        };
        Self::from_canonical(&inverse).0
    }

    #[must_use]
    pub fn is_zero(&self) -> Choice {
        Choice::from_mask(is_zero_mask(&self.limbs))
    }

    #[must_use]
    pub fn ct_eq(&self, other: &Self) -> Choice {
        Choice::from_mask(eq_mask(&self.limbs, &other.limbs))
    }

    #[must_use]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `fe_eq_vartime_spec` proves every index in range"
    )]
    pub const fn eq_vartime(&self, other: &Self) -> bool {
        let mut i = 0;
        // Bound: `i` rises by one each pass and stops at `N`.
        while i < N {
            if self.limbs[i] != other.limbs[i] {
                return false;
            }
            i += 1;
        }
        true
    }

    #[must_use]
    pub fn is_odd(&self) -> Choice {
        Choice::from_bit(self.to_canonical()[0] & 1)
    }

    #[must_use]
    pub const fn select(a: &Self, b: &Self, condition: Choice) -> Self {
        Self::from_montgomery(select(&a.limbs, &b.limbs, condition.mask()))
    }
}
