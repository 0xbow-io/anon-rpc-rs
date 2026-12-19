use core::ops::{BitAnd, BitAndAssign, BitOr, BitOrAssign, BitXor, BitXorAssign, Not};

#[derive(Clone, Copy)]
pub struct Choice(u64);

impl core::fmt::Debug for Choice {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("Choice(..)")
    }
}

impl Choice {
    pub const TRUE: Self = Self(u64::MAX);
    pub const FALSE: Self = Self(0);

    #[inline]
    fn hidden(mask: u64) -> Self {
        Self(crate::barrier::hide(mask))
    }

    #[inline]
    #[must_use]
    pub fn from_bit(bit: u64) -> Self {
        assert!(bit <= 1, "a bit is 0 or 1");
        Self::hidden(bit.wrapping_neg())
    }

    #[inline]
    #[must_use]
    pub fn from_bool(value: bool) -> Self {
        Self::from_bit(u64::from(value))
    }

    #[inline]
    #[must_use]
    pub fn from_mask(mask: u64) -> Self {
        assert!(
            mask == 0 || mask == u64::MAX,
            "a mask is all zeros or all ones"
        );
        Self::hidden(mask)
    }

    #[inline]
    #[must_use]
    pub fn from_nonzero(word: u64) -> Self {
        Self::hidden(nonzero_mask(word))
    }

    #[inline]
    #[must_use]
    pub fn from_zero(word: u64) -> Self {
        Self::hidden(!nonzero_mask(word))
    }

    #[inline]
    #[must_use]
    pub fn from_eq(a: u64, b: u64) -> Self {
        Self::from_zero(a ^ b)
    }

    #[inline]
    #[must_use]
    pub fn from_lt(a: u64, b: u64) -> Self {
        Self::hidden(lt_mask(a, b))
    }

    #[inline]
    #[must_use]
    pub const fn mask(self) -> u64 {
        self.0
    }

    #[inline]
    #[must_use]
    pub const fn and(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    #[inline]
    #[must_use]
    pub const fn or(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    #[inline]
    #[must_use]
    pub const fn xor(self, other: Self) -> Self {
        Self(self.0 ^ other.0)
    }

    #[inline]
    #[must_use]
    pub const fn complement(self) -> Self {
        Self(!self.0)
    }

    #[inline]
    #[must_use]
    pub const fn select(self, if_false: u64, if_true: u64) -> u64 {
        if_false ^ (self.0 & (if_false ^ if_true))
    }

    #[inline]
    #[must_use]
    pub const fn to_bool(self) -> bool {
        self.0 != 0
    }
}

#[inline]
const fn nonzero_mask(word: u64) -> u64 {
    ((word | word.wrapping_neg()) >> 63).wrapping_neg()
}

#[inline]
const fn lt_mask(a: u64, b: u64) -> u64 {
    ((a as u128).wrapping_sub(b as u128) >> 64) as u64
}

impl From<Choice> for bool {
    #[inline]
    fn from(value: Choice) -> bool {
        value.to_bool()
    }
}

impl Not for Choice {
    type Output = Self;
    #[inline]
    fn not(self) -> Self {
        self.complement()
    }
}

impl BitAnd for Choice {
    type Output = Self;
    #[inline]
    fn bitand(self, other: Self) -> Self {
        self.and(other)
    }
}

impl BitOr for Choice {
    type Output = Self;
    #[inline]
    fn bitor(self, other: Self) -> Self {
        self.or(other)
    }
}

impl BitXor for Choice {
    type Output = Self;
    #[inline]
    fn bitxor(self, other: Self) -> Self {
        self.xor(other)
    }
}

impl BitAndAssign for Choice {
    #[inline]
    fn bitand_assign(&mut self, other: Self) {
        *self = self.and(other);
    }
}

impl BitOrAssign for Choice {
    #[inline]
    fn bitor_assign(&mut self, other: Self) {
        *self = self.or(other);
    }
}

impl BitXorAssign for Choice {
    #[inline]
    fn bitxor_assign(&mut self, other: Self) {
        *self = self.xor(other);
    }
}
