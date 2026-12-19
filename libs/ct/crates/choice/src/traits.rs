use crate::Choice;

pub trait CtEq {
    fn ct_difference(&self, other: &Self) -> u64;

    #[inline]
    fn ct_eq(&self, other: &Self) -> Choice {
        Choice::from_zero(self.ct_difference(other))
    }

    #[inline]
    fn ct_ne(&self, other: &Self) -> Choice {
        Choice::from_nonzero(self.ct_difference(other))
    }
}

pub trait CtSelect: Copy {
    fn ct_select(if_false: &Self, if_true: &Self, condition: Choice) -> Self;

    #[inline]
    fn ct_assign(&mut self, other: &Self, condition: Choice) {
        *self = Self::ct_select(self, other, condition);
    }

    #[inline]
    fn ct_swap(a: &mut Self, b: &mut Self, condition: Choice) {
        let first = Self::ct_select(a, b, condition);
        *b = Self::ct_select(b, a, condition);
        *a = first;
    }
}

pub trait CtOrd {
    fn ct_lt(&self, other: &Self) -> Choice;

    #[inline]
    fn ct_gt(&self, other: &Self) -> Choice {
        other.ct_lt(self)
    }

    #[inline]
    fn ct_le(&self, other: &Self) -> Choice {
        other.ct_lt(self).complement()
    }

    #[inline]
    fn ct_ge(&self, other: &Self) -> Choice {
        self.ct_lt(other).complement()
    }
}

macro_rules! narrow_unsigned {
    ($($word:ty),* $(,)?) => {$(
        impl CtEq for $word {
            #[inline]
            fn ct_difference(&self, other: &Self) -> u64 {
                u64::from(*self ^ *other)
            }
        }

        impl CtSelect for $word {
            #[inline]
            fn ct_select(if_false: &Self, if_true: &Self, condition: Choice) -> Self {
                #[expect(
                    clippy::cast_possible_truncation,
                    reason = "the mask's low bits are all zeros or all ones at every width"
                )]
                let mask = condition.mask() as $word;
                *if_false ^ (mask & (*if_false ^ *if_true))
            }
        }
    )*};
}

narrow_unsigned!(u8, u16, u32);

impl CtEq for u64 {
    #[inline]
    fn ct_difference(&self, other: &Self) -> u64 {
        *self ^ *other
    }
}

impl CtSelect for u64 {
    #[inline]
    fn ct_select(if_false: &Self, if_true: &Self, condition: Choice) -> Self {
        condition.select(*if_false, *if_true)
    }
}

macro_rules! signed {
    ($($word:ty),* $(,)?) => {$(
        impl CtEq for $word {
            #[inline]
            fn ct_difference(&self, other: &Self) -> u64 {
                self.cast_unsigned().ct_difference(&other.cast_unsigned())
            }
        }

        impl CtSelect for $word {
            #[inline]
            fn ct_select(if_false: &Self, if_true: &Self, condition: Choice) -> Self {
                CtSelect::ct_select(&if_false.cast_unsigned(), &if_true.cast_unsigned(), condition)
                    .cast_signed()
            }
        }
    )*};
}

signed!(i8, i16, i32, i64);

impl CtEq for usize {
    #[inline]
    fn ct_difference(&self, other: &Self) -> u64 {
        (*self ^ *other) as u64
    }
}

impl CtSelect for usize {
    #[inline]
    fn ct_select(if_false: &Self, if_true: &Self, condition: Choice) -> Self {
        #[expect(
            clippy::cast_possible_truncation,
            reason = "the mask's low bits are all zeros or all ones at every width"
        )]
        let mask = condition.mask() as usize;
        *if_false ^ (mask & (*if_false ^ *if_true))
    }
}

impl CtEq for u128 {
    #[inline]
    fn ct_difference(&self, other: &Self) -> u64 {
        let difference = *self ^ *other;
        #[expect(
            clippy::cast_possible_truncation,
            reason = "the two halves of the difference"
        )]
        let halves = (difference as u64) | ((difference >> 64) as u64);
        halves
    }
}

impl CtSelect for u128 {
    #[inline]
    fn ct_select(if_false: &Self, if_true: &Self, condition: Choice) -> Self {
        let mask = (u128::from(condition.mask()) << 64) | u128::from(condition.mask());
        *if_false ^ (mask & (*if_false ^ *if_true))
    }
}

impl CtEq for Choice {
    #[inline]
    fn ct_difference(&self, other: &Self) -> u64 {
        self.mask() ^ other.mask()
    }
}

impl CtSelect for Choice {
    #[inline]
    fn ct_select(if_false: &Self, if_true: &Self, condition: Choice) -> Self {
        if_false.xor(condition.and(if_false.xor(*if_true)))
    }
}

impl<T: CtEq> CtEq for [T] {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `slice_ct_difference_spec` proves every index in range"
    )]
    #[inline]
    fn ct_difference(&self, other: &Self) -> u64 {
        if self.len() != other.len() {
            return 1;
        }
        let mut difference = 0;
        let mut i = 0;
        // Bound: `i` counts up to `self.len()`.
        while i < self.len() {
            difference |= crate::barrier::hide_in_register(self[i].ct_difference(&other[i]));
            i += 1;
        }
        difference
    }
}

impl<T: CtEq, const N: usize> CtEq for [T; N] {
    #[inline]
    fn ct_difference(&self, other: &Self) -> u64 {
        self.as_slice().ct_difference(other.as_slice())
    }
}

impl<T: CtSelect, const N: usize> CtSelect for [T; N] {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `array_ct_select_spec` proves every index in range"
    )]
    #[inline]
    fn ct_select(if_false: &Self, if_true: &Self, condition: Choice) -> Self {
        let mut out = *if_false;
        let mut i = 0;
        // Bound: `i` counts up to `N`.
        while i < N {
            out[i] = T::ct_select(&if_false[i], &if_true[i], condition);
            i += 1;
        }
        out
    }
}

macro_rules! unsigned_order {
    ($($word:ty),* $(,)?) => {$(
        impl CtOrd for $word {
            #[inline]
            fn ct_lt(&self, other: &Self) -> Choice {
                Choice::from_lt(u64::from(*self), u64::from(*other))
            }
        }
    )*};
}

unsigned_order!(u8, u16, u32, u64);

impl CtOrd for usize {
    #[inline]
    fn ct_lt(&self, other: &Self) -> Choice {
        Choice::from_lt(*self as u64, *other as u64)
    }
}
