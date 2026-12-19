#[cfg(feature = "alloc")]
use alloc::{string::String, vec::Vec};
use core::mem::size_of;

#[cfg(feature = "alloc")]
use crate::fill::zero_uninit;
use crate::fill::{fill, fill_volatile};

pub trait Wipe {
    fn wipe(&mut self);

    #[inline]
    fn wipe_all(items: &mut [Self])
    where
        Self: Sized,
    {
        for item in items {
            item.wipe();
        }
    }

    #[inline]
    fn wipe_short(items: &mut [Self])
    where
        Self: Sized,
    {
        Self::wipe_all(items);
    }
}

pub const SHORT_ARRAY_OCTETS: usize = 32;

pub trait Plain: Copy + Default {}

macro_rules! plain {
    ($($t:ty),* $(,)?) => {$(impl Plain for $t {})*};
}

plain!(
    u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize, bool, char
);

impl<T: Plain> Wipe for T {
    #[inline]
    fn wipe(&mut self) {
        fill_volatile(core::slice::from_mut(self), T::default());
    }

    #[inline]
    fn wipe_all(items: &mut [Self]) {
        fill(items, T::default());
    }

    #[inline]
    fn wipe_short(items: &mut [Self]) {
        fill_volatile(items, T::default());
    }
}

impl<T: Wipe> Wipe for [T] {
    #[inline]
    fn wipe(&mut self) {
        T::wipe_all(self);
    }
}

impl<T: Wipe, const N: usize> Wipe for [T; N] {
    #[inline]
    fn wipe(&mut self) {
        if size_of::<Self>() <= SHORT_ARRAY_OCTETS {
            T::wipe_short(self);
        } else {
            T::wipe_all(self);
        }
    }

    #[inline]
    fn wipe_all(items: &mut [Self]) {
        T::wipe_all(items.as_flattened_mut());
    }

    #[inline]
    fn wipe_short(items: &mut [Self]) {
        T::wipe_short(items.as_flattened_mut());
    }
}

impl Wipe for str {
    #[inline]
    fn wipe(&mut self) {
        #[expect(unsafe_code, reason = "writing a string's octets")]
        // SAFETY: the wipe writes only zero octets, and a string of them is valid UTF-8.
        let octets = unsafe { self.as_bytes_mut() };
        octets.wipe();
    }
}

impl<T: Wipe> Wipe for Option<T> {
    #[inline]
    fn wipe(&mut self) {
        if let Some(value) = self {
            value.wipe();
        }
        *self = None;
    }
}

impl<A: Wipe, B: Wipe> Wipe for (A, B) {
    #[inline]
    fn wipe(&mut self) {
        self.0.wipe();
        self.1.wipe();
    }
}

impl<A: Wipe, B: Wipe, C: Wipe> Wipe for (A, B, C) {
    #[inline]
    fn wipe(&mut self) {
        self.0.wipe();
        self.1.wipe();
        self.2.wipe();
    }
}

#[cfg(feature = "alloc")]
impl<T: Wipe> Wipe for Vec<T> {
    #[inline]
    fn wipe(&mut self) {
        T::wipe_all(self);
        zero_uninit(self.spare_capacity_mut());
        self.clear();
    }
}

#[cfg(feature = "alloc")]
impl Wipe for String {
    #[inline]
    fn wipe(&mut self) {
        #[expect(unsafe_code, reason = "writing a string's octets")]
        // SAFETY: the wipe writes zero octets and then empties the vector, and both leave valid
        // UTF-8.
        let octets = unsafe { self.as_mut_vec() };
        octets.wipe();
    }
}

pub trait WipeOnDrop {}
