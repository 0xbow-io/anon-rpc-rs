use alloc::vec::Vec;

use crate::barrier::barrier;

#[inline]
pub fn wipe_vec<T: Default + Copy>(values: &mut Vec<T>) {
    values.fill(T::default());
    values.resize(values.capacity(), T::default());
    barrier(values.as_slice());
    *values = Vec::new();
}
