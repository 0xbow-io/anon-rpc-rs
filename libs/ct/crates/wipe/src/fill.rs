use core::mem::size_of;
#[cfg(feature = "alloc")]
use core::mem::{MaybeUninit, size_of_val};
use core::sync::atomic::{Ordering, compiler_fence};

use crate::barrier::{ASSEMBLY, barrier};

const VOLATILE_CHUNK_OCTETS: usize = 16;

#[inline]
pub(crate) fn fill<T: Copy>(items: &mut [T], value: T) {
    if ASSEMBLY {
        if size_of::<T>() != 0 {
            items.fill(value);
            barrier(items);
        }
    } else {
        fill_volatile(items, value);
    }
}

#[inline]
pub(crate) fn fill_volatile<T: Copy>(items: &mut [T], value: T) {
    match size_of::<T>() {
        0 => return,
        1 => volatile_chunks::<T, { VOLATILE_CHUNK_OCTETS }>(items, value),
        2 => volatile_chunks::<T, { VOLATILE_CHUNK_OCTETS / 2 }>(items, value),
        _ => volatile_each(items, value),
    }
    compiler_fence(Ordering::SeqCst);
}

#[cfg(feature = "alloc")]
#[inline]
pub(crate) fn zero_uninit<T>(items: &mut [MaybeUninit<T>]) {
    let len = size_of_val(items);
    #[expect(unsafe_code, reason = "viewing the memory as octets")]
    // SAFETY: `items` is one exclusive allocation of `len` octets, any octet is a valid
    // `MaybeUninit<u8>`, whose alignment is 1, and the view replaces `items` for its lifetime.
    let octets = unsafe {
        core::slice::from_raw_parts_mut(items.as_mut_ptr().cast::<MaybeUninit<u8>>(), len)
    };
    fill(octets, MaybeUninit::new(0));
}

#[inline]
fn volatile_chunks<T: Copy, const K: usize>(items: &mut [T], value: T) {
    let (chunks, tail) = items.as_chunks_mut::<K>();
    volatile_each(chunks, [value; K]);
    volatile_each(tail, value);
}

#[expect(unsafe_code, reason = "a volatile store takes a raw pointer")]
#[inline]
fn volatile_each<T: Copy>(items: &mut [T], value: T) {
    for item in items {
        // SAFETY: `item` is an exclusive reference, so the pointer is non-null, aligned, valid for
        // a write of one `T` and not aliased while the write runs.
        unsafe { core::ptr::write_volatile(item, value) };
    }
}
