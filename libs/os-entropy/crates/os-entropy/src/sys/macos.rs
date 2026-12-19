use core::ffi::{c_int, c_void};

use crate::EntropyError;
use crate::policy::{GETENTROPY_MAX, chunked};

#[cfg(not(kani))]
unsafe extern "C" {
    fn getentropy(buffer: *mut c_void, length: usize) -> c_int;
    fn __error() -> *mut c_int;
}
#[cfg(kani)]
use crate::proofs::system::{errno_location as __error, getentropy};

pub(crate) fn fill(bytes: &mut [u8]) -> Result<(), EntropyError> {
    chunked(bytes, GETENTROPY_MAX, &mut |chunk: &mut [u8]| {
        // SAFETY: `chunk` is `chunk.len()` writable bytes, at most `GETENTROPY_MAX`.
        let status = unsafe { getentropy(chunk.as_mut_ptr().cast::<c_void>(), chunk.len()) };
        if status == 0 { Ok(()) } else { Err(errno()) }
    })
}

fn errno() -> c_int {
    // SAFETY: `__error` takes nothing and returns the address of this thread's errno.
    let slot = unsafe { __error() };
    // SAFETY: the slot is initialized and lives as long as the thread.
    unsafe { *slot }
}
