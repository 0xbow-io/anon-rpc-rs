use core::ffi::{c_int, c_void};
use core::ptr;

use crate::EntropyError;

const SUCCESS: c_int = 0;

#[cfg(not(kani))]
#[link(name = "Security", kind = "framework")]
unsafe extern "C" {
    fn SecRandomCopyBytes(generator: *const c_void, count: usize, bytes: *mut c_void) -> c_int;
}
#[cfg(kani)]
use crate::proofs::system::SecRandomCopyBytes;

pub(crate) fn fill(bytes: &mut [u8]) -> Result<(), EntropyError> {
    if bytes.is_empty() {
        return Ok(());
    }
    let buffer = bytes.as_mut_ptr().cast::<c_void>();
    // SAFETY: a null generator is `kSecRandomDefault`, and `buffer` is `bytes.len()` writable
    // bytes.
    let status = unsafe { SecRandomCopyBytes(ptr::null(), bytes.len(), buffer) };
    if status == SUCCESS {
        Ok(())
    } else {
        Err(EntropyError::Failed(status))
    }
}
