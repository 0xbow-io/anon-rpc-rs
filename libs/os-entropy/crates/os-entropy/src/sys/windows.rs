use crate::EntropyError;

#[cfg(not(kani))]
#[cfg_attr(
    target_arch = "x86",
    link(
        name = "bcryptprimitives",
        kind = "raw-dylib",
        import_name_type = "undecorated"
    )
)]
#[cfg_attr(
    not(target_arch = "x86"),
    link(name = "bcryptprimitives", kind = "raw-dylib")
)]
unsafe extern "system" {
    fn ProcessPrng(data: *mut u8, length: usize) -> i32;
}
#[cfg(kani)]
use crate::proofs::system::ProcessPrng;

pub(crate) fn fill(bytes: &mut [u8]) -> Result<(), EntropyError> {
    // SAFETY: the pointer is to `bytes.len()` writable bytes.
    if unsafe { ProcessPrng(bytes.as_mut_ptr(), bytes.len()) } == 0 {
        return Err(EntropyError::Failed(0));
    }
    Ok(())
}
