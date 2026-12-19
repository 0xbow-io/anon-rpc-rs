#[cfg(kani)]
mod proofs;

/// # Safety
///
/// The caller wrote each of those bytes through `Vec::spare_capacity_mut`
/// before it calls this, in order, counting them in `written`: a decoder
/// writes every byte of its output once, from the first, before the next.
#[expect(
    unsafe_code,
    reason = "a caller's promise that it wrote the bytes set_len holds"
)]
pub(crate) unsafe fn hold(mut out: Vec<u8>, written: usize) -> Vec<u8> {
    assert_eq!(out, [] as [u8; 0]);
    assert!(written <= out.capacity());
    #[expect(
        unsafe_code,
        reason = "set_len over bytes the decoder wrote, so that no zeroes are written first"
    )]
    // SAFETY: the caller wrote each of the first `written` bytes of the
    // capacity, as its contract states, and the capacity holds them.
    unsafe {
        out.set_len(written);
    }
    out
}
