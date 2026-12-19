use ct_choice::CtEq;
#[cfg(feature = "alloc")]
use ct_wipe::Wipe;

#[inline(never)]
#[expect(
    clippy::indexing_slicing,
    reason = "`Ct.tags_equal_spec` proves every index in bounds"
)]
pub fn tags_equal(ours: &[u8; 16], theirs: &[u8; 16], len: usize) -> bool {
    assert!(len <= 16, "a tag has at most 16 octets");
    ours[..len].ct_eq(&theirs[..len]).to_bool()
}

#[cfg(feature = "alloc")]
#[inline]
pub fn wipe(buffer: &mut [u8]) {
    buffer.wipe();
}

#[inline]
pub fn clear(buffer: &mut [u8]) {
    buffer.fill(0);
}
