use alloc::vec::Vec;

use crate::{Error, TAG_BYTES, ct};

#[inline]
pub fn seal_buffer(plaintext: &[u8]) -> Vec<u8> {
    #[expect(
        clippy::disallowed_methods,
        reason = "the length of a plaintext the caller already holds, and the tag"
    )]
    let mut out = Vec::with_capacity(plaintext.len() + TAG_BYTES);
    out.extend_from_slice(plaintext);
    out
}

#[inline]
pub fn sealed_vec(
    mut out: Vec<u8>,
    sealed: Result<[u8; TAG_BYTES], Error>,
) -> Result<Vec<u8>, Error> {
    match sealed {
        Ok(tag) => {
            out.extend_from_slice(&tag);
            Ok(out)
        }
        Err(error) => {
            ct::wipe(&mut out);
            Err(error)
        }
    }
}

#[inline]
pub fn open_buffer(sealed: &[u8]) -> Option<(Vec<u8>, [u8; TAG_BYTES])> {
    let split = sealed.len().checked_sub(TAG_BYTES)?;
    let (ciphertext, tag) = sealed.split_at(split);
    let mut expected = [0u8; TAG_BYTES];
    expected.copy_from_slice(tag);
    Some((ciphertext.to_vec(), expected))
}
