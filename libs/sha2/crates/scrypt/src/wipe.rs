use ct_wipe::Wipe;

use crate::ScryptBlock;

#[inline]
pub(crate) fn wipe_bytes(bytes: &mut [u8]) {
    bytes.wipe();
}

#[inline]
pub(crate) fn wipe_blocks(blocks: &mut [ScryptBlock]) {
    blocks.fill(ScryptBlock::default());
    ct_wipe::barrier(blocks);
}

// Bound: the compression frames below `scrypt`'s PBKDF2 calls, which take at most 512 octets on
// x86-64 and wasm32, under one out-of-line `Hmac` or engine frame; aarch64 with the SHA-2
// instructions spills none, and there the wipe is compiled out.
const DERIVATION_FRAME_OCTETS: usize = 1024;

const _: () = assert!(
    DERIVATION_FRAME_OCTETS.is_multiple_of(16),
    "whole 16-byte stack slots"
);

#[expect(
    clippy::inline_always,
    reason = "`wipe_stack` must run from the frame that called the compressions"
)]
#[inline(always)]
pub(crate) fn wipe_frames() {
    sha2_hmac::wipe_frames_below::<DERIVATION_FRAME_OCTETS>();
}
