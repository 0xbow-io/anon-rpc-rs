use ct_wipe::Wipe;

#[inline]
pub(crate) fn wipe_bytes(bytes: &mut [u8]) {
    bytes.wipe();
}

// Bound: the compression frames below `expand`, which take at most 672 octets on x86-64, with the
// red zone below the portable SHA-512 compression, and 512 on wasm32, under one out-of-line
// `Hmac` or engine frame; aarch64 with the SHA-2 instructions spills none, and there the wipe is
// compiled out.
const EXPAND_FRAME_OCTETS: usize = 1024;

const _: () = assert!(
    EXPAND_FRAME_OCTETS.is_multiple_of(16),
    "whole 16-byte stack slots"
);

#[expect(
    clippy::inline_always,
    reason = "`wipe_stack` must run from the frame that called the compressions"
)]
#[inline(always)]
pub(crate) fn wipe_frames() {
    sha2_hmac::wipe_frames_below::<EXPAND_FRAME_OCTETS>();
}
