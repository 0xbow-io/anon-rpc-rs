#![forbid(unsafe_code)]

// Bound: the frames of the many-way kernels with their callers' frames down to the public call,
// where spilled state and message words can stay.
const FRAME_OCTETS: usize = 2048;

// Bound: the frames of one compression at a time, on a single-chunk input.
const SHORT_FRAME_OCTETS: usize = 512;

const _: () = assert!(
    FRAME_OCTETS.is_multiple_of(16) && SHORT_FRAME_OCTETS.is_multiple_of(16),
    "whole 16-byte stack slots"
);

#[expect(
    clippy::inline_always,
    reason = "`wipe_stack` must run from the frame that called the compressions"
)]
#[inline(always)]
pub(crate) fn wipe_short_frames() {
    ct_wipe::wipe_stack::<SHORT_FRAME_OCTETS>();
}

#[expect(
    clippy::inline_always,
    reason = "`wipe_stack` must run from the frame that called the compressions"
)]
#[inline(always)]
pub(crate) fn wipe_frames() {
    ct_wipe::wipe_stack::<FRAME_OCTETS>();
}
