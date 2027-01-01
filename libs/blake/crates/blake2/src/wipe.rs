#![forbid(unsafe_code)]

// Bound: the compression's frame with its callers' frames down to the public call, where spilled
// state and message words can stay.
const FRAME_OCTETS: usize = 1024;

const _: () = assert!(FRAME_OCTETS.is_multiple_of(16), "whole 16-byte stack slots");

#[expect(
    clippy::inline_always,
    reason = "`wipe_stack` must run from the frame that called the compressions"
)]
#[inline(always)]
pub(crate) fn wipe_frames() {
    ct_wipe::wipe_stack::<FRAME_OCTETS>();
}

// Bound: the one-shot worker's frame and the compression's frame below it.
const SHORT_FRAME_OCTETS: usize = 640;

const _: () = assert!(
    SHORT_FRAME_OCTETS.is_multiple_of(16),
    "whole 16-byte stack slots"
);

#[expect(
    clippy::inline_always,
    reason = "`wipe_stack` must run from the frame that called the one-shot worker"
)]
#[inline(always)]
pub(crate) fn wipe_short_frames() {
    ct_wipe::wipe_stack::<SHORT_FRAME_OCTETS>();
}
