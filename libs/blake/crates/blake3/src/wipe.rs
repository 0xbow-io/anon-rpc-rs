#![forbid(unsafe_code)]

// Bound: one compression at a time on a single chunk, with the frames down to the public call.
pub(crate) const CHUNK_FRAMES: usize = 512;

// Bound: the merges of the chaining-value stack or the chunks of one HKDF call, one compression
// at a time.
pub(crate) const MERGE_FRAMES: usize = 1280;

// Bound: a tree of up to 16 chunks, or the output blocks, in the many-way kernels.
pub(crate) const TREE_FRAMES: usize = 3584;

// Bound: a hasher in a frame of its own, above the many-way kernels.
pub(crate) const HASHER_FRAMES: usize = 6656;

const _: () = assert!(
    CHUNK_FRAMES.is_multiple_of(16)
        && MERGE_FRAMES.is_multiple_of(16)
        && TREE_FRAMES.is_multiple_of(16)
        && HASHER_FRAMES.is_multiple_of(16),
    "whole 16-byte stack slots"
);

#[expect(
    clippy::inline_always,
    reason = "`wipe_stack` must run from the frame that called the compressions"
)]
#[inline(always)]
pub(crate) fn frames<const OCTETS: usize>() {
    ct_wipe::wipe_stack::<OCTETS>();
}
