use ct_wipe::Wipe;

use crate::permutation::State;

#[inline]
pub(crate) fn wipe(lanes: &mut State) {
    u64::wipe_short(lanes);
}

#[inline]
pub(crate) fn wipe_digest(lanes: &mut [u64; 4]) {
    u64::wipe_short(lanes);
}

// Bound: the permutation kernels' frames with their callers' frames down to the public call. On
// aarch64 the residue example needs more than 96 octets and at most 128 for the SHAKE, KMAC and
// two- and four-way cases. Elsewhere the deepest is the portable round's frame on x86-64, 272
// octets with its saved registers.
const PERMUTATION_FRAME_OCTETS: usize = if cfg!(target_arch = "aarch64") {
    128
} else {
    512
};

// Bound: the 128 octets below the stack pointer that the x86-64 System V ABI lets a function
// write without moving the stack pointer. `keccak256_64` calls nothing, so it keeps the node
// hash's state there too, below its frame.
const RED_ZONE_OCTETS: usize = if cfg!(target_arch = "x86_64") { 128 } else { 0 };

// Bound: `keccak256_64`'s frame, where the inlined permutation spills the node hash's state: on
// aarch64 it is 416 octets, and the residue example needs more than 384 and at most 448. On
// x86-64 it is 384 octets with its saved registers and the return address, under the red zone,
// and the residue example needs more than 480 and at most 496.
const NODE_FRAME_OCTETS: usize = if cfg!(target_arch = "x86_64") {
    384 + RED_ZONE_OCTETS
} else {
    448
};

// Bound: the AVX2 four-way kernel's frame on x86-64.
const X4_FRAME_OCTETS: usize = if cfg!(target_arch = "x86_64") {
    2048
} else {
    PERMUTATION_FRAME_OCTETS
};

const _: () = assert!(
    PERMUTATION_FRAME_OCTETS.is_multiple_of(16)
        && NODE_FRAME_OCTETS.is_multiple_of(16)
        && X4_FRAME_OCTETS.is_multiple_of(16),
    "whole 16-byte stack slots"
);

#[expect(
    clippy::inline_always,
    reason = "`wipe_stack` must run from the frame that called the permutations"
)]
#[inline(always)]
pub(crate) fn wipe_frames() {
    ct_wipe::wipe_stack::<PERMUTATION_FRAME_OCTETS>();
}

#[expect(
    clippy::inline_always,
    reason = "`wipe_stack` must run from the frame that called the permutations"
)]
#[inline(always)]
pub(crate) fn wipe_x4_frames() {
    ct_wipe::wipe_stack::<X4_FRAME_OCTETS>();
}

#[expect(
    clippy::inline_always,
    reason = "`wipe_stack` must run from the frame that called the node hash"
)]
#[inline(always)]
pub(crate) fn wipe_node_frames() {
    ct_wipe::wipe_stack::<NODE_FRAME_OCTETS>();
}
