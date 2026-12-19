#![forbid(unsafe_code)]

use ct_wipe::Wipe;

#[inline]
pub(crate) fn wipe_bytes(bytes: &mut [u8]) {
    bytes.wipe();
}

#[inline]
pub(crate) fn wipe_words32(words: &mut [u32; 8]) {
    words.wipe();
}

#[inline]
pub(crate) fn wipe_block32(words: &mut [u32; 16]) {
    words.wipe();
}

#[inline]
pub(crate) fn wipe_words64(words: &mut [u64; 8]) {
    words.wipe();
}

const KERNELS_KEEP_STATE_IN_REGISTERS: bool = cfg!(all(
    target_arch = "aarch64",
    target_feature = "sha2",
    target_feature = "sha3"
));

// Bound: the compression frames below the public call that wipes, where the kernels spill: the
// deepest is the portable SHA-512 frame on x86-64, 448 octets with its saved registers. The
// aarch64 kernels with the SHA-2 instructions spill none, and there the wipe is compiled out.
const COMPRESSION_FRAME_OCTETS: usize = 512;

// Bound: `mac`'s frame, which holds the copy of the keyed inner state the compiler makes while
// it builds the MAC, and the frames below it. On aarch64, where the compressions spill nothing,
// the residue example needs more than 320 octets and at most 384 for HMAC-SHA-256; elsewhere the
// compression frames below `mac` take more.
const MAC_FRAME_OCTETS: usize = if KERNELS_KEEP_STATE_IN_REGISTERS {
    384
} else {
    2048
};

// Bound: the frames of the aarch64 HMAC-SHA-256 kernels, measured from their prologues:
// `hmac_tail` takes 64 octets and `hmac_chain` 112. They hold the frame record, the caller's
// saved registers and the round constants, and no state; the residue example's
// `hmac_sha256_tail`, `hmac_sha256_frames` and `pbkdf2_sha256` cases check it. Each frame fits
// under the per-call wipe of every caller, so a kernel that spilled would still be covered
// wherever the wipe runs.
const HMAC_KERNEL_FRAME_OCTETS: usize = 112;

const _: () = assert!(
    COMPRESSION_FRAME_OCTETS.is_multiple_of(16) && MAC_FRAME_OCTETS.is_multiple_of(16),
    "whole 16-byte stack slots"
);

const _: () = assert!(
    HMAC_KERNEL_FRAME_OCTETS <= COMPRESSION_FRAME_OCTETS
        && HMAC_KERNEL_FRAME_OCTETS <= MAC_FRAME_OCTETS,
    "the HMAC kernels' frames fall under the per-call wipes"
);

#[expect(
    clippy::inline_always,
    reason = "`wipe_stack` must run from the frame that called the compressions"
)]
#[inline(always)]
pub(crate) fn wipe_frames() {
    wipe_frames_below::<COMPRESSION_FRAME_OCTETS>();
}

#[expect(
    clippy::inline_always,
    reason = "`wipe_stack` must run from the frame that called the compressions"
)]
#[inline(always)]
pub(crate) fn wipe_portable_frames() {
    ct_wipe::wipe_stack::<COMPRESSION_FRAME_OCTETS>();
}

#[expect(
    clippy::inline_always,
    reason = "`wipe_stack` must run from the frame that called `mac`"
)]
#[inline(always)]
pub(crate) fn wipe_mac_frames() {
    ct_wipe::wipe_stack::<MAC_FRAME_OCTETS>();
}

#[doc(hidden)]
#[expect(
    clippy::inline_always,
    reason = "`wipe_stack` must run from the frame that called the compressions"
)]
#[inline(always)]
pub fn wipe_frames_below<const OCTETS: usize>() {
    if !KERNELS_KEEP_STATE_IN_REGISTERS {
        ct_wipe::wipe_stack::<OCTETS>();
    }
}
