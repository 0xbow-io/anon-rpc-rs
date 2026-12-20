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
pub(crate) fn wipe_words64(words: &mut [u64; 8]) {
    words.wipe();
}

const KERNELS_KEEP_STATE_IN_REGISTERS: bool = cfg!(all(
    target_arch = "aarch64",
    target_feature = "sha2",
    target_feature = "sha3"
));

// Bound: the 128 octets below the stack pointer that the x86-64 System V ABI lets a function
// write without moving the stack pointer. The portable SHA-512 compression calls nothing, so it
// keeps its state there too, below its frame.
const RED_ZONE_OCTETS: usize = if cfg!(target_arch = "x86_64") { 128 } else { 0 };

// Bound: the compression frames below the public call that wipes, where the kernels spill: the
// deepest is the portable SHA-512 frame on x86-64, 544 octets with its saved registers and the
// return address, and the red zone below it. The residue example needs more than 640 octets
// and at most 656 there. Elsewhere 512 octets cover the frames. The aarch64 kernels with the
// SHA-2 instructions spill none, and there the wipe is compiled out.
const COMPRESSION_FRAME_OCTETS: usize = if cfg!(target_arch = "x86_64") {
    544 + RED_ZONE_OCTETS
} else {
    512
};

// Bound: `mac`'s frame, which holds the copy of the keyed inner state the compiler makes while
// it builds the MAC, and the frames below it. On aarch64, where the compressions spill nothing,
// the residue example needs more than 320 octets and at most 384 for HMAC-SHA-256; elsewhere the
// compression frames below `mac` take more.
const MAC_FRAME_OCTETS: usize = if KERNELS_KEEP_STATE_IN_REGISTERS {
    384
} else {
    2048
};

// Bound: the frame of the aarch64 HMAC-SHA-256 kernel `hmac_tail`, measured from its prologue
// at opt-level 3: 48 octets, which hold the caller's saved vector registers and the address of
// the round constants, and no state; the residue example's `hmac_sha256_tail` and
// `hmac_sha256_frames` cases check it. The frame fits under the per-call wipe of every caller,
// so a kernel that spilled would still be covered wherever the wipe runs.
const HMAC_KERNEL_FRAME_OCTETS: usize = 48;

const _: () = assert!(
    COMPRESSION_FRAME_OCTETS.is_multiple_of(16) && MAC_FRAME_OCTETS.is_multiple_of(16),
    "whole 16-byte stack slots"
);

const _: () = assert!(
    HMAC_KERNEL_FRAME_OCTETS <= COMPRESSION_FRAME_OCTETS,
    "the HMAC kernel's frame falls under the compressions' wipe"
);

const _: () = assert!(
    HMAC_KERNEL_FRAME_OCTETS <= MAC_FRAME_OCTETS,
    "the HMAC kernel's frame falls under the one-call MAC's wipe"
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
