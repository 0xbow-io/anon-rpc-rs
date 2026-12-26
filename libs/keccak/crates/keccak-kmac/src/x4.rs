#![forbid(unsafe_code)]

use crate::permutation::State;
use crate::sponge::{Domain, read_bytes};
use crate::wipe::wipe;
use crate::x2::absorb_single_block;

#[inline]
pub fn keccak_f1600_x4(states: &mut [State; 4]) {
    permute_x4(states);
    crate::wipe::wipe_x4_frames();
}

#[doc(hidden)]
#[inline]
pub fn keccak_f1600_x4_unwiped(states: &mut [State; 4]) {
    permute_x4(states);
}

#[inline]
pub(crate) fn permute_x4(states: &mut [State; 4]) {
    #[cfg(target_arch = "x86_64")]
    if crate::simd::avx2::available() {
        crate::simd::avx2::keccak_f1600_x4(states);
        return;
    }
    #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
    if crate::simd::neon::sha3_available() {
        crate::simd::neon::keccak_f1600_x4_sha3(states);
    } else {
        crate::simd::neon::keccak_f1600_x4_hybrid(states);
    }
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    crate::simd::wasm::keccak_f1600_x4(states);
    #[cfg(not(any(
        all(target_arch = "aarch64", target_feature = "neon"),
        all(target_arch = "wasm32", target_feature = "simd128")
    )))]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `x86.x4_loop_spec` proves the index in range"
    )]
    {
        let mut i = 0;
        // Bound: the four states.
        while i < 4 {
            crate::permutation::keccak_p1600(
                &mut states[i],
                crate::permutation::KECCAK_F1600_ROUNDS,
            );
            i += 1;
        }
    }
}

pub struct SpongeX4<const RATE: usize> {
    states: [State; 4],
}

impl<const RATE: usize> SpongeX4<RATE> {
    #[inline]
    pub fn absorb_final(inputs: [&[u8]; 4], domain: Domain) -> Self {
        Self {
            states: [
                absorb_single_block(RATE, inputs[0], domain),
                absorb_single_block(RATE, inputs[1], domain),
                absorb_single_block(RATE, inputs[2], domain),
                absorb_single_block(RATE, inputs[3], domain),
            ],
        }
    }

    #[inline]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `Multi.x4_squeeze_blocks_spec` proves every index in range"
    )]
    pub fn squeeze_blocks(&mut self, out: &mut [[u8; RATE]; 4]) {
        permute_x4(&mut self.states);
        let mut i = 0;
        // Bound: the four states.
        while i < 4 {
            read_bytes(&self.states[i], 0, &mut out[i]);
            i += 1;
        }
        crate::wipe::wipe_x4_frames();
    }
}

impl<const RATE: usize> Drop for SpongeX4<RATE> {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `Multi.x4_drop_spec` proves every index in range"
    )]
    fn drop(&mut self) {
        let mut i = 0;
        // Bound: the four states.
        while i < 4 {
            wipe(&mut self.states[i]);
            i += 1;
        }
    }
}
