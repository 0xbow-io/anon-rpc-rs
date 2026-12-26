#![forbid(unsafe_code)]

use crate::permutation::{LANES, State};
use crate::sponge::{Domain, STATE_BYTES, read_bytes, xor_byte, xor_bytes};
use crate::wipe::wipe;

#[inline]
pub fn keccak_f1600_x2(a: &mut State, b: &mut State) {
    permute_x2(a, b);
    crate::wipe::wipe_frames();
}

#[inline]
pub(crate) fn permute_x2(a: &mut State, b: &mut State) {
    #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
    if crate::simd::neon::sha3_available() {
        crate::simd::neon::keccak_f1600_x2_sha3(a, b);
        return;
    }
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    {
        crate::simd::wasm::keccak_f1600_x2(a, b);
    }
    #[cfg(all(target_arch = "aarch64", target_feature = "neon", keccak_x2 = "hybrid"))]
    {
        crate::simd::neon::keccak_f1600_x2_hybrid(a, b);
    }
    #[cfg(not(any(
        all(target_arch = "wasm32", target_feature = "simd128"),
        all(target_arch = "aarch64", target_feature = "neon", keccak_x2 = "hybrid")
    )))]
    {
        crate::permutation::keccak_p1600(a, crate::permutation::KECCAK_F1600_ROUNDS);
        crate::permutation::keccak_p1600(b, crate::permutation::KECCAK_F1600_ROUNDS);
    }
}

#[inline]
pub(crate) fn absorb_single_block(rate: usize, input: &[u8], domain: Domain) -> State {
    assert!(
        input.len() < rate,
        "a single-block input is shorter than the rate"
    );
    assert!(rate <= STATE_BYTES, "a rate fits in the state");
    let mut state = [0; LANES];
    xor_bytes(&mut state, 0, input);
    xor_byte(&mut state, input.len(), domain.byte());
    xor_byte(&mut state, rate - 1, 0x80);
    state
}

pub struct SpongeX2<const RATE: usize> {
    a: State,
    b: State,
}

impl<const RATE: usize> SpongeX2<RATE> {
    #[inline]
    pub fn absorb_final(inputs: [&[u8]; 2], domain: Domain) -> Self {
        Self {
            a: absorb_single_block(RATE, inputs[0], domain),
            b: absorb_single_block(RATE, inputs[1], domain),
        }
    }

    #[inline]
    pub fn squeeze_blocks(&mut self, out_a: &mut [u8; RATE], out_b: &mut [u8; RATE]) {
        permute_x2(&mut self.a, &mut self.b);
        read_bytes(&self.a, 0, out_a);
        read_bytes(&self.b, 0, out_b);
        crate::wipe::wipe_frames();
    }
}

impl<const RATE: usize> Drop for SpongeX2<RATE> {
    fn drop(&mut self) {
        wipe(&mut self.a);
        wipe(&mut self.b);
    }
}
