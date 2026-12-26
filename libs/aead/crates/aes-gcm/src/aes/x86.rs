#![expect(unsafe_code, reason = "calls into target-feature functions")]

use core::arch::x86_64::{
    __m128i, _mm_aesdec_si128, _mm_aesdeclast_si128, _mm_aesenc_si128, _mm_aesenclast_si128,
    _mm_aesimc_si128, _mm_setzero_si128, _mm_xor_si128,
};

use super::{Block, MAX_ROUND_KEYS};
use crate::sse::{from_u128, to_u128};

pub(super) fn available() -> bool {
    #[cfg(target_feature = "aes")]
    {
        true
    }
    #[cfg(all(not(target_feature = "aes"), feature = "std"))]
    {
        std::arch::is_x86_feature_detected!("aes")
    }
    #[cfg(all(not(target_feature = "aes"), not(feature = "std")))]
    {
        false
    }
}

#[inline]
#[target_feature(enable = "sse2")]
fn load(block: &Block) -> __m128i {
    from_u128(u128::from_le_bytes(*block))
}

#[inline]
#[target_feature(enable = "sse2")]
fn octets(value: __m128i) -> Block {
    to_u128(value).to_le_bytes()
}

pub(crate) fn encrypt4(keys: &[Block; MAX_ROUND_KEYS], rounds: usize, blocks: &mut [Block; 4]) {
    assert!(
        available(),
        "the AES-NI backend runs only where the CPU has the instructions"
    );
    // SAFETY: `available` found the `aes` feature, the only one `encrypt4_aesni` enables.
    unsafe { encrypt4_aesni(keys, rounds, blocks) }
}

#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`X86.encrypt4_aesni_spec` proves every index in bounds"
)]
fn encrypt4_aesni(keys: &[Block; MAX_ROUND_KEYS], rounds: usize, blocks: &mut [Block; 4]) {
    assert!(
        rounds == 10 || rounds == 12 || rounds == 14,
        "AES has 10, 12 or 14 rounds"
    );
    let mut rk = [_mm_setzero_si128(); MAX_ROUND_KEYS];
    let mut i = 0;
    // Bound: `rounds` is 10, 12 or 14, asserted above.
    while i <= rounds {
        rk[i] = load(&keys[i]);
        i += 1;
    }
    let mut s = [
        _mm_xor_si128(load(&blocks[0]), rk[0]),
        _mm_xor_si128(load(&blocks[1]), rk[0]),
        _mm_xor_si128(load(&blocks[2]), rk[0]),
        _mm_xor_si128(load(&blocks[3]), rk[0]),
    ];
    let mut round = 1;
    // Bound: `rounds - 1` middle rounds, and `rounds` is at most 14.
    while round < rounds {
        s[0] = _mm_aesenc_si128(s[0], rk[round]);
        s[1] = _mm_aesenc_si128(s[1], rk[round]);
        s[2] = _mm_aesenc_si128(s[2], rk[round]);
        s[3] = _mm_aesenc_si128(s[3], rk[round]);
        round += 1;
    }
    let mut out = [[0; 16]; 4];
    let mut k = 0;
    // Bound: four blocks.
    while k < 4 {
        out[k] = octets(_mm_aesenclast_si128(s[k], rk[rounds]));
        k += 1;
    }
    *blocks = out;
}

pub(crate) fn invert(keys: &[Block; MAX_ROUND_KEYS], rounds: usize) -> [Block; MAX_ROUND_KEYS] {
    assert!(
        available(),
        "the AES-NI backend runs only where the CPU has the instructions"
    );
    assert!(
        rounds == 10 || rounds == 12 || rounds == 14,
        "AES has 10, 12 or 14 rounds"
    );
    // SAFETY: `available` found the `aes` feature, the only one `invert_aesni` enables.
    unsafe { invert_aesni(keys, rounds) }
}

#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`rounds` is at most 14, asserted by `invert`, and both arrays have 15 slots; \
              Kani's `aes_ni_invert_and_decrypt_one_stay_in_bounds` checks each"
)]
fn invert_aesni(keys: &[Block; MAX_ROUND_KEYS], rounds: usize) -> [Block; MAX_ROUND_KEYS] {
    let mut inverse = [[0u8; 16]; MAX_ROUND_KEYS];
    inverse[0] = keys[rounds];
    inverse[rounds] = keys[0];
    let mut i = 1;
    // Bound: `rounds - 1` middle round keys, and `rounds` is at most 14.
    while i < rounds {
        inverse[i] = octets(_mm_aesimc_si128(load(&keys[rounds - i])));
        i += 1;
    }
    inverse
}

#[inline]
pub(crate) fn decrypt_one(inverse: &[Block], rounds: usize, block: &mut Block) {
    assert!(
        available(),
        "the AES-NI backend runs only where the CPU has the instructions"
    );
    assert!(
        rounds == 10 || rounds == 12 || rounds == 14,
        "AES has 10, 12 or 14 rounds"
    );
    assert!(inverse.len() > rounds, "a round key per round and one more");
    // SAFETY: `available` found the `aes` feature, the only one `decrypt_one_aesni` enables.
    unsafe { decrypt_one_aesni(inverse, rounds, block) }
}

#[target_feature(enable = "aes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`decrypt_one` asserts more round keys than `rounds`; Kani's \
              `aes_ni_invert_and_decrypt_one_stay_in_bounds` checks each"
)]
fn decrypt_one_aesni(inverse: &[Block], rounds: usize, block: &mut Block) {
    let mut s = _mm_xor_si128(load(block), load(&inverse[0]));
    let mut round = 1;
    // Bound: `rounds - 1` middle rounds, and `rounds` is at most 14.
    while round < rounds {
        s = _mm_aesdec_si128(s, load(&inverse[round]));
        round += 1;
    }
    *block = octets(_mm_aesdeclast_si128(s, load(&inverse[rounds])));
}
