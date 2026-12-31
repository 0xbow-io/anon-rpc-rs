#![expect(unsafe_code, reason = "the harnesses call #[target_feature] functions")]

#[cfg(all(
    target_arch = "aarch64",
    target_feature = "neon",
    target_endian = "little"
))]
mod neon {
    use crate::simd::neon;

    #[kani::proof]
    fn byte_load_and_store_round_trip() {
        let bytes: [u8; 16] = kani::any();
        let mut out = [0u8; 16];
        // SAFETY: the harness runs on an aarch64 target with `neon`.
        let v = unsafe { neon::load(&bytes) };
        // SAFETY: as above.
        unsafe { neon::store_bytes(&mut out, v) };
        assert_eq!(out, bytes);
    }

    #[kani::proof]
    fn word_load_and_store_round_trip() {
        let words: [u32; 4] = kani::any();
        let mut out = [0u32; 4];
        // SAFETY: the harness runs on an aarch64 target with `neon`.
        let v = unsafe { neon::vector(&words) };
        // SAFETY: as above.
        unsafe { neon::store_words(&mut out, v) };
        assert_eq!(out, words);
    }
}
