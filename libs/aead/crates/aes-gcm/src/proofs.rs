#[kani::proof]
fn gcm_lengths_keep_the_counter_from_j0() {
    let text: usize = kani::any();
    let aad: usize = kani::any();
    if crate::gcm::check_lengths(text, aad).is_ok() {
        let blocks = (text as u64).div_ceil(16);
        assert!(blocks < 1 << 32);
        assert!((text as u64).checked_mul(8).is_some());
        assert!((aad as u64).checked_mul(8).is_some());
    }
}

#[kani::proof]
fn a_counter_block_differs_from_its_start() {
    let icb: [u8; 16] = kani::any();
    let n: u32 = kani::any();
    kani::assume(n != 0);
    assert_ne!(crate::gcm::counter_block(&icb, n), icb);
}

#[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
mod aarch64 {
    use core::arch::aarch64::{poly64x2_t, uint8x16_t, uint32x4_t};

    use crate::{aes, ghash};

    fn any_vector() -> uint8x16_t {
        let octets: [u8; 16] = kani::any();
        #[expect(
            unsafe_code,
            reason = "a `uint8x16_t` and a `[u8; 16]` have the same size and bits"
        )]
        // SAFETY: both types are 16 bytes and every bit pattern is valid for each.
        unsafe {
            core::mem::transmute::<[u8; 16], uint8x16_t>(octets)
        }
    }

    fn aese(_: uint8x16_t, _: uint8x16_t) -> uint8x16_t {
        any_vector()
    }

    fn aesmc(_: uint8x16_t) -> uint8x16_t {
        any_vector()
    }

    fn sri<const N: i32>(_: uint32x4_t, _: uint32x4_t) -> uint32x4_t {
        let words: [u32; 4] = kani::any();
        #[expect(
            unsafe_code,
            reason = "a `uint32x4_t` and a `[u32; 4]` have the same size and bits"
        )]
        // SAFETY: both types are 16 bytes and every bit pattern is valid for each.
        unsafe {
            core::mem::transmute::<[u32; 4], uint32x4_t>(words)
        }
    }

    fn pmull(_: u64, _: u64) -> u128 {
        kani::any()
    }

    fn pmull2(_: poly64x2_t, _: poly64x2_t) -> u128 {
        kani::any()
    }

    fn any_prefix(octets: &[u8]) -> &[u8] {
        let len = kani::any();
        kani::assume(len <= octets.len());
        &octets[..len]
    }

    #[kani::proof]
    #[kani::unwind(62)]
    #[kani::stub(core::arch::aarch64::vaeseq_u8, aese)]
    #[kani::stub(core::arch::aarch64::vaesmcq_u8, aesmc)]
    #[kani::stub(core::arch::aarch64::vsriq_n_u32, sri)]
    fn armv8_expand_and_encrypt4_stay_in_bounds() {
        let key = [7; 32];
        let len = if kani::any() { 16 } else { 32 };
        let cipher = aes::Aes::new(&key[..len], aes::Backend::Armv8);
        let mut blocks = [[1; 16], [2; 16], [3; 16], [4; 16]];
        cipher.encrypt4(&mut blocks);
    }

    const GCTR_MAX: usize = 16 * 8 + 16 + 15;

    #[kani::proof]
    #[kani::unwind(18)]
    #[kani::stub(core::arch::aarch64::vaeseq_u8, aese)]
    #[kani::stub(core::arch::aarch64::vaesmcq_u8, aesmc)]
    #[kani::stub(core::arch::aarch64::vsriq_n_u32, sri)]
    fn armv8_gctr_stays_in_bounds() {
        let key = [7; 32];
        let len = if kani::any() { 16 } else { 32 };
        let cipher = aes::Aes::new(&key[..len], aes::Backend::Armv8);
        let mut text = [3; GCTR_MAX];
        let len = kani::any();
        kani::assume(len <= GCTR_MAX);
        assert!(cipher.gctr(&[5; 16], &mut text[..len]).is_some());
    }

    #[kani::proof]
    #[kani::unwind(18)]
    #[kani::stub(core::arch::aarch64::vaeseq_u8, aese)]
    #[kani::stub(core::arch::aarch64::vaesmcq_u8, aesmc)]
    fn armv8_gctr_of_twelve_rounds_stays_in_bounds() {
        let keys = [[7; 16]; aes::MAX_ROUND_KEYS];
        let mut text = [3; GCTR_MAX];
        let len = kani::any();
        kani::assume(len <= GCTR_MAX);
        let _ = aes::armv8::gctr(&keys, 12, &[5; 16], &mut text[..len]);
    }

    #[kani::proof]
    #[kani::unwind(16)]
    #[kani::stub(core::arch::aarch64::vaeseq_u8, aese)]
    #[kani::stub(core::arch::aarch64::vaesmcq_u8, aesmc)]
    fn armv8_encrypt_one_stays_in_bounds() {
        let keys: [[u8; 16]; aes::MAX_ROUND_KEYS] = kani::any();
        let rounds = match kani::any::<u8>() % 3 {
            0 => 10,
            1 => 12,
            _ => 14,
        };
        let _ = aes::armv8::encrypt_one(&keys, rounds, &kani::any());
    }

    #[kani::proof]
    #[kani::unwind(16)]
    #[kani::stub(core::arch::aarch64::vaeseq_u8, aese)]
    #[kani::stub(core::arch::aarch64::vaesmcq_u8, aesmc)]
    fn armv8_ctr_xor_stays_in_bounds() {
        let keys: [[u8; 16]; aes::MAX_ROUND_KEYS] = kani::any();
        let rounds = match kani::any::<u8>() % 3 {
            0 => 10,
            1 => 12,
            _ => 14,
        };
        let mut data: [u8; 64] = kani::any();
        let blocks = 2 + usize::from(kani::any::<u8>() % 3);
        aes::armv8::ctr_xor(&keys, rounds, &kani::any(), &mut data[..16 * blocks]);
    }

    const HASH_MAX: usize = 16 * 8 + 16 + 15;

    #[kani::proof]
    #[kani::unwind(20)]
    #[kani::stub(core::arch::aarch64::vmull_p64, pmull)]
    #[kani::stub(core::arch::aarch64::vmull_high_p64, pmull2)]
    fn pmull_hash_stays_in_bounds() {
        let key = ghash::Key::new(&[7; 16], ghash::Backend::Pmull);
        let (aad, text) = ([1; HASH_MAX], [2; HASH_MAX]);
        let _ = key.hash(any_prefix(&aad), any_prefix(&text), &[3; 16]);
    }

    #[kani::proof]
    #[kani::unwind(20)]
    #[kani::stub(core::arch::aarch64::vmull_p64, pmull)]
    #[kani::stub(core::arch::aarch64::vmull_high_p64, pmull2)]
    fn pmull_clmul_stays_in_bounds() {
        let key = ghash::Key::new(&[7; 16], ghash::Backend::Pmull);
        let mut hash = ghash::Ghash::new(&key);
        hash.padded(any_prefix(&[1; HASH_MAX]));
        hash.block(&[3; 16]);
        let _ = hash.finish();
    }

    const GCM_MAX: usize = 16 * 8 + 16 + 15;

    #[kani::proof]
    #[kani::unwind(20)]
    #[kani::stub(core::arch::aarch64::vaeseq_u8, aese)]
    #[kani::stub(core::arch::aarch64::vaesmcq_u8, aesmc)]
    #[kani::stub(core::arch::aarch64::vsriq_n_u32, sri)]
    #[kani::stub(core::arch::aarch64::vmull_p64, pmull)]
    #[kani::stub(core::arch::aarch64::vmull_high_p64, pmull2)]
    fn armv8_fused_gcm_stays_in_bounds() {
        let key = [7; 32];
        let len = if kani::any() { 16 } else { 32 };
        let cipher = aes::Aes::new(&key[..len], aes::Backend::Armv8);
        let hash = ghash::Key::new(&[7; 16], ghash::Backend::Pmull);
        let powers = hash.powers().expect("the PMULL backend keeps its powers");
        let mut text = [3; GCM_MAX];
        let len = kani::any();
        kani::assume(len <= GCM_MAX);
        let aad = [1; HASH_MAX];
        let tag = cipher.gcm(
            powers,
            &[5; 16],
            any_prefix(&aad),
            &mut text[..len],
            &[0; 16],
            kani::any(),
        );
        assert!(tag.is_some());
    }
}
