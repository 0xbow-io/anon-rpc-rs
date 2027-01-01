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

    use crate::{aes, ghash, polyval};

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

    fn tbl(_: uint8x16_t, _: uint8x16_t) -> uint8x16_t {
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
    #[kani::unwind(16)]
    #[kani::stub(core::arch::aarch64::vaeseq_u8, aese)]
    #[kani::stub(core::arch::aarch64::vaesmcq_u8, aesmc)]
    fn armv8_encrypt_one_stays_in_bounds() {
        let keys: [[u8; 16]; aes::MAX_ROUND_KEYS] = kani::any();
        let rounds = if kani::any() { 10 } else { 14 };
        let _ = aes::armv8::encrypt_one(&keys, rounds, &kani::any());
    }

    #[kani::proof]
    #[kani::unwind(16)]
    #[kani::stub(core::arch::aarch64::vaeseq_u8, aese)]
    #[kani::stub(core::arch::aarch64::vaesmcq_u8, aesmc)]
    fn armv8_ctr_xor_stays_in_bounds() {
        let keys: [[u8; 16]; aes::MAX_ROUND_KEYS] = kani::any();
        let rounds = if kani::any() { 10 } else { 14 };
        let mut data: [u8; 64] = kani::any();
        let blocks = 2 + usize::from(kani::any::<u8>() % 3);
        aes::armv8::ctr_xor(&keys, rounds, &kani::any(), &mut data[..16 * blocks]);
    }

    #[kani::proof]
    #[kani::unwind(17)]
    #[kani::stub(core::arch::aarch64::vaeseq_u8, aese)]
    #[kani::stub(core::arch::aarch64::vaesmcq_u8, aesmc)]
    fn armv8_ctr_run_stays_in_bounds() {
        let keys: [[u8; 16]; aes::MAX_ROUND_KEYS] = kani::any();
        let rounds = if kani::any() { 10 } else { 14 };
        let mut buffer: [u8; 16 * 9 + 15] = kani::any();
        let len = usize::from(kani::any::<u8>());
        kani::assume(len <= buffer.len());
        let _ = aes::armv8::ctr_run(&keys, rounds, &kani::any(), &mut buffer[..len]);
    }

    const SIV_MAX: usize = 16 * 9 + 15;

    #[kani::proof]
    #[kani::unwind(18)]
    #[kani::stub(core::arch::aarch64::vaeseq_u8, aese)]
    #[kani::stub(core::arch::aarch64::vaesmcq_u8, aesmc)]
    fn armv8_siv_ctr_stays_in_bounds() {
        let keys: [[u8; 16]; aes::MAX_ROUND_KEYS] = kani::any();
        let rounds = if kani::any() { 10 } else { 14 };
        let mut buffer: [u8; SIV_MAX] = kani::any();
        let len = usize::from(kani::any::<u8>());
        kani::assume(len <= buffer.len());
        aes::armv8::siv_ctr(&keys, rounds, &kani::any(), &mut buffer[..len]);
    }

    fn aesd(_: uint8x16_t, _: uint8x16_t) -> uint8x16_t {
        any_vector()
    }

    fn aesimc(_: uint8x16_t) -> uint8x16_t {
        any_vector()
    }

    #[kani::proof]
    #[kani::unwind(16)]
    #[kani::stub(core::arch::aarch64::vaesdq_u8, aesd)]
    #[kani::stub(core::arch::aarch64::vaesimcq_u8, aesimc)]
    fn armv8_invert_and_decrypt_one_stay_in_bounds() {
        let keys: [[u8; 16]; aes::MAX_ROUND_KEYS] = kani::any();
        let rounds = if kani::any() { 10 } else { 14 };
        let inverse = aes::armv8::invert(&keys, rounds);
        let kept = if kani::any() {
            &inverse[..=rounds]
        } else {
            &inverse[..]
        };
        let mut block = kani::any();
        aes::armv8::decrypt_one(kept, rounds, &mut block);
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

    #[kani::proof]
    #[kani::unwind(34)]
    #[kani::stub(core::arch::aarch64::vmull_p64, pmull)]
    #[kani::stub(core::arch::aarch64::vmull_high_p64, pmull2)]
    #[kani::stub(core::arch::aarch64::vqtbl1q_u8, tbl)]
    fn polyval_pmull_hash_stays_in_bounds() {
        let key: [u8; 16] = kani::any();
        let wide = polyval::Polyval::new(&key);
        let _ = wide.hash(&[[1; 16]; 1]);
        let _ = wide.hash(&[[1; 16]; 3]);
        let _ = wide.hash(&[[1; 16]; 4]);
        let _ = wide.hash(&[[1; 16]; 7]);
        let _ = wide.hash(&[[1; 16]; 32]);
        let _ = wide.hash_padded(&[[1; 16]; 2], any_prefix(&[1; PADDED_MAX]));
        let narrow = polyval::PolyvalBlock::new(&key);
        let _ = narrow.hash(&[[1; 16]; 1]);
        let _ = narrow.hash(&[[1; 16]; 3]);
    }

    const PADDED_MAX: usize = 16 * 5 + 15;

    #[kani::proof]
    #[kani::unwind(20)]
    #[kani::stub(core::arch::aarch64::vmull_p64, pmull)]
    #[kani::stub(core::arch::aarch64::vmull_high_p64, pmull2)]
    #[kani::stub(core::arch::aarch64::vqtbl1q_u8, tbl)]
    fn polyval_pmull_hash_segments_stays_in_bounds() {
        let key: [u8; 16] = kani::any();
        let wide = polyval::Polyval::new(&key);
        let (aad, text) = ([1; PADDED_MAX], [2; PADDED_MAX]);
        let _ = wide.hash_segments(any_prefix(&aad), any_prefix(&text), &[3; 16]);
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

#[cfg(target_arch = "x86_64")]
mod x86 {
    use core::arch::x86_64::__m128i;

    use crate::{aes, gcm, ghash};

    fn any_vector() -> __m128i {
        let octets: [u8; 16] = kani::any();
        #[expect(
            unsafe_code,
            reason = "an `__m128i` and a `[u8; 16]` have the same size and bits"
        )]
        // SAFETY: both types are 16 bytes and every bit pattern is valid for each.
        unsafe {
            core::mem::transmute::<[u8; 16], __m128i>(octets)
        }
    }

    fn aesenc(_: __m128i, _: __m128i) -> __m128i {
        any_vector()
    }

    fn pclmul<const IMM8: i32>(_: __m128i, _: __m128i) -> __m128i {
        any_vector()
    }

    fn any_word(_: [u8; 4]) -> [u8; 4] {
        kani::any()
    }

    fn any_schedule(_: &[u8]) -> [[u8; 4]; 4 * aes::MAX_ROUND_KEYS] {
        let words: [u128; aes::MAX_ROUND_KEYS] = kani::any();
        #[expect(
            unsafe_code,
            reason = "the schedule's words and one `u128` per round key have the same size"
        )]
        // SAFETY: both types are 240 bytes and every bit pattern is valid for each.
        unsafe {
            core::mem::transmute::<[u128; aes::MAX_ROUND_KEYS], [[u8; 4]; 4 * aes::MAX_ROUND_KEYS]>(
                words,
            )
        }
    }

    fn present() -> bool {
        true
    }

    fn any_prefix(octets: &[u8]) -> &[u8] {
        let len = kani::any();
        kani::assume(len <= octets.len());
        &octets[..len]
    }

    fn expand_and_encrypt4<const KEY: usize>() {
        let cipher = aes::Aes::new(&[7; KEY], aes::Backend::AesNi);
        let mut blocks = [[1; 16], [2; 16], [3; 16], [4; 16]];
        cipher.encrypt4(&mut blocks);
    }

    #[kani::proof]
    #[kani::unwind(62)]
    #[kani::stub(crate::aes::sub_word, any_word)]
    #[kani::stub(crate::aes::x86::available, present)]
    #[kani::stub(core::arch::x86_64::_mm_aesenc_si128, aesenc)]
    #[kani::stub(core::arch::x86_64::_mm_aesenclast_si128, aesenc)]
    fn aes_ni_128_expand_and_encrypt4_stay_in_bounds() {
        expand_and_encrypt4::<16>();
    }

    #[kani::proof]
    #[kani::unwind(62)]
    #[kani::stub(crate::aes::sub_word, any_word)]
    #[kani::stub(crate::aes::x86::available, present)]
    #[kani::stub(core::arch::x86_64::_mm_aesenc_si128, aesenc)]
    #[kani::stub(core::arch::x86_64::_mm_aesenclast_si128, aesenc)]
    fn aes_ni_256_expand_and_encrypt4_stay_in_bounds() {
        expand_and_encrypt4::<32>();
    }

    #[kani::proof]
    #[kani::unwind(16)]
    #[kani::stub(crate::aes::x86::available, present)]
    #[kani::stub(core::arch::x86_64::_mm_aesenc_si128, aesenc)]
    #[kani::stub(core::arch::x86_64::_mm_aesenclast_si128, aesenc)]
    fn aes_ni_encrypt4_stays_in_bounds() {
        let keys: [[u8; 16]; aes::MAX_ROUND_KEYS] = kani::any();
        let rounds = if kani::any() { 10 } else { 14 };
        let mut blocks: [[u8; 16]; 4] = kani::any();
        aes::x86::encrypt4(&keys, rounds, &mut blocks);
    }

    fn aesimc(_: __m128i) -> __m128i {
        any_vector()
    }

    #[kani::proof]
    #[kani::unwind(16)]
    #[kani::stub(crate::aes::x86::available, present)]
    #[kani::stub(core::arch::x86_64::_mm_aesimc_si128, aesimc)]
    #[kani::stub(core::arch::x86_64::_mm_aesdec_si128, aesenc)]
    #[kani::stub(core::arch::x86_64::_mm_aesdeclast_si128, aesenc)]
    fn aes_ni_invert_and_decrypt_one_stay_in_bounds() {
        let keys: [[u8; 16]; aes::MAX_ROUND_KEYS] = kani::any();
        let rounds = match kani::any::<u8>() % 3 {
            0 => 10,
            1 => 12,
            _ => 14,
        };
        let inverse = aes::x86::invert(&keys, rounds);
        let kept = if kani::any() {
            &inverse[..=rounds]
        } else {
            &inverse[..]
        };
        let mut block = kani::any();
        aes::x86::decrypt_one(kept, rounds, &mut block);
    }

    const GCTR_MAX: usize = 16 * 8 + 16 + 15;

    fn gcm_ctr<const KEY: usize>() {
        let cipher = gcm::Gcm::new(&[7; KEY], aes::Backend::AesNi, ghash::Backend::Clmul);
        let mut text = [3; GCTR_MAX];
        let len = kani::any();
        kani::assume(len <= GCTR_MAX);
        cipher.ctr(&[5; 16], &mut text[..len]);
    }

    #[kani::proof]
    #[kani::unwind(18)]
    #[kani::stub(crate::aes::key_expansion, any_schedule)]
    #[kani::stub(crate::aes::x86::available, present)]
    #[kani::stub(crate::ghash::clmul::available, present)]
    #[kani::stub(core::arch::x86_64::_mm_aesenc_si128, aesenc)]
    #[kani::stub(core::arch::x86_64::_mm_aesenclast_si128, aesenc)]
    #[kani::stub(core::arch::x86_64::_mm_clmulepi64_si128, pclmul)]
    fn aes_ni_128_ctr_stays_in_bounds() {
        gcm_ctr::<16>();
    }

    #[kani::proof]
    #[kani::unwind(18)]
    #[kani::stub(crate::aes::key_expansion, any_schedule)]
    #[kani::stub(crate::aes::x86::available, present)]
    #[kani::stub(crate::ghash::clmul::available, present)]
    #[kani::stub(core::arch::x86_64::_mm_aesenc_si128, aesenc)]
    #[kani::stub(core::arch::x86_64::_mm_aesenclast_si128, aesenc)]
    #[kani::stub(core::arch::x86_64::_mm_clmulepi64_si128, pclmul)]
    fn aes_ni_256_ctr_stays_in_bounds() {
        gcm_ctr::<32>();
    }

    const HASH_MAX: usize = 16 * 8 + 16 + 15;

    #[kani::proof]
    #[kani::unwind(20)]
    #[kani::stub(crate::ghash::clmul::available, present)]
    #[kani::stub(core::arch::x86_64::_mm_clmulepi64_si128, pclmul)]
    fn clmul_hash_stays_in_bounds() {
        let key = ghash::Key::new(&[7; 16], ghash::Backend::Clmul);
        let (aad, text) = ([1; HASH_MAX], [2; HASH_MAX]);
        let _ = key.hash(any_prefix(&aad), any_prefix(&text), &[3; 16]);
    }

    #[kani::proof]
    #[kani::unwind(20)]
    #[kani::stub(crate::ghash::clmul::available, present)]
    #[kani::stub(core::arch::x86_64::_mm_clmulepi64_si128, pclmul)]
    fn clmul_ghash_stays_in_bounds() {
        let key = ghash::Key::new(&[7; 16], ghash::Backend::Clmul);
        let mut hash = ghash::Ghash::new(&key);
        hash.padded(any_prefix(&[1; HASH_MAX]));
        hash.block(&[3; 16]);
        let _ = hash.finish();
    }

    const PADDED_MAX: usize = 16 * 5 + 15;

    const GCM_MAX: usize = 16 * 8 + 16 + 15;
    // Bound: five blocks and a partial one of additional data, which reach every loop of GHASH
    // and its partial block. With the 159 octets of the other harnesses, AES-256's four extra
    // rounds ran CBMC out of memory under emulation.
    const AAD_256_MAX: usize = 16 * 4 + 16 + 15;

    fn seal<const KEY: usize, const AAD: usize>() {
        let cipher = gcm::Gcm::new(&[7; KEY], aes::Backend::AesNi, ghash::Backend::Clmul);
        let mut text = [3; GCM_MAX];
        let len = kani::any();
        kani::assume(len <= GCM_MAX);
        let aad = [1; AAD];
        let tag = cipher.seal(&[5; 16], any_prefix(&aad), &mut text[..len]);
        assert!(tag.is_ok());
    }

    #[kani::proof]
    #[kani::unwind(20)]
    #[kani::stub(crate::aes::key_expansion, any_schedule)]
    #[kani::stub(crate::aes::x86::available, present)]
    #[kani::stub(crate::ghash::clmul::available, present)]
    #[kani::stub(core::arch::x86_64::_mm_aesenc_si128, aesenc)]
    #[kani::stub(core::arch::x86_64::_mm_aesenclast_si128, aesenc)]
    #[kani::stub(core::arch::x86_64::_mm_clmulepi64_si128, pclmul)]
    fn aes_ni_128_clmul_gcm_stays_in_bounds() {
        seal::<16, HASH_MAX>();
    }

    #[kani::proof]
    #[kani::unwind(20)]
    #[kani::stub(crate::aes::key_expansion, any_schedule)]
    #[kani::stub(crate::aes::x86::available, present)]
    #[kani::stub(crate::ghash::clmul::available, present)]
    #[kani::stub(core::arch::x86_64::_mm_aesenc_si128, aesenc)]
    #[kani::stub(core::arch::x86_64::_mm_aesenclast_si128, aesenc)]
    #[kani::stub(core::arch::x86_64::_mm_clmulepi64_si128, pclmul)]
    fn aes_ni_256_clmul_gcm_stays_in_bounds() {
        seal::<32, AAD_256_MAX>();
    }
}
