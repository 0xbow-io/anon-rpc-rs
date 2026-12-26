use crate::sha256::{K, SHA256_BLOCK_LEN};

#[inline]
pub(crate) fn sha256_available() -> bool {
    #[cfg(all(
        target_feature = "sha",
        target_feature = "sse2",
        target_feature = "ssse3",
        target_feature = "sse4.1"
    ))]
    {
        true
    }
    #[cfg(all(
        not(all(
            target_feature = "sha",
            target_feature = "sse2",
            target_feature = "ssse3",
            target_feature = "sse4.1"
        )),
        feature = "std"
    ))]
    {
        std::arch::is_x86_feature_detected!("sha")
            && std::arch::is_x86_feature_detected!("sse2")
            && std::arch::is_x86_feature_detected!("ssse3")
            && std::arch::is_x86_feature_detected!("sse4.1")
    }
    #[cfg(all(
        not(all(
            target_feature = "sha",
            target_feature = "sse2",
            target_feature = "ssse3",
            target_feature = "sse4.1"
        )),
        not(feature = "std")
    ))]
    {
        false
    }
}

#[inline]
#[expect(
    unsafe_code,
    reason = "a #[target_feature] function needs an unsafe call from code without the attribute"
)]
pub(crate) fn sha256_compress(state: &mut [u32; 8], data: &[u8]) {
    assert!(sha256_available(), "the CPU has SHA-NI");
    assert!(
        data.len().is_multiple_of(SHA256_BLOCK_LEN),
        "the compression takes whole blocks"
    );
    // SAFETY: `sha256_available` holds, so the CPU has `sha`, `sse2`, `ssse3` and `sse4.1`.
    // `shani::blocks` takes plain references and reads no memory through pointers.
    unsafe { shani::blocks(state, data) }
}

mod shani {
    use core::arch::x86_64::{
        __m128i, _mm_add_epi32, _mm_alignr_epi8, _mm_blend_epi16, _mm_extract_epi32, _mm_set_epi32,
        _mm_set_epi64x, _mm_sha256msg1_epu32, _mm_sha256msg2_epu32, _mm_sha256rnds2_epu32,
        _mm_shuffle_epi8, _mm_shuffle_epi32,
    };

    use super::{K, SHA256_BLOCK_LEN};

    #[inline]
    #[target_feature(enable = "sse2")]
    fn u32x4(w0: u32, w1: u32, w2: u32, w3: u32) -> __m128i {
        _mm_set_epi32(
            w3.cast_signed(),
            w2.cast_signed(),
            w1.cast_signed(),
            w0.cast_signed(),
        )
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`X86Hw256.k_eq` proves every index in bounds"
    )]
    #[inline]
    #[target_feature(enable = "sse2")]
    fn k(i: usize) -> __m128i {
        u32x4(K[4 * i], K[4 * i + 1], K[4 * i + 2], K[4 * i + 3])
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`X86Hw256.words_spec` proves every index in bounds"
    )]
    #[inline]
    #[target_feature(enable = "sse2,ssse3")]
    fn words(block: &[u8], i: usize) -> __m128i {
        let b = &block[16 * i..16 * i + 16];
        let lo = i64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
        let hi = i64::from_le_bytes([b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]]);
        let swap = _mm_set_epi64x(0x0c0d_0e0f_0809_0a0b, 0x0405_0607_0001_0203);
        _mm_shuffle_epi8(_mm_set_epi64x(hi, lo), swap)
    }

    macro_rules! rounds4 {
        ($abef:ident, $cdgh:ident, $m:expr, $i:expr) => {
            let wk = _mm_add_epi32($m, k($i));
            $cdgh = _mm_sha256rnds2_epu32($cdgh, $abef, wk);
            $abef = _mm_sha256rnds2_epu32($abef, $cdgh, _mm_shuffle_epi32::<0x0e>(wk));
        };
    }

    macro_rules! msg2 {
        ($m0:ident, $m2:ident, $m3:ident) => {
            $m0 = _mm_add_epi32($m0, _mm_alignr_epi8::<4>($m3, $m2));
            $m0 = _mm_sha256msg2_epu32($m0, $m3);
        };
    }

    macro_rules! rounds4_scheduled {
        ($abef:ident, $cdgh:ident, $m0:ident, $m1:ident, $m3:ident, $i:expr) => {
            let wk = _mm_add_epi32($m0, k($i));
            $cdgh = _mm_sha256rnds2_epu32($cdgh, $abef, wk);
            msg2!($m1, $m3, $m0);
            $abef = _mm_sha256rnds2_epu32($abef, $cdgh, _mm_shuffle_epi32::<0x0e>(wk));
            $m3 = _mm_sha256msg1_epu32($m3, $m0);
        };
    }

    macro_rules! rounds4_completing {
        ($abef:ident, $cdgh:ident, $m0:ident, $m1:ident, $m3:ident, $i:expr) => {
            let wk = _mm_add_epi32($m0, k($i));
            $cdgh = _mm_sha256rnds2_epu32($cdgh, $abef, wk);
            msg2!($m1, $m3, $m0);
            $abef = _mm_sha256rnds2_epu32($abef, $cdgh, _mm_shuffle_epi32::<0x0e>(wk));
        };
    }

    #[inline(never)]
    #[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
    pub(super) fn blocks(state: &mut [u32; 8], data: &[u8]) {
        let cdab = _mm_shuffle_epi32::<0xb1>(u32x4(state[0], state[1], state[2], state[3]));
        let efgh = _mm_shuffle_epi32::<0x1b>(u32x4(state[4], state[5], state[6], state[7]));
        let mut abef = _mm_alignr_epi8::<8>(cdab, efgh);
        let mut cdgh = _mm_blend_epi16::<0xf0>(efgh, cdab);
        for block in data.as_chunks::<SHA256_BLOCK_LEN>().0 {
            let (abef0, cdgh0) = (abef, cdgh);
            let mut m0 = words(block, 0);
            let mut m1 = words(block, 1);
            let mut m2 = words(block, 2);
            let mut m3 = words(block, 3);
            rounds4!(abef, cdgh, m0, 0);
            rounds4!(abef, cdgh, m1, 1);
            m0 = _mm_sha256msg1_epu32(m0, m1);
            rounds4!(abef, cdgh, m2, 2);
            m1 = _mm_sha256msg1_epu32(m1, m2);
            rounds4_scheduled!(abef, cdgh, m3, m0, m2, 3);
            let mut i = 4;
            // Bound: `i` grows by 4 each iteration, up to 12.
            while i < 12 {
                rounds4_scheduled!(abef, cdgh, m0, m1, m3, i);
                rounds4_scheduled!(abef, cdgh, m1, m2, m0, i + 1);
                rounds4_scheduled!(abef, cdgh, m2, m3, m1, i + 2);
                rounds4_scheduled!(abef, cdgh, m3, m0, m2, i + 3);
                i += 4;
            }
            rounds4_scheduled!(abef, cdgh, m0, m1, m3, 12);
            rounds4_completing!(abef, cdgh, m1, m2, m0, 13);
            rounds4_completing!(abef, cdgh, m2, m3, m1, 14);
            rounds4!(abef, cdgh, m3, 15);
            abef = _mm_add_epi32(abef, abef0);
            cdgh = _mm_add_epi32(cdgh, cdgh0);
        }
        let feba = _mm_shuffle_epi32::<0x1b>(abef);
        let dchg = _mm_shuffle_epi32::<0xb1>(cdgh);
        let dcba = _mm_blend_epi16::<0xf0>(feba, dchg);
        let hgfe = _mm_alignr_epi8::<8>(dchg, feba);
        state[0] = _mm_extract_epi32::<0>(dcba).cast_unsigned();
        state[1] = _mm_extract_epi32::<1>(dcba).cast_unsigned();
        state[2] = _mm_extract_epi32::<2>(dcba).cast_unsigned();
        state[3] = _mm_extract_epi32::<3>(dcba).cast_unsigned();
        state[4] = _mm_extract_epi32::<0>(hgfe).cast_unsigned();
        state[5] = _mm_extract_epi32::<1>(hgfe).cast_unsigned();
        state[6] = _mm_extract_epi32::<2>(hgfe).cast_unsigned();
        state[7] = _mm_extract_epi32::<3>(hgfe).cast_unsigned();
    }
}
