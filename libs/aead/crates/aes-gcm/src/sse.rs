use core::arch::x86_64::{__m128i, _mm_cvtsi128_si64, _mm_set_epi64x, _mm_unpackhi_epi64};

#[expect(
    clippy::cast_possible_truncation,
    reason = "each cast takes the bits of one half"
)]
#[inline]
#[target_feature(enable = "sse2")]
pub(crate) fn from_u128(value: u128) -> __m128i {
    _mm_set_epi64x((value >> 64) as i64, value as i64)
}

#[expect(
    clippy::cast_sign_loss,
    reason = "each cast takes the bits of one half"
)]
#[inline]
#[target_feature(enable = "sse2")]
pub(crate) fn to_u128(value: __m128i) -> u128 {
    let low = _mm_cvtsi128_si64(value) as u64;
    let high = _mm_cvtsi128_si64(_mm_unpackhi_epi64(value, value)) as u64;
    u128::from(high) << 64 | u128::from(low)
}
