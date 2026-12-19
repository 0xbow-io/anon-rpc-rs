#![expect(unsafe_code, reason = "calls into target-feature functions")]

use core::arch::x86_64::{_mm_clmulepi64_si128, _mm_set_epi64x};

use super::soft::halves;
use crate::sse::to_u128;

pub(super) fn available() -> bool {
    #[cfg(target_feature = "pclmulqdq")]
    {
        true
    }
    #[cfg(all(not(target_feature = "pclmulqdq"), feature = "std"))]
    {
        std::arch::is_x86_feature_detected!("pclmulqdq")
    }
    #[cfg(all(not(target_feature = "pclmulqdq"), not(feature = "std")))]
    {
        false
    }
}

#[inline]
pub(super) fn clmul(x: u128, h: u128) -> (u128, u128) {
    assert!(
        available(),
        "the PCLMULQDQ backend runs only where the CPU has the instruction"
    );
    // SAFETY: `available` found `PCLMULQDQ`, the only feature `clmul_pclmul` enables.
    unsafe { clmul_pclmul(x, h) }
}

#[expect(
    clippy::cast_possible_wrap,
    reason = "the intrinsic takes the halves' bits as i64"
)]
#[target_feature(enable = "pclmulqdq")]
fn clmul_pclmul(x: u128, h: u128) -> (u128, u128) {
    let (x1, x0) = halves(x);
    let (h1, h0) = halves(h);
    let xs = _mm_set_epi64x(x1 as i64, x0 as i64);
    let hs = _mm_set_epi64x(h1 as i64, h0 as i64);
    let x_sum = _mm_set_epi64x(0, (x1 ^ x0) as i64);
    let h_sum = _mm_set_epi64x(0, (h1 ^ h0) as i64);
    let high = to_u128(_mm_clmulepi64_si128(xs, hs, 0x11));
    let low = to_u128(_mm_clmulepi64_si128(xs, hs, 0x00));
    let middle = to_u128(_mm_clmulepi64_si128(x_sum, h_sum, 0x00)) ^ high ^ low;
    (high ^ (middle >> 64), low ^ (middle << 64))
}
