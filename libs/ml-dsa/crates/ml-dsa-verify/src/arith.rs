use crate::params::{N, Q};

const QINV: i32 = 58_728_449;

const _: () = assert!(QINV.wrapping_mul(Q) == 1);

pub(crate) const MONT: i32 = 4_193_792;

const _: () = assert!((1_i64 << 32) % Q as i64 == MONT as i64);

#[inline]
#[expect(
    clippy::cast_possible_truncation,
    reason = "Montgomery reduction keeps the low 32 bits of a, then the high 32 bits of the difference"
)]
pub(crate) const fn montgomery_reduce(a: i64) -> i32 {
    let t = (a as i32).wrapping_mul(QINV);
    ((a - t as i64 * Q as i64) >> 32) as i32
}

#[inline]
pub(crate) const fn mont_mul(a: i32, b: i32) -> i32 {
    montgomery_reduce(a as i64 * b as i64)
}

#[inline]
pub(crate) const fn reduce32(a: i32) -> i32 {
    let t = (a + (1 << 22)) >> 23;
    a - t * Q
}

#[inline]
pub(crate) const fn caddq(a: i32) -> i32 {
    a + ((a >> 31) & Q)
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `reduce_poly_spec` proves every index in range"
)]
pub(crate) fn reduce_poly(a: &mut [i32; N]) {
    let mut i = 0;
    // Bound: `i` rises by one to N.
    while i < N {
        a[i] = reduce32(a[i]);
        i += 1;
    }
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `caddq_poly_spec` proves every index in range"
)]
pub(crate) fn caddq_poly(a: &mut [i32; N]) {
    let mut i = 0;
    // Bound: `i` rises by one to N.
    while i < N {
        a[i] = caddq(a[i]);
        i += 1;
    }
}
