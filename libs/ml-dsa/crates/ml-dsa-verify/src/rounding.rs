use crate::params::{Gamma2, N, Q};

#[inline]
pub(crate) const fn decompose(gamma2: Gamma2, r: i32) -> (i32, i32) {
    let mut r1 = (r + 127) >> 7;
    match gamma2 {
        Gamma2::QMinusOneOver32 => {
            r1 = (r1 * 1025 + (1 << 21)) >> 22;
            r1 &= 15;
        }
        Gamma2::QMinusOneOver88 => {
            r1 = (r1 * 11275 + (1 << 23)) >> 24;
            r1 ^= ((43 - r1) >> 31) & r1;
        }
    }
    let mut r0 = r - r1 * 2 * gamma2.value();
    r0 -= (((Q - 1) / 2 - r0) >> 31) & Q;
    (r1, r0)
}

#[inline]
pub(crate) const fn high_bits(gamma2: Gamma2, r: i32) -> i32 {
    decompose(gamma2, r).0
}

#[inline]
pub(crate) const fn use_hint_one(gamma2: Gamma2, r: i32) -> i32 {
    let (r1, r0) = decompose(gamma2, r);
    let m = gamma2.high_bits_count();
    if r0 > 0 {
        if r1 == m - 1 { 0 } else { r1 + 1 }
    } else if r1 == 0 {
        m - 1
    } else {
        r1 - 1
    }
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `use_hint_row_spec` proves every index in range"
)]
pub(crate) fn use_hint_row(gamma2: Gamma2, positions: &[u8], w: &mut [i32; N]) {
    let mut next = 0;
    let mut j = 0;
    // Bound: `j` rises by one to N.
    while j < N {
        if next < positions.len() && usize::from(positions[next]) == j {
            w[j] = use_hint_one(gamma2, w[j]);
            next += 1;
        } else {
            w[j] = high_bits(gamma2, w[j]);
        }
        j += 1;
    }
    assert!(
        next == positions.len(),
        "HintBitUnpack's positions strictly increase within a row"
    );
}
