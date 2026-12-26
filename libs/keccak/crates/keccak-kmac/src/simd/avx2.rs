use core::arch::x86_64::{
    __m256i, _mm256_andnot_si256, _mm256_extract_epi64, _mm256_or_si256, _mm256_set_epi64x,
    _mm256_set1_epi64x, _mm256_slli_epi64, _mm256_srli_epi64, _mm256_xor_si256,
};

use crate::permutation::{KECCAK_F1600_ROUNDS, LANES, RC, State};

macro_rules! rol {
    ($x:expr, $r:literal) => {{
        let x = $x;
        _mm256_or_si256(
            _mm256_slli_epi64::<$r>(x),
            _mm256_srli_epi64::<{ 64 - $r }>(x),
        )
    }};
}
macro_rules! xor5 {
    ($a:expr, $b:expr, $c:expr, $d:expr, $e:expr) => {
        _mm256_xor_si256(
            _mm256_xor_si256(_mm256_xor_si256($a, $b), _mm256_xor_si256($c, $d)),
            $e,
        )
    };
}
macro_rules! rax {
    ($a:expr, $b:expr) => {
        _mm256_xor_si256($a, rol!($b, 1))
    };
}
macro_rules! xor_rol {
    ($a:expr, $d:expr, 0) => {
        _mm256_xor_si256($a, $d)
    };
    ($a:expr, $d:expr, $r:literal) => {
        rol!(_mm256_xor_si256($a, $d), $r)
    };
}
macro_rules! chi {
    ($a:expr, $b:expr, $c:expr) => {
        _mm256_xor_si256($a, _mm256_andnot_si256($b, $c))
    };
}
macro_rules! xor_rc {
    ($a:expr, $rc:expr) => {
        _mm256_xor_si256($a, _mm256_set1_epi64x($rc.cast_signed()))
    };
}

#[inline]
pub(crate) fn available() -> bool {
    #[cfg(target_feature = "avx2")]
    {
        true
    }
    #[cfg(all(not(target_feature = "avx2"), feature = "std"))]
    {
        std::arch::is_x86_feature_detected!("avx2")
    }
    #[cfg(all(not(target_feature = "avx2"), not(feature = "std")))]
    {
        false
    }
}

#[inline]
#[expect(
    unsafe_code,
    reason = "a #[target_feature] function needs an unsafe call from code without the attribute"
)]
pub(crate) fn keccak_f1600_x4(states: &mut [State; 4]) {
    assert!(available(), "the CPU has AVX2");
    // SAFETY: `available` holds, so the CPU has AVX2. `permute_x4` takes a plain reference.
    unsafe { permute_x4(states) };
}

#[inline(never)]
#[target_feature(enable = "avx2")]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `x86.avx2_eq` proves every index in range"
)]
fn permute_x4(states: &mut [State; 4]) {
    let mut s: [__m256i; LANES] = [_mm256_set1_epi64x(0); LANES];
    let mut i = 0;
    // Bound: the 25 lanes.
    while i < LANES {
        s[i] = _mm256_set_epi64x(
            states[3][i].cast_signed(),
            states[2][i].cast_signed(),
            states[1][i].cast_signed(),
            states[0][i].cast_signed(),
        );
        i += 1;
    }
    let mut index = 0;
    // Bound: the 24 rounds of Keccak-f[1600].
    while index < KECCAK_F1600_ROUNDS {
        round(&mut s, RC[index]);
        index += 1;
    }
    let mut i = 0;
    // Bound: the 25 lanes.
    while i < LANES {
        states[0][i] = _mm256_extract_epi64::<0>(s[i]).cast_unsigned();
        states[1][i] = _mm256_extract_epi64::<1>(s[i]).cast_unsigned();
        states[2][i] = _mm256_extract_epi64::<2>(s[i]).cast_unsigned();
        states[3][i] = _mm256_extract_epi64::<3>(s[i]).cast_unsigned();
        i += 1;
    }
}

#[inline(always)]
#[expect(clippy::inline_always, reason = "the round is the loop's body")]
fn round(s: &mut [__m256i; LANES], rc: u64) {
    let b = theta_rho_pi(s);
    chi_iota(s, &b, rc);
}

#[inline(always)]
#[expect(clippy::inline_always, reason = "part of the loop's body")]
#[expect(
    unsafe_code,
    reason = "AVX2 intrinsics in a function without `#[target_feature]`"
)]
fn theta_rho_pi(s: &[__m256i; LANES]) -> [__m256i; LANES] {
    // SAFETY: only `permute_x4` calls it, through `round`, and it enables `avx2`.
    unsafe { keccak_theta_rho_pi!(s) }
}

#[inline(always)]
#[expect(clippy::inline_always, reason = "part of the loop's body")]
#[expect(
    unsafe_code,
    reason = "AVX2 intrinsics in a function without `#[target_feature]`"
)]
fn chi_iota(s: &mut [__m256i; LANES], b: &[__m256i; LANES], rc: u64) {
    // SAFETY: as in `theta_rho_pi`.
    unsafe {
        keccak_chi_iota!(s, b, rc);
    }
}
