use core::arch::wasm32::{
    u64x2, u64x2_extract_lane, u64x2_shl, u64x2_shr, u64x2_splat, v128, v128_andnot, v128_or,
    v128_xor,
};

use crate::permutation::{KECCAK_F1600_ROUNDS, LANES, RC, State};

macro_rules! rol {
    ($x:expr, $r:literal) => {{
        let x = $x;
        v128_or(u64x2_shl(x, $r), u64x2_shr(x, 64 - $r))
    }};
}
macro_rules! xor5 {
    ($a:expr, $b:expr, $c:expr, $d:expr, $e:expr) => {
        v128_xor(v128_xor(v128_xor($a, $b), v128_xor($c, $d)), $e)
    };
}
macro_rules! rax {
    ($a:expr, $b:expr) => {
        v128_xor($a, rol!($b, 1))
    };
}
macro_rules! xor_rol {
    ($a:expr, $d:expr, 0) => {
        v128_xor($a, $d)
    };
    ($a:expr, $d:expr, $r:literal) => {
        rol!(v128_xor($a, $d), $r)
    };
}
macro_rules! chi {
    ($a:expr, $b:expr, $c:expr) => {
        v128_xor($a, v128_andnot($c, $b))
    };
}
macro_rules! xor_rc {
    ($a:expr, $rc:expr) => {
        v128_xor($a, u64x2_splat($rc))
    };
}

#[target_feature(enable = "simd128")]
pub(crate) fn keccak_f1600_x2(a: &mut State, b: &mut State) {
    let mut s = load(a, b);
    rounds(&mut s);
    store(&s, a, b);
}

#[target_feature(enable = "simd128")]
pub(crate) fn keccak_f1600_x4(states: &mut [State; 4]) {
    let mut s = load(&states[0], &states[1]);
    rounds(&mut s);
    store_at(&s, states, 0);
    let mut s = load(&states[2], &states[3]);
    rounds(&mut s);
    store_at(&s, states, 2);
}

#[inline]
#[target_feature(enable = "simd128")]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `wasm32.load_ok` proves every index in range"
)]
fn load(a: &State, b: &State) -> [v128; LANES] {
    let mut s: [v128; LANES] = [u64x2_splat(0); LANES];
    let mut i = 0;
    // Bound: the 25 lanes.
    while i < LANES {
        s[i] = u64x2(a[i], b[i]);
        i += 1;
    }
    s
}

#[inline]
#[target_feature(enable = "simd128")]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `wasm32.store_ok` proves every index in range"
)]
fn store(s: &[v128; LANES], a: &mut State, b: &mut State) {
    let mut i = 0;
    // Bound: the 25 lanes.
    while i < LANES {
        a[i] = u64x2_extract_lane::<0>(s[i]);
        b[i] = u64x2_extract_lane::<1>(s[i]);
        i += 1;
    }
}

#[inline]
#[target_feature(enable = "simd128")]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `wasm32.store_at_ok` proves every index in range for the pairs from 0 and 2, as at both calls"
)]
fn store_at(s: &[v128; LANES], states: &mut [State; 4], first: usize) {
    let mut i = 0;
    // Bound: the 25 lanes.
    while i < LANES {
        states[first][i] = u64x2_extract_lane::<0>(s[i]);
        states[first + 1][i] = u64x2_extract_lane::<1>(s[i]);
        i += 1;
    }
}

#[inline]
#[target_feature(enable = "simd128")]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `wasm32.rounds_both` proves every index in range"
)]
fn rounds(s: &mut [v128; LANES]) {
    let mut index = 0;
    // Bound: the 24 rounds of Keccak-f[1600].
    while index < KECCAK_F1600_ROUNDS {
        round(s, RC[index]);
        index += 1;
    }
}

#[inline(always)]
#[expect(clippy::inline_always, reason = "the round is the loop's body")]
fn round(s: &mut [v128; LANES], rc: u64) {
    let b = theta_rho_pi(s);
    chi_iota(s, &b, rc);
}

#[inline(always)]
#[expect(clippy::inline_always, reason = "part of the loop's body")]
fn theta_rho_pi(s: &[v128; LANES]) -> [v128; LANES] {
    keccak_theta_rho_pi!(s)
}

#[inline(always)]
#[expect(clippy::inline_always, reason = "part of the loop's body")]
fn chi_iota(s: &mut [v128; LANES], b: &[v128; LANES], rc: u64) {
    keccak_chi_iota!(s, b, rc);
}
