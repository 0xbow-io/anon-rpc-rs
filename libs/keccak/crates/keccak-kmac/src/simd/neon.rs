use core::arch::aarch64::{
    uint64x2_t, vcombine_u64, vcreate_u64, vdupq_n_u64, vgetq_lane_u64, vsetq_lane_u64, vzip1q_u64,
    vzip2q_u64,
};

use crate::permutation::{KECCAK_F1600_ROUNDS, LANES, RC, State};

#[inline]
pub(crate) fn sha3_available() -> bool {
    #[cfg(target_feature = "sha3")]
    {
        true
    }
    #[cfg(all(not(target_feature = "sha3"), feature = "std"))]
    {
        std::arch::is_aarch64_feature_detected!("sha3")
    }
    #[cfg(all(not(target_feature = "sha3"), not(feature = "std")))]
    {
        false
    }
}

#[inline]
#[expect(
    unsafe_code,
    reason = "a #[target_feature] function needs an unsafe call from code without the attribute"
)]
pub(crate) fn keccak_f1600_sha3(state: &mut State) {
    assert!(sha3_available(), "the CPU has FEAT_SHA3");
    // SAFETY: `sha3_available` holds, so the CPU has `sha3`; `neon` is in the build (the `cfg`
    // on `mod neon`). `x1` takes a plain reference and reads no memory through pointers.
    unsafe { round::x1(state) };
}

#[inline]
#[expect(
    unsafe_code,
    reason = "a #[target_feature] function needs an unsafe call from code without the attribute"
)]
pub(crate) fn keccak_f1600_x2_sha3(a: &mut State, b: &mut State) {
    assert!(sha3_available(), "the CPU has FEAT_SHA3");
    // SAFETY: as in `keccak_f1600_sha3`.
    unsafe { round::x2(a, b) };
}

#[inline]
#[expect(
    unsafe_code,
    reason = "a #[target_feature] function needs an unsafe call from code without the attribute"
)]
pub(crate) fn keccak_f1600_x4_sha3(states: &mut [State; 4]) {
    assert!(sha3_available(), "the CPU has FEAT_SHA3");
    // SAFETY: as in `keccak_f1600_sha3`.
    unsafe { round::x4(states) };
}

#[inline]
#[expect(
    unsafe_code,
    reason = "a #[target_feature] function needs an unsafe call from code without the attribute"
)]
pub(crate) fn keccak_f1600_lanes_0_to_3_sha3(state: &State) -> [u64; 4] {
    assert!(sha3_available(), "the CPU has FEAT_SHA3");
    // SAFETY: as in `keccak_f1600_sha3`.
    unsafe { round::lanes_0_to_3(state) }
}

#[inline]
#[expect(
    unsafe_code,
    reason = "a #[target_feature] function needs an unsafe call from code without the attribute"
)]
pub(crate) fn keccak_f1600_x4_hybrid(states: &mut [State; 4]) {
    // SAFETY: `neon` is in the build (the `cfg` on `mod neon`).
    unsafe { plain::x4(states) };
}

#[cfg_attr(
    not(keccak_x2 = "hybrid"),
    expect(dead_code, reason = "selected by `--cfg keccak_x2=\"hybrid\"`")
)]
#[inline]
#[expect(
    unsafe_code,
    reason = "a #[target_feature] function needs an unsafe call from code without the attribute"
)]
pub(crate) fn keccak_f1600_x2_hybrid(a: &mut State, b: &mut State) {
    // SAFETY: `neon` is in the build (the `cfg` on `mod neon`).
    unsafe { plain::x2(a, b) };
}

#[inline]
#[target_feature(enable = "neon")]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `Neon.load_ok` proves every index in range"
)]
fn load(a: &State, b: &State) -> [uint64x2_t; LANES] {
    let mut s = [vdupq_n_u64(0); LANES];
    let mut i = 0;
    // Bound: the 25 lanes, two per iteration.
    while i + 1 < LANES {
        let pa = vcombine_u64(vcreate_u64(a[i]), vcreate_u64(a[i + 1]));
        let pb = vcombine_u64(vcreate_u64(b[i]), vcreate_u64(b[i + 1]));
        s[i] = vzip1q_u64(pa, pb);
        s[i + 1] = vzip2q_u64(pa, pb);
        i += 2;
    }
    s[LANES - 1] = vsetq_lane_u64::<1>(b[LANES - 1], vdupq_n_u64(a[LANES - 1]));
    s
}

#[inline]
#[target_feature(enable = "neon")]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `Neon.store_ok` proves every index in range"
)]
fn store(s: &[uint64x2_t; LANES], a: &mut State, b: &mut State) {
    let mut i = 0;
    // Bound: the 25 lanes.
    while i < LANES {
        a[i] = vgetq_lane_u64::<0>(s[i]);
        b[i] = vgetq_lane_u64::<1>(s[i]);
        i += 1;
    }
}

#[inline]
#[target_feature(enable = "neon")]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `Neon.store_at_ok` proves every index in range for the pairs from 0 and 2, as at both calls"
)]
fn store_at(s: &[uint64x2_t; LANES], states: &mut [State; 4], first: usize) {
    let mut i = 0;
    // Bound: the 25 lanes.
    while i < LANES {
        states[first][i] = vgetq_lane_u64::<0>(s[i]);
        states[first + 1][i] = vgetq_lane_u64::<1>(s[i]);
        i += 1;
    }
}

#[cfg(not(keccak_neon_round = "xar"))]
use sha3 as round;
#[cfg(keccak_neon_round = "xar")]
use xar as round;

macro_rules! xor_rc {
    ($a:expr, $rc:expr) => {
        veorq_u64($a, vdupq_n_u64($rc))
    };
}

macro_rules! rounds {
    ($s:ident) => {
        let mut index = 0;
        // Bound: the 24 rounds of Keccak-f[1600], twelve per iteration.
        while index < KECCAK_F1600_ROUNDS {
            round(&mut $s, RC[index]);
            round(&mut $s, RC[index + 1]);
            round(&mut $s, RC[index + 2]);
            round(&mut $s, RC[index + 3]);
            round(&mut $s, RC[index + 4]);
            round(&mut $s, RC[index + 5]);
            round(&mut $s, RC[index + 6]);
            round(&mut $s, RC[index + 7]);
            round(&mut $s, RC[index + 8]);
            round(&mut $s, RC[index + 9]);
            round(&mut $s, RC[index + 10]);
            round(&mut $s, RC[index + 11]);
            index += 12;
        }
    };
}

#[cfg_attr(
    keccak_neon_round = "xar",
    expect(dead_code, reason = "the round `--cfg` didn't pick")
)]
mod sha3 {
    use core::arch::aarch64::{
        uint64x2_t, vbcaxq_u64, vdupq_n_u64, veor3q_u64, veorq_u64, vgetq_lane_u64, vrax1q_u64,
        vsetq_lane_u64, vxarq_u64,
    };

    use super::{KECCAK_F1600_ROUNDS, LANES, RC, State, load, store, store_at};

    macro_rules! xor5 {
        ($a:expr, $b:expr, $c:expr, $d:expr, $e:expr) => {
            veor3q_u64(veor3q_u64($a, $b, $c), $d, $e)
        };
    }
    macro_rules! rax {
        ($a:expr, $b:expr) => {
            vrax1q_u64($a, $b)
        };
    }
    macro_rules! xor_rol {
        ($a:expr, $d:expr, 0) => {
            veorq_u64($a, $d)
        };
        ($a:expr, $d:expr, $r:literal) => {
            vxarq_u64::<{ 64 - $r }>($a, $d)
        };
    }
    macro_rules! chi {
        ($a:expr, $b:expr, $c:expr) => {
            vbcaxq_u64($a, $c, $b)
        };
    }

    #[inline(never)]
    #[target_feature(enable = "neon,sha3")]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `Neon.x1_eq` and `Spec.portable_spec` prove every index in range"
    )]
    pub(super) fn x1(state: &mut State) {
        let mut s = [vdupq_n_u64(0); LANES];
        let mut i = 0;
        // Bound: the 25 lanes.
        while i < LANES {
            s[i] = vsetq_lane_u64::<0>(state[i], vdupq_n_u64(0));
            i += 1;
        }
        rounds!(s);
        let mut i = 0;
        // Bound: the 25 lanes.
        while i < LANES {
            state[i] = vgetq_lane_u64::<0>(s[i]);
            i += 1;
        }
    }

    #[target_feature(enable = "neon,sha3")]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `Neon.neon_lanes_0_to_3_eq` and `Spec.portable_spec` prove every index in range"
    )]
    pub(super) fn lanes_0_to_3(state: &State) -> [u64; 4] {
        let mut s = [vdupq_n_u64(0); LANES];
        let mut i = 0;
        // Bound: the 25 lanes.
        while i < LANES {
            s[i] = vsetq_lane_u64::<0>(state[i], vdupq_n_u64(0));
            i += 1;
        }
        round(&mut s, RC[0]);
        let mut index = 1;
        // Bound: rounds 1 to 22, eleven per iteration.
        while index < KECCAK_F1600_ROUNDS - 1 {
            round(&mut s, RC[index]);
            round(&mut s, RC[index + 1]);
            round(&mut s, RC[index + 2]);
            round(&mut s, RC[index + 3]);
            round(&mut s, RC[index + 4]);
            round(&mut s, RC[index + 5]);
            round(&mut s, RC[index + 6]);
            round(&mut s, RC[index + 7]);
            round(&mut s, RC[index + 8]);
            round(&mut s, RC[index + 9]);
            round(&mut s, RC[index + 10]);
            index += 11;
        }
        round_lanes_0_to_3(&mut s, RC[KECCAK_F1600_ROUNDS - 1]);
        [
            vgetq_lane_u64::<0>(s[0]),
            vgetq_lane_u64::<0>(s[1]),
            vgetq_lane_u64::<0>(s[2]),
            vgetq_lane_u64::<0>(s[3]),
        ]
    }

    #[inline(always)]
    #[expect(
        clippy::inline_always,
        reason = "the round is the unrolled loop's body"
    )]
    fn round(s: &mut [uint64x2_t; LANES], rc: u64) {
        let b = theta_rho_pi(s);
        chi_iota(s, &b, rc);
    }

    #[inline(always)]
    #[expect(clippy::inline_always, reason = "part of the unrolled loop's body")]
    #[expect(
        unsafe_code,
        reason = "SHA-3 intrinsics in a function without `#[target_feature]`"
    )]
    fn theta_rho_pi(s: &[uint64x2_t; LANES]) -> [uint64x2_t; LANES] {
        // SAFETY: only this module's permutations call it, through `round`, and each enables
        // `neon` and `sha3`.
        unsafe { keccak_theta_rho_pi!(s) }
    }

    #[inline(always)]
    #[expect(clippy::inline_always, reason = "part of the unrolled loop's body")]
    #[expect(
        unsafe_code,
        reason = "SHA-3 intrinsics in a function without `#[target_feature]`"
    )]
    fn chi_iota(s: &mut [uint64x2_t; LANES], b: &[uint64x2_t; LANES], rc: u64) {
        // SAFETY: as in `theta_rho_pi`.
        unsafe {
            keccak_chi_iota!(s, b, rc);
        }
    }

    #[inline(always)]
    #[expect(
        clippy::inline_always,
        reason = "the round is the unrolled loop's body"
    )]
    #[expect(
        unsafe_code,
        reason = "SHA-3 intrinsics in a function without `#[target_feature]`"
    )]
    fn round_lanes_0_to_3(s: &mut [uint64x2_t; LANES], rc: u64) {
        // SAFETY: as in `theta_rho_pi`.
        unsafe {
            keccak_round_lanes_0_to_3!(s, rc);
        }
    }

    #[inline(never)]
    #[target_feature(enable = "neon,sha3")]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `Neon.x2_eq` and `Spec.portable_spec` prove every index in range"
    )]
    pub(super) fn x2(a: &mut State, b: &mut State) {
        let mut s = load(a, b);
        rounds!(s);
        store(&s, a, b);
    }

    #[inline(never)]
    #[target_feature(enable = "neon,sha3")]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `Neon.x4_eq` proves every index in range"
    )]
    pub(super) fn x4(states: &mut [State; 4]) {
        let mut s = load(&states[0], &states[1]);
        rounds!(s);
        store_at(&s, states, 0);
        let mut s = load(&states[2], &states[3]);
        rounds!(s);
        store_at(&s, states, 2);
    }
}

#[cfg_attr(
    not(keccak_neon_round = "xar"),
    expect(dead_code, reason = "the round `--cfg` didn't pick")
)]
mod xar {
    use core::arch::aarch64::{
        uint64x2_t, vbicq_u64, vdupq_n_u64, veorq_u64, vgetq_lane_u64, vsetq_lane_u64, vshlq_n_u64,
        vsriq_n_u64,
    };
    use core::arch::asm;

    use super::{KECCAK_F1600_ROUNDS, LANES, RC, State, load, store, store_at};

    #[inline]
    #[target_feature(enable = "neon")]
    #[expect(unsafe_code, reason = "XAR in a function that doesn't enable `sha3`")]
    fn xar<const R: u32>(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
        let out: uint64x2_t;
        // SAFETY: the safe entry points assert `sha3_available`, so the CPU decodes XAR. The
        // block reads and writes vector registers only.
        unsafe {
            asm!(
                ".arch_extension sha3",
                "xar {out:v}.2d, {a:v}.2d, {b:v}.2d, #{r}",
                out = lateout(vreg) out,
                a = in(vreg) a,
                b = in(vreg) b,
                r = const R,
                options(pure, nomem, nostack, preserves_flags),
            );
        }
        out
    }

    macro_rules! xor5 {
        ($a:expr, $b:expr, $c:expr, $d:expr, $e:expr) => {
            veorq_u64(veorq_u64(veorq_u64($a, $b), veorq_u64($c, $d)), $e)
        };
    }
    macro_rules! rax {
        ($a:expr, $b:expr) => {
            veorq_u64($a, vsriq_n_u64::<63>(vshlq_n_u64::<1>($b), $b))
        };
    }
    macro_rules! xor_rol {
        ($a:expr, $d:expr, 0) => {
            veorq_u64($a, $d)
        };
        ($a:expr, $d:expr, $r:literal) => {
            xar::<{ 64 - $r }>($a, $d)
        };
    }
    macro_rules! chi {
        ($a:expr, $b:expr, $c:expr) => {
            veorq_u64($a, vbicq_u64($c, $b))
        };
    }

    #[inline(always)]
    #[expect(
        clippy::inline_always,
        reason = "the round is the unrolled loop's body"
    )]
    fn round(s: &mut [uint64x2_t; LANES], rc: u64) {
        let b = theta_rho_pi(s);
        chi_iota(s, &b, rc);
    }

    #[inline(always)]
    #[expect(clippy::inline_always, reason = "part of the unrolled loop's body")]
    #[expect(
        unsafe_code,
        reason = "NEON intrinsics and `xar` in a function without `#[target_feature]`"
    )]
    fn theta_rho_pi(s: &[uint64x2_t; LANES]) -> [uint64x2_t; LANES] {
        // SAFETY: only this module's permutations call it, through `round`, and each enables
        // `neon`; their callers assert `sha3_available`, as `xar` needs.
        unsafe { keccak_theta_rho_pi!(s) }
    }

    #[inline(always)]
    #[expect(clippy::inline_always, reason = "part of the unrolled loop's body")]
    #[expect(
        unsafe_code,
        reason = "NEON intrinsics in a function without `#[target_feature]`"
    )]
    fn chi_iota(s: &mut [uint64x2_t; LANES], b: &[uint64x2_t; LANES], rc: u64) {
        // SAFETY: as in `theta_rho_pi`.
        unsafe {
            keccak_chi_iota!(s, b, rc);
        }
    }

    #[inline(always)]
    #[expect(
        clippy::inline_always,
        reason = "the round is the unrolled loop's body"
    )]
    #[expect(
        unsafe_code,
        reason = "NEON intrinsics and `xar` in a function without `#[target_feature]`"
    )]
    fn round_lanes_0_to_3(s: &mut [uint64x2_t; LANES], rc: u64) {
        // SAFETY: as in `theta_rho_pi`.
        unsafe {
            keccak_round_lanes_0_to_3!(s, rc);
        }
    }

    #[inline(never)]
    #[target_feature(enable = "neon")]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `Neon.Xar.x1_eq` and `Spec.portable_spec` prove every index in range"
    )]
    pub(super) fn x1(state: &mut State) {
        let mut s = [vdupq_n_u64(0); LANES];
        let mut i = 0;
        // Bound: the 25 lanes.
        while i < LANES {
            s[i] = vsetq_lane_u64::<0>(state[i], vdupq_n_u64(0));
            i += 1;
        }
        rounds!(s);
        let mut i = 0;
        // Bound: the 25 lanes.
        while i < LANES {
            state[i] = vgetq_lane_u64::<0>(s[i]);
            i += 1;
        }
    }

    #[target_feature(enable = "neon")]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `Neon.Xar.neon_lanes_0_to_3_eq` and `Spec.portable_spec` prove every index in range"
    )]
    pub(super) fn lanes_0_to_3(state: &State) -> [u64; 4] {
        let mut s = [vdupq_n_u64(0); LANES];
        let mut i = 0;
        // Bound: the 25 lanes.
        while i < LANES {
            s[i] = vsetq_lane_u64::<0>(state[i], vdupq_n_u64(0));
            i += 1;
        }
        round(&mut s, RC[0]);
        let mut index = 1;
        // Bound: rounds 1 to 22, eleven per iteration.
        while index < KECCAK_F1600_ROUNDS - 1 {
            round(&mut s, RC[index]);
            round(&mut s, RC[index + 1]);
            round(&mut s, RC[index + 2]);
            round(&mut s, RC[index + 3]);
            round(&mut s, RC[index + 4]);
            round(&mut s, RC[index + 5]);
            round(&mut s, RC[index + 6]);
            round(&mut s, RC[index + 7]);
            round(&mut s, RC[index + 8]);
            round(&mut s, RC[index + 9]);
            round(&mut s, RC[index + 10]);
            index += 11;
        }
        round_lanes_0_to_3(&mut s, RC[KECCAK_F1600_ROUNDS - 1]);
        [
            vgetq_lane_u64::<0>(s[0]),
            vgetq_lane_u64::<0>(s[1]),
            vgetq_lane_u64::<0>(s[2]),
            vgetq_lane_u64::<0>(s[3]),
        ]
    }

    #[inline(never)]
    #[target_feature(enable = "neon")]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `Neon.Xar.x2_eq` and `Spec.portable_spec` prove every index in range"
    )]
    pub(super) fn x2(a: &mut State, b: &mut State) {
        let mut s = load(a, b);
        rounds!(s);
        store(&s, a, b);
    }

    #[inline(never)]
    #[target_feature(enable = "neon")]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `Neon.Xar.x4_eq` proves every index in range"
    )]
    pub(super) fn x4(states: &mut [State; 4]) {
        let mut s = load(&states[0], &states[1]);
        rounds!(s);
        store_at(&s, states, 0);
        let mut s = load(&states[2], &states[3]);
        rounds!(s);
        store_at(&s, states, 2);
    }
}

mod plain {
    use core::arch::aarch64::{
        uint64x2_t, vbicq_u64, vdupq_n_u64, veorq_u64, vshlq_n_u64, vsriq_n_u64,
    };

    use super::{KECCAK_F1600_ROUNDS, LANES, RC, State, load, store, store_at};
    use crate::scalar;

    macro_rules! rol {
        ($a:expr, $r:literal) => {{
            let t = $a;
            vsriq_n_u64::<{ 64 - $r }>(vshlq_n_u64::<$r>(t), t)
        }};
    }
    macro_rules! xor5 {
        ($a:expr, $b:expr, $c:expr, $d:expr, $e:expr) => {
            veorq_u64(veorq_u64(veorq_u64($a, $b), veorq_u64($c, $d)), $e)
        };
    }
    macro_rules! rax {
        ($a:expr, $b:expr) => {
            veorq_u64($a, rol!($b, 1))
        };
    }
    macro_rules! xor_rol {
        ($a:expr, $d:expr, 0) => {
            veorq_u64($a, $d)
        };
        ($a:expr, $d:expr, $r:literal) => {
            rol!(veorq_u64($a, $d), $r)
        };
    }
    macro_rules! chi {
        ($a:expr, $b:expr, $c:expr) => {
            veorq_u64($a, vbicq_u64($c, $b))
        };
    }

    #[inline(always)]
    #[expect(
        clippy::inline_always,
        reason = "the round is the interleaved loop's body"
    )]
    fn round(s: &mut [uint64x2_t; LANES], rc: u64) {
        let b = theta_rho_pi(s);
        chi_iota(s, &b, rc);
    }

    #[inline(always)]
    #[expect(clippy::inline_always, reason = "part of the interleaved loop's body")]
    #[expect(
        unsafe_code,
        reason = "NEON intrinsics in a function without `#[target_feature]`"
    )]
    fn theta_rho_pi(s: &[uint64x2_t; LANES]) -> [uint64x2_t; LANES] {
        // SAFETY: only `x4` and `x2` call it, through `round`, and both enable `neon`.
        unsafe { keccak_theta_rho_pi!(s) }
    }

    #[inline(always)]
    #[expect(clippy::inline_always, reason = "part of the interleaved loop's body")]
    #[expect(
        unsafe_code,
        reason = "NEON intrinsics in a function without `#[target_feature]`"
    )]
    fn chi_iota(s: &mut [uint64x2_t; LANES], b: &[uint64x2_t; LANES], rc: u64) {
        // SAFETY: as in `theta_rho_pi`.
        unsafe {
            keccak_chi_iota!(s, b, rc);
        }
    }

    #[inline(never)]
    #[target_feature(enable = "neon")]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `Neon.x4_hybrid_eq` proves every index in range"
    )]
    pub(super) fn x4(states: &mut [State; 4]) {
        let mut v = load(&states[0], &states[1]);
        let mut index = 0;
        // Bound: the 24 rounds of Keccak-f[1600].
        while index < KECCAK_F1600_ROUNDS {
            rounds_x4(&mut v, states, RC[index]);
            index += 1;
        }
        store_at(&v, states, 0);
    }

    #[inline(always)]
    #[expect(clippy::inline_always, reason = "the interleaved loop's body")]
    fn rounds_x4(v: &mut [uint64x2_t; LANES], states: &mut [State; 4], rc: u64) {
        round(v, rc);
        scalar::round(&mut states[2], rc);
        scalar::round(&mut states[3], rc);
    }

    #[cfg_attr(
        not(keccak_x2 = "hybrid"),
        expect(dead_code, reason = "selected by `--cfg keccak_x2=\"hybrid\"`")
    )]
    #[inline(never)]
    #[target_feature(enable = "neon")]
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `Neon.x2_hybrid_eq` and `Spec.portable_spec` prove every index in range"
    )]
    pub(super) fn x2(a: &mut State, b: &mut State) {
        let mut unused = [0; LANES];
        let mut s = load(a, &unused);
        let mut index = 0;
        // Bound: the 24 rounds of Keccak-f[1600].
        while index < KECCAK_F1600_ROUNDS {
            round(&mut s, RC[index]);
            scalar::round(b, RC[index]);
            index += 1;
        }
        store(&s, a, &mut unused);
    }
}
