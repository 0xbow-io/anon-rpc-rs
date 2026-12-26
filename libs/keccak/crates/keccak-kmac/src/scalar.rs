#![forbid(unsafe_code)]

use crate::permutation::{KECCAK_F1600_ROUNDS, RC, State};

macro_rules! xor5 {
    ($a:expr, $b:expr, $c:expr, $d:expr, $e:expr) => {
        $a ^ $b ^ $c ^ $d ^ $e
    };
}
macro_rules! rax {
    ($a:expr, $b:expr) => {
        $a ^ $b.rotate_left(1)
    };
}
macro_rules! xor_rol {
    ($a:expr, $d:expr, $r:literal) => {
        ($a ^ $d).rotate_left($r)
    };
}
macro_rules! chi {
    ($a:expr, $b:expr, $c:expr) => {
        $a ^ (!$b & $c)
    };
}
macro_rules! xor_rc {
    ($a:expr, $rc:expr) => {
        $a ^ $rc
    };
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `lanes_0_to_3_eq` and `Spec.portable_spec` prove every index in range"
)]
pub(crate) fn keccak_f1600_lanes_0_to_3(s: &mut State) -> [u64; 4] {
    round(s, RC[0]);
    let mut index = 1;
    // Bound: rounds 1 to 22, eleven per iteration.
    while index < KECCAK_F1600_ROUNDS - 1 {
        round(s, RC[index]);
        round(s, RC[index + 1]);
        round(s, RC[index + 2]);
        round(s, RC[index + 3]);
        round(s, RC[index + 4]);
        round(s, RC[index + 5]);
        round(s, RC[index + 6]);
        round(s, RC[index + 7]);
        round(s, RC[index + 8]);
        round(s, RC[index + 9]);
        round(s, RC[index + 10]);
        index += 11;
    }
    round_lanes_0_to_3(s, RC[KECCAK_F1600_ROUNDS - 1]);
    [s[0], s[1], s[2], s[3]]
}

#[inline(always)]
#[expect(
    clippy::inline_always,
    reason = "the round is the unrolled loop's body"
)]
fn round_lanes_0_to_3(s: &mut State, rc: u64) {
    keccak_round_lanes_0_to_3!(s, rc);
}

#[inline(always)]
#[expect(
    clippy::inline_always,
    reason = "with `#[inline]` the hybrid x4 retires about 170 more instructions"
)]
pub(crate) fn round(s: &mut State, rc: u64) {
    crate::permutation::round(s, rc);
}
