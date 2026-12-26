#![forbid(unsafe_code)]

pub const LANES: usize = 25;

pub const KECCAK_F1600_ROUNDS: usize = 24;

pub type State = [u64; LANES];

pub(crate) const RC: [u64; KECCAK_F1600_ROUNDS] = [
    0x0000_0000_0000_0001,
    0x0000_0000_0000_8082,
    0x8000_0000_0000_808a,
    0x8000_0000_8000_8000,
    0x0000_0000_0000_808b,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8009,
    0x0000_0000_0000_008a,
    0x0000_0000_0000_0088,
    0x0000_0000_8000_8009,
    0x0000_0000_8000_000a,
    0x0000_0000_8000_808b,
    0x8000_0000_0000_008b,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x0000_0000_0000_800a,
    0x8000_0000_8000_000a,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8008,
];

#[inline]
pub fn keccak_f1600(state: &mut State) {
    permute(state);
    crate::wipe::wipe_frames();
}

#[doc(hidden)]
#[inline]
pub fn keccak_f1600_unwiped(state: &mut State) {
    permute(state);
}

#[inline]
pub(crate) fn permute(state: &mut State) {
    #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
    if crate::simd::neon::sha3_available() {
        crate::simd::neon::keccak_f1600_sha3(state);
        return;
    }
    keccak_p1600(state, KECCAK_F1600_ROUNDS);
}

#[inline]
pub fn keccak_f1600_portable(state: &mut State) {
    keccak_p1600(state, KECCAK_F1600_ROUNDS);
    crate::wipe::wipe_frames();
}

#[inline(never)]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `Spec.keccak_p1600_spec` proves every index in range"
)]
pub fn keccak_p1600(state: &mut State, rounds: usize) {
    assert!(
        rounds <= KECCAK_F1600_ROUNDS,
        "Keccak-p[1600] takes at most 24 rounds"
    );
    let mut index = KECCAK_F1600_ROUNDS - rounds;
    // Bound: at most the 24 rounds of Keccak-f[1600], which the assertion above checks.
    while index < KECCAK_F1600_ROUNDS {
        round(state, RC[index]);
        index += 1;
    }
}

#[inline]
pub(crate) fn round(a: &mut State, rc: u64) {
    let d = theta_effect(a);
    let b = rho_pi(a, &d);
    chi_iota(a, &b, rc);
}

#[inline]
fn theta_effect(a: &State) -> [u64; 5] {
    let c0 = a[0] ^ a[5] ^ a[10] ^ a[15] ^ a[20];
    let c1 = a[1] ^ a[6] ^ a[11] ^ a[16] ^ a[21];
    let c2 = a[2] ^ a[7] ^ a[12] ^ a[17] ^ a[22];
    let c3 = a[3] ^ a[8] ^ a[13] ^ a[18] ^ a[23];
    let c4 = a[4] ^ a[9] ^ a[14] ^ a[19] ^ a[24];
    [
        c4 ^ c1.rotate_left(1),
        c0 ^ c2.rotate_left(1),
        c1 ^ c3.rotate_left(1),
        c2 ^ c4.rotate_left(1),
        c3 ^ c0.rotate_left(1),
    ]
}

#[inline]
fn rho_pi(a: &State, d: &[u64; 5]) -> State {
    [
        a[0] ^ d[0],
        (a[6] ^ d[1]).rotate_left(44),
        (a[12] ^ d[2]).rotate_left(43),
        (a[18] ^ d[3]).rotate_left(21),
        (a[24] ^ d[4]).rotate_left(14),
        (a[3] ^ d[3]).rotate_left(28),
        (a[9] ^ d[4]).rotate_left(20),
        (a[10] ^ d[0]).rotate_left(3),
        (a[16] ^ d[1]).rotate_left(45),
        (a[22] ^ d[2]).rotate_left(61),
        (a[1] ^ d[1]).rotate_left(1),
        (a[7] ^ d[2]).rotate_left(6),
        (a[13] ^ d[3]).rotate_left(25),
        (a[19] ^ d[4]).rotate_left(8),
        (a[20] ^ d[0]).rotate_left(18),
        (a[4] ^ d[4]).rotate_left(27),
        (a[5] ^ d[0]).rotate_left(36),
        (a[11] ^ d[1]).rotate_left(10),
        (a[17] ^ d[2]).rotate_left(15),
        (a[23] ^ d[3]).rotate_left(56),
        (a[2] ^ d[2]).rotate_left(62),
        (a[8] ^ d[3]).rotate_left(55),
        (a[14] ^ d[4]).rotate_left(39),
        (a[15] ^ d[0]).rotate_left(41),
        (a[21] ^ d[1]).rotate_left(2),
    ]
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `Spec.chi_spec` proves every index in range"
)]
fn chi_iota(a: &mut State, b: &State, rc: u64) {
    let mut row = 0;
    // Bound: the five rows of the state.
    while row < LANES {
        a[row] = b[row] ^ (!b[row + 1] & b[row + 2]);
        a[row + 1] = b[row + 1] ^ (!b[row + 2] & b[row + 3]);
        a[row + 2] = b[row + 2] ^ (!b[row + 3] & b[row + 4]);
        a[row + 3] = b[row + 3] ^ (!b[row + 4] & b[row]);
        a[row + 4] = b[row + 4] ^ (!b[row] & b[row + 1]);
        row += 5;
    }
    a[0] ^= rc;
}
