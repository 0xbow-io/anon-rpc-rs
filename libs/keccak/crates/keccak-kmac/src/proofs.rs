use crate::permutation::State;

#[kani::proof]
#[kani::unwind(26)]
fn wipe_zeroes_every_lane() {
    let mut lanes: State = kani::any();
    crate::wipe::wipe(&mut lanes);
    assert!(lanes.iter().all(|&lane| lane == 0));
}

#[kani::proof]
#[kani::unwind(5)]
fn wipe_digest_zeroes_every_lane() {
    let mut lanes: [u64; 4] = kani::any();
    crate::wipe::wipe_digest(&mut lanes);
    assert!(lanes.iter().all(|&lane| lane == 0));
}

fn state(seed: u64) -> State {
    core::array::from_fn(|i| {
        seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ u64::try_from(i).unwrap_or(0)
    })
}

#[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
mod neon {
    use core::arch::aarch64::uint64x2_t;

    use super::state;

    #[expect(
        unsafe_code,
        reason = "a `uint64x2_t` and a `[u64; 2]` have the same size and bits"
    )]
    fn lanes(v: uint64x2_t) -> [u64; 2] {
        // SAFETY: both types are 16 bytes and every bit pattern is valid for each.
        unsafe { core::mem::transmute::<uint64x2_t, [u64; 2]>(v) }
    }

    #[expect(
        unsafe_code,
        reason = "a `uint64x2_t` and a `[u64; 2]` have the same size and bits"
    )]
    fn vector(l: [u64; 2]) -> uint64x2_t {
        // SAFETY: as in `lanes`.
        unsafe { core::mem::transmute::<[u64; 2], uint64x2_t>(l) }
    }

    fn lane2(a: uint64x2_t, b: uint64x2_t, f: impl Fn(u64, u64) -> u64) -> uint64x2_t {
        let ([a0, a1], [b0, b1]) = (lanes(a), lanes(b));
        vector([f(a0, b0), f(a1, b1)])
    }

    fn lane3(
        a: uint64x2_t,
        b: uint64x2_t,
        c: uint64x2_t,
        f: impl Fn(u64, u64, u64) -> u64,
    ) -> uint64x2_t {
        let ([a0, a1], [b0, b1], [c0, c1]) = (lanes(a), lanes(b), lanes(c));
        vector([f(a0, b0, c0), f(a1, b1, c1)])
    }

    fn eor3(a: uint64x2_t, b: uint64x2_t, c: uint64x2_t) -> uint64x2_t {
        lane3(a, b, c, |a, b, c| a ^ b ^ c)
    }

    fn rax1(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
        lane2(a, b, |a, b| a ^ b.rotate_left(1))
    }

    fn xar<const IMM6: i32>(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
        lane2(a, b, |a, b| (a ^ b).rotate_right(IMM6.cast_unsigned()))
    }

    fn xar_asm<const R: u32>(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
        lane2(a, b, |a, b| (a ^ b).rotate_right(R))
    }

    fn bcax(a: uint64x2_t, b: uint64x2_t, c: uint64x2_t) -> uint64x2_t {
        lane3(a, b, c, |a, b, c| a ^ (b & !c))
    }

    fn sri<const N: i32>(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
        let n = N.cast_unsigned();
        let mask = u64::MAX.checked_shr(n).unwrap_or(0);
        lane2(a, b, |a, b| (a & !mask) | b.checked_shr(n).unwrap_or(0))
    }

    #[kani::proof]
    #[kani::unwind(26)]
    #[kani::stub(core::arch::aarch64::veor3q_u64, eor3)]
    #[kani::stub(core::arch::aarch64::vrax1q_u64, rax1)]
    #[kani::stub(core::arch::aarch64::vxarq_u64, xar)]
    #[kani::stub(core::arch::aarch64::vbcaxq_u64, bcax)]
    #[kani::stub(crate::simd::neon::xar::xar, xar_asm)]
    fn sha3_x1_stays_in_bounds() {
        let mut one = state(1);
        crate::simd::neon::keccak_f1600_sha3(&mut one);
    }

    #[kani::proof]
    #[kani::unwind(26)]
    #[kani::stub(core::arch::aarch64::veor3q_u64, eor3)]
    #[kani::stub(core::arch::aarch64::vrax1q_u64, rax1)]
    #[kani::stub(core::arch::aarch64::vxarq_u64, xar)]
    #[kani::stub(core::arch::aarch64::vbcaxq_u64, bcax)]
    #[kani::stub(crate::simd::neon::xar::xar, xar_asm)]
    fn sha3_x2_stays_in_bounds() {
        let (mut a, mut b) = (state(1), state(2));
        crate::simd::neon::keccak_f1600_x2_sha3(&mut a, &mut b);
    }

    #[kani::proof]
    #[kani::unwind(26)]
    #[kani::stub(core::arch::aarch64::veor3q_u64, eor3)]
    #[kani::stub(core::arch::aarch64::vrax1q_u64, rax1)]
    #[kani::stub(core::arch::aarch64::vxarq_u64, xar)]
    #[kani::stub(core::arch::aarch64::vbcaxq_u64, bcax)]
    #[kani::stub(crate::simd::neon::xar::xar, xar_asm)]
    fn sha3_x4_stays_in_bounds() {
        let mut four = [state(1), state(2), state(3), state(4)];
        crate::simd::neon::keccak_f1600_x4_sha3(&mut four);
    }

    #[kani::proof]
    #[kani::unwind(26)]
    #[kani::stub(core::arch::aarch64::veor3q_u64, eor3)]
    #[kani::stub(core::arch::aarch64::vrax1q_u64, rax1)]
    #[kani::stub(core::arch::aarch64::vxarq_u64, xar)]
    #[kani::stub(core::arch::aarch64::vbcaxq_u64, bcax)]
    #[kani::stub(crate::simd::neon::xar::xar, xar_asm)]
    fn sha3_lanes_0_to_3_stays_in_bounds() {
        let _ = crate::simd::neon::keccak_f1600_lanes_0_to_3_sha3(&state(1));
    }

    #[kani::proof]
    #[kani::unwind(26)]
    #[kani::stub(core::arch::aarch64::vsriq_n_u64, sri)]
    fn hybrid_x4_stays_in_bounds() {
        let mut four = [state(1), state(2), state(3), state(4)];
        crate::simd::neon::keccak_f1600_x4_hybrid(&mut four);
    }

    #[kani::proof]
    #[kani::unwind(26)]
    #[kani::stub(core::arch::aarch64::vsriq_n_u64, sri)]
    fn hybrid_x2_stays_in_bounds() {
        let (mut a, mut b) = (state(1), state(2));
        crate::simd::neon::keccak_f1600_x2_hybrid(&mut a, &mut b);
    }
}

#[cfg(target_arch = "x86_64")]
mod avx2 {
    use super::state;

    fn has_avx2() -> bool {
        true
    }

    #[kani::proof]
    #[kani::unwind(26)]
    #[kani::stub(crate::simd::avx2::available, has_avx2)]
    fn avx2_x4_stays_in_bounds() {
        let mut four = [state(1), state(2), state(3), state(4)];
        crate::simd::avx2::keccak_f1600_x4(&mut four);
    }
}
