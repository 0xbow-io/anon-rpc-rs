use core::arch::aarch64::{
    uint8x16_t, uint32x4_t, uint64x2_t, vgetq_lane_u32, vgetq_lane_u64, vld1q_u8, vld1q_u32,
    vld1q_u64, vreinterpretq_u32_u8, vreinterpretq_u64_u8, vrev32q_u8, vrev64q_u8, vsetq_lane_u32,
};

use crate::sha256::SHA256_BLOCK_LEN;
use crate::sha512::SHA512_BLOCK_LEN;

static K256: [u32; 64] = crate::sha256::K;
static TAIL_PAD: [u32; 8] = [0x8000_0000, 0, 0, 0, 0, 0, 0, 0x300];
static MARK: [u8; 2 * SHA256_BLOCK_LEN] = [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0,
];
static K512: [u64; 80] = crate::sha512::K;

#[inline]
pub(crate) fn sha256_available() -> bool {
    #[cfg(target_feature = "sha2")]
    {
        true
    }
    #[cfg(all(not(target_feature = "sha2"), feature = "std"))]
    {
        std::arch::is_aarch64_feature_detected!("sha2")
    }
    #[cfg(all(not(target_feature = "sha2"), not(feature = "std")))]
    {
        false
    }
}

#[inline]
pub(crate) fn sha512_available() -> bool {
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
pub(crate) fn sha256_compress(state: &mut [u32; 8], data: &[u8]) {
    assert!(sha256_available(), "the CPU has FEAT_SHA256");
    assert!(
        data.len().is_multiple_of(SHA256_BLOCK_LEN),
        "the compression takes whole blocks"
    );
    // SAFETY: `sha256_available` holds, so the CPU has `sha2`; `neon` is in the build (the `cfg`
    // on `mod aarch64`). `sha256::blocks` takes plain references and reads no memory through
    // pointers.
    unsafe { sha256::blocks(state, data) }
}

#[inline]
#[expect(
    unsafe_code,
    reason = "a #[target_feature] function needs an unsafe call from code without the attribute"
)]
pub(crate) fn sha256_hmac_chain(
    inner: &[u32; 8],
    outer: &[u32; 8],
    chained: &[u32; 8],
    sum: &[u32; 8],
    count: u32,
) -> ([u32; 8], [u32; 8]) {
    assert!(sha256_available(), "the CPU has FEAT_SHA256");
    // SAFETY: `sha256_available` holds, so the CPU has `sha2`; `neon` is in the build (the `cfg`
    // on `mod aarch64`). `sha256::hmac_chain` takes plain references and reads no memory through
    // pointers.
    unsafe { sha256::hmac_chain(inner, outer, chained, sum, count) }
}

#[inline]
#[expect(
    unsafe_code,
    reason = "a #[target_feature] function needs an unsafe call from code without the attribute"
)]
pub(crate) fn sha256_hmac_tail(
    inner: &[u32; 8],
    outer: &[u32; 8],
    tail: &[u8; SHA256_BLOCK_LEN],
    used: usize,
    bits: u64,
) -> [u8; 32] {
    assert!(sha256_available(), "the CPU has FEAT_SHA256");
    assert!(
        used < SHA256_BLOCK_LEN - 8,
        "the tail and its padding fit one block"
    );
    // SAFETY: `sha256_available` holds, so the CPU has `sha2`; `neon` is in the build (the `cfg`
    // on `mod aarch64`). `sha256::hmac_tail` takes plain references and reads no memory through
    // pointers.
    unsafe { sha256::hmac_tail(inner, outer, tail, used, bits) }
}

#[inline]
#[expect(
    unsafe_code,
    reason = "a #[target_feature] function needs an unsafe call from code without the attribute"
)]
pub(crate) fn sha512_compress(state: &mut [u64; 8], data: &[u8]) {
    assert!(sha512_available(), "the CPU has FEAT_SHA512");
    assert!(
        data.len().is_multiple_of(SHA512_BLOCK_LEN),
        "the compression takes whole blocks"
    );
    // SAFETY: `sha512_available` holds, so the CPU has `sha3`, which brings `FEAT_SHA512`; `neon`
    // is in the build. `sha512::blocks` takes plain references and reads no memory through
    // pointers.
    unsafe { sha512::blocks(state, data) }
}

#[inline]
#[expect(
    unsafe_code,
    reason = "a #[target_feature] function needs an unsafe call from code without the attribute"
)]
pub(crate) fn sha256_compress_pair(
    state_a: &mut [u32; 8],
    block_a: &[u8],
    state_b: &mut [u32; 8],
    block_b: &[u8],
) {
    assert!(sha256_available(), "the CPU has FEAT_SHA256");
    assert!(
        block_a.len() == SHA256_BLOCK_LEN && block_b.len() == SHA256_BLOCK_LEN,
        "one whole block each"
    );
    // SAFETY: `sha256_available` holds, so the CPU has `sha2`; `neon` is in the build.
    // `sha256::block_pair` takes plain references and reads no memory through pointers.
    unsafe { sha256::block_pair(state_a, block_a, state_b, block_b) }
}

#[inline]
#[expect(
    unsafe_code,
    reason = "a #[target_feature] function needs an unsafe call from code without the attribute"
)]
pub(crate) fn sha512_compress_pair(
    state_a: &mut [u64; 8],
    block_a: &[u8],
    state_b: &mut [u64; 8],
    block_b: &[u8],
) {
    assert!(sha512_available(), "the CPU has FEAT_SHA512");
    assert!(
        block_a.len() == SHA512_BLOCK_LEN && block_b.len() == SHA512_BLOCK_LEN,
        "one whole block each"
    );
    // SAFETY: `sha512_available` holds, so the CPU has `sha3`, which brings `FEAT_SHA512`; `neon`
    // is in the build. `sha512::block_pair` takes plain references and reads no memory through
    // pointers.
    unsafe { sha512::block_pair(state_a, block_a, state_b, block_b) }
}

#[inline]
#[target_feature(enable = "neon")]
#[expect(unsafe_code, reason = "a NEON load reads through a pointer")]
fn load_u32x4(words: &[u32; 4]) -> uint32x4_t {
    // SAFETY: `words` is 16 readable bytes, and `vld1q_u32` reads 16 bytes at 4-byte alignment,
    // which `[u32; 4]` has.
    unsafe { vld1q_u32(words.as_ptr()) }
}

#[inline]
#[target_feature(enable = "neon")]
#[expect(unsafe_code, reason = "a NEON load reads through a pointer")]
fn u64x2(words: &[u64; 2]) -> uint64x2_t {
    // SAFETY: `words` is 16 readable bytes, and `vld1q_u64` reads 16 bytes at 8-byte alignment,
    // which `[u64; 2]` has.
    unsafe { vld1q_u64(words.as_ptr()) }
}

#[inline]
#[target_feature(enable = "neon")]
#[expect(unsafe_code, reason = "a NEON load reads through a pointer")]
fn load_u8x16(bytes: &[u8; 16]) -> uint8x16_t {
    // SAFETY: `bytes` is 16 readable bytes, and `vld1q_u8` reads 16 bytes with no alignment
    // requirement.
    unsafe { vld1q_u8(bytes.as_ptr()) }
}

#[expect(clippy::expect_used, reason = "the range is 16 bytes")]
#[expect(
    clippy::indexing_slicing,
    reason = "`Hw256.words_spec` and `Hw512.words_spec` prove the range in bounds"
)]
#[inline]
#[target_feature(enable = "neon")]
fn load16(bytes: &[u8], i: usize) -> uint8x16_t {
    load_u8x16(bytes[i..i + 16].try_into().expect("a 16-byte range"))
}

mod sha256 {
    use core::arch::aarch64::{
        uint32x4_t, vaddq_u32, veorq_u32, vsha256h2q_u32, vsha256hq_u32, vsha256su0q_u32,
        vsha256su1q_u32,
    };

    use core::hint::black_box;

    use super::{
        K256, MARK, SHA256_BLOCK_LEN, TAIL_PAD, load_u32x4, load16, vgetq_lane_u32,
        vreinterpretq_u32_u8, vrev32q_u8, vsetq_lane_u32,
    };

    #[expect(clippy::expect_used, reason = "the range is four words")]
    #[expect(
        clippy::indexing_slicing,
        reason = "`Hw256.k4_spec` proves the range in bounds"
    )]
    #[inline]
    #[target_feature(enable = "neon")]
    fn k4(k: &[u32; 64], i: usize) -> uint32x4_t {
        load_u32x4(
            k[4 * i..4 * i + 4]
                .try_into()
                .expect("four round constants"),
        )
    }

    #[inline]
    #[target_feature(enable = "neon")]
    fn words(block: &[u8], i: usize) -> uint32x4_t {
        vreinterpretq_u32_u8(vrev32q_u8(load16(block, 16 * i)))
    }

    #[inline]
    #[target_feature(enable = "neon,sha2")]
    fn rounds4(abcd: &mut uint32x4_t, efgh: &mut uint32x4_t, wk: uint32x4_t) {
        let abcd0 = *abcd;
        *abcd = vsha256hq_u32(abcd0, *efgh, wk);
        *efgh = vsha256h2q_u32(*efgh, abcd0, wk);
    }

    macro_rules! rounds4 {
        ($abcd:ident, $efgh:ident, $k:ident, $m:expr, $i:expr) => {
            rounds4(&mut $abcd, &mut $efgh, vaddq_u32($m, $k[$i]));
        };
    }

    #[inline]
    #[target_feature(enable = "neon,sha2")]
    fn next_words(m0: uint32x4_t, m1: uint32x4_t, m2: uint32x4_t, m3: uint32x4_t) -> uint32x4_t {
        vsha256su1q_u32(vsha256su0q_u32(m0, m1), m2, m3)
    }

    macro_rules! schedule {
        ($m0:ident, $m1:ident, $m2:ident, $m3:ident) => {
            $m0 = next_words($m0, $m1, $m2, $m3);
        };
    }

    #[inline]
    #[target_feature(enable = "neon")]
    fn round_constants() -> [uint32x4_t; 16] {
        let table = black_box(&K256);
        [
            k4(table, 0),
            k4(table, 1),
            k4(table, 2),
            k4(table, 3),
            k4(table, 4),
            k4(table, 5),
            k4(table, 6),
            k4(table, 7),
            k4(table, 8),
            k4(table, 9),
            k4(table, 10),
            k4(table, 11),
            k4(table, 12),
            k4(table, 13),
            k4(table, 14),
            k4(table, 15),
        ]
    }

    #[inline]
    #[target_feature(enable = "neon,sha2")]
    fn compress_regs(
        state: (uint32x4_t, uint32x4_t),
        message: (uint32x4_t, uint32x4_t, uint32x4_t, uint32x4_t),
        k: &[uint32x4_t; 16],
    ) -> (uint32x4_t, uint32x4_t) {
        let (mut abcd, mut efgh) = state;
        let (mut m0, mut m1, mut m2, mut m3) = message;
        let mut i = 0;
        // Bound: `i` grows by 4 each iteration, up to 12.
        while i < 12 {
            rounds4!(abcd, efgh, k, m0, i);
            schedule!(m0, m1, m2, m3);
            rounds4!(abcd, efgh, k, m1, i + 1);
            schedule!(m1, m2, m3, m0);
            rounds4!(abcd, efgh, k, m2, i + 2);
            schedule!(m2, m3, m0, m1);
            rounds4!(abcd, efgh, k, m3, i + 3);
            schedule!(m3, m0, m1, m2);
            i += 4;
        }
        rounds4!(abcd, efgh, k, m0, 12);
        rounds4!(abcd, efgh, k, m1, 13);
        rounds4!(abcd, efgh, k, m2, 14);
        rounds4!(abcd, efgh, k, m3, 15);
        (vaddq_u32(abcd, state.0), vaddq_u32(efgh, state.1))
    }

    #[target_feature(enable = "neon,sha2")]
    #[expect(clippy::expect_used, reason = "each range is four words")]
    pub(super) fn blocks(state: &mut [u32; 8], data: &[u8]) {
        let k = round_constants();
        let mut abcd = load_u32x4(state[..4].try_into().expect("four words"));
        let mut efgh = load_u32x4(state[4..].try_into().expect("four words"));
        for block in data.as_chunks::<SHA256_BLOCK_LEN>().0 {
            let message = (
                words(block, 0),
                words(block, 1),
                words(block, 2),
                words(block, 3),
            );
            (abcd, efgh) = compress_regs((abcd, efgh), message, &k);
        }
        store(state, abcd, efgh);
    }

    #[inline]
    #[target_feature(enable = "neon")]
    fn marked(tail: &[u8], at: usize, i: usize) -> uint32x4_t {
        let mark = vreinterpretq_u32_u8(vrev32q_u8(load16(&MARK, at + 16 * i)));
        veorq_u32(words(tail, i), mark)
    }

    #[inline(never)]
    #[target_feature(enable = "neon,sha2")]
    #[expect(clippy::expect_used, reason = "each range is four words")]
    #[expect(
        clippy::cast_possible_truncation,
        reason = "each cast takes the bits of one half"
    )]
    pub(super) fn hmac_tail(
        inner: &[u32; 8],
        outer: &[u32; 8],
        tail: &[u8; SHA256_BLOCK_LEN],
        used: usize,
        bits: u64,
    ) -> [u8; 32] {
        let k = round_constants();
        let pad = (
            load_u32x4(TAIL_PAD[..4].try_into().expect("four words")),
            load_u32x4(TAIL_PAD[4..].try_into().expect("four words")),
        );
        let inner = (
            load_u32x4(inner[..4].try_into().expect("four words")),
            load_u32x4(inner[4..].try_into().expect("four words")),
        );
        let outer = (
            load_u32x4(outer[..4].try_into().expect("four words")),
            load_u32x4(outer[4..].try_into().expect("four words")),
        );
        let at = SHA256_BLOCK_LEN - used;
        let high = vsetq_lane_u32::<2>((bits >> 32) as u32, marked(tail, at, 3));
        let message = (
            marked(tail, at, 0),
            marked(tail, at, 1),
            marked(tail, at, 2),
            vsetq_lane_u32::<3>(bits as u32, high),
        );
        let hash = compress_regs(inner, message, &k);
        let tag = compress_regs(outer, (hash.0, hash.1, pad.0, pad.1), &k);
        let mut words = [0u32; 8];
        store(&mut words, tag.0, tag.1);
        crate::sha256::digest_bytes::<32>(&words)
    }

    #[inline(never)]
    #[target_feature(enable = "neon,sha2")]
    #[expect(clippy::expect_used, reason = "each range is four words")]
    pub(super) fn hmac_chain(
        inner: &[u32; 8],
        outer: &[u32; 8],
        chained: &[u32; 8],
        sum: &[u32; 8],
        count: u32,
    ) -> ([u32; 8], [u32; 8]) {
        let k = round_constants();
        let pad = (
            load_u32x4(TAIL_PAD[..4].try_into().expect("four words")),
            load_u32x4(TAIL_PAD[4..].try_into().expect("four words")),
        );
        let inner = (
            load_u32x4(inner[..4].try_into().expect("four words")),
            load_u32x4(inner[4..].try_into().expect("four words")),
        );
        let outer = (
            load_u32x4(outer[..4].try_into().expect("four words")),
            load_u32x4(outer[4..].try_into().expect("four words")),
        );
        let mut u = (
            load_u32x4(chained[..4].try_into().expect("four words")),
            load_u32x4(chained[4..].try_into().expect("four words")),
        );
        let mut t = (
            load_u32x4(sum[..4].try_into().expect("four words")),
            load_u32x4(sum[4..].try_into().expect("four words")),
        );
        let mut j = 0;
        // Bound: `count`, a `u32`.
        while j < count {
            let hash = compress_regs(inner, (u.0, u.1, pad.0, pad.1), &k);
            u = compress_regs(outer, (hash.0, hash.1, pad.0, pad.1), &k);
            t = (veorq_u32(t.0, u.0), veorq_u32(t.1, u.1));
            j += 1;
        }
        let mut last = [0u32; 8];
        store(&mut last, u.0, u.1);
        let mut total = [0u32; 8];
        store(&mut total, t.0, t.1);
        (last, total)
    }

    #[inline]
    #[target_feature(enable = "neon,sha2")]
    fn rounds4_pair(
        abcd: &mut uint32x4_t,
        efgh: &mut uint32x4_t,
        m: uint32x4_t,
        pqrs: &mut uint32x4_t,
        tuvw: &mut uint32x4_t,
        n: uint32x4_t,
        k: uint32x4_t,
    ) {
        let wk_a = vaddq_u32(m, k);
        let wk_b = vaddq_u32(n, k);
        let abcd0 = *abcd;
        let pqrs0 = *pqrs;
        *abcd = vsha256hq_u32(abcd0, *efgh, wk_a);
        *pqrs = vsha256hq_u32(pqrs0, *tuvw, wk_b);
        *efgh = vsha256h2q_u32(*efgh, abcd0, wk_a);
        *tuvw = vsha256h2q_u32(*tuvw, pqrs0, wk_b);
    }

    macro_rules! rounds4_pair {
        ($abcd:ident, $efgh:ident, $m:ident, $pqrs:ident, $tuvw:ident, $n:ident, $k:expr) => {
            rounds4_pair(&mut $abcd, &mut $efgh, $m, &mut $pqrs, &mut $tuvw, $n, $k);
        };
    }

    #[target_feature(enable = "neon,sha2")]
    #[expect(clippy::expect_used, reason = "each range is four words")]
    pub(super) fn block_pair(
        state_a: &mut [u32; 8],
        block_a: &[u8],
        state_b: &mut [u32; 8],
        block_b: &[u8],
    ) {
        let table = black_box(&K256);
        let a0 = load_u32x4(state_a[..4].try_into().expect("four words"));
        let e0 = load_u32x4(state_a[4..].try_into().expect("four words"));
        let p0 = load_u32x4(state_b[..4].try_into().expect("four words"));
        let t0 = load_u32x4(state_b[4..].try_into().expect("four words"));
        let (mut abcd, mut efgh, mut pqrs, mut tuvw) = (a0, e0, p0, t0);
        let mut m0 = words(block_a, 0);
        let mut m1 = words(block_a, 1);
        let mut m2 = words(block_a, 2);
        let mut m3 = words(block_a, 3);
        let mut n0 = words(block_b, 0);
        let mut n1 = words(block_b, 1);
        let mut n2 = words(block_b, 2);
        let mut n3 = words(block_b, 3);
        let mut i = 0;
        // Bound: `i` grows by 4 each iteration, up to 12.
        while i < 12 {
            rounds4_pair!(abcd, efgh, m0, pqrs, tuvw, n0, k4(table, i));
            schedule!(m0, m1, m2, m3);
            schedule!(n0, n1, n2, n3);
            rounds4_pair!(abcd, efgh, m1, pqrs, tuvw, n1, k4(table, i + 1));
            schedule!(m1, m2, m3, m0);
            schedule!(n1, n2, n3, n0);
            rounds4_pair!(abcd, efgh, m2, pqrs, tuvw, n2, k4(table, i + 2));
            schedule!(m2, m3, m0, m1);
            schedule!(n2, n3, n0, n1);
            rounds4_pair!(abcd, efgh, m3, pqrs, tuvw, n3, k4(table, i + 3));
            schedule!(m3, m0, m1, m2);
            schedule!(n3, n0, n1, n2);
            i += 4;
        }
        rounds4_pair!(abcd, efgh, m0, pqrs, tuvw, n0, k4(table, 12));
        rounds4_pair!(abcd, efgh, m1, pqrs, tuvw, n1, k4(table, 13));
        rounds4_pair!(abcd, efgh, m2, pqrs, tuvw, n2, k4(table, 14));
        rounds4_pair!(abcd, efgh, m3, pqrs, tuvw, n3, k4(table, 15));
        store(state_a, vaddq_u32(abcd, a0), vaddq_u32(efgh, e0));
        store(state_b, vaddq_u32(pqrs, p0), vaddq_u32(tuvw, t0));
    }

    #[inline]
    #[target_feature(enable = "neon")]
    fn store(state: &mut [u32; 8], abcd: uint32x4_t, efgh: uint32x4_t) {
        state[0] = vgetq_lane_u32::<0>(abcd);
        state[1] = vgetq_lane_u32::<1>(abcd);
        state[2] = vgetq_lane_u32::<2>(abcd);
        state[3] = vgetq_lane_u32::<3>(abcd);
        state[4] = vgetq_lane_u32::<0>(efgh);
        state[5] = vgetq_lane_u32::<1>(efgh);
        state[6] = vgetq_lane_u32::<2>(efgh);
        state[7] = vgetq_lane_u32::<3>(efgh);
    }
}

mod sha512 {
    use core::arch::aarch64::{
        uint64x2_t, vaddq_u64, vextq_u64, vsha512h2q_u64, vsha512hq_u64, vsha512su0q_u64,
        vsha512su1q_u64,
    };

    use core::hint::black_box;

    use super::{
        K512, SHA512_BLOCK_LEN, load16, u64x2, vgetq_lane_u64, vreinterpretq_u64_u8, vrev64q_u8,
    };

    #[expect(clippy::expect_used, reason = "the range is two words")]
    #[expect(
        clippy::indexing_slicing,
        reason = "`Hw512.k2_spec` proves the range in bounds"
    )]
    #[inline]
    #[target_feature(enable = "neon")]
    fn k2(k: &[u64; 80], t: usize) -> uint64x2_t {
        u64x2(k[t..t + 2].try_into().expect("two round constants"))
    }

    #[inline]
    #[target_feature(enable = "neon")]
    fn words(block: &[u8], i: usize) -> uint64x2_t {
        vreinterpretq_u64_u8(vrev64q_u8(load16(block, 16 * i)))
    }

    #[inline]
    #[target_feature(enable = "neon,sha3")]
    fn rounds2(
        ab: uint64x2_t,
        cd: &mut uint64x2_t,
        ef: uint64x2_t,
        gh: &mut uint64x2_t,
        k: &[u64; 80],
        w: uint64x2_t,
        t: usize,
    ) {
        let kw = vaddq_u64(w, k2(k, t));
        let sum = vaddq_u64(vextq_u64::<1>(kw, kw), *gh);
        let partial = vsha512hq_u64(sum, vextq_u64::<1>(ef, *gh), vextq_u64::<1>(*cd, ef));
        *gh = vsha512h2q_u64(partial, *cd, ab);
        *cd = vaddq_u64(*cd, partial);
    }

    macro_rules! rounds2 {
        ($ab:ident, $cd:ident, $ef:ident, $gh:ident, $k:ident, $w:expr, $t:expr) => {
            rounds2($ab, &mut $cd, $ef, &mut $gh, $k, $w, $t);
        };
    }

    #[inline]
    #[target_feature(enable = "neon,sha3")]
    fn next_words(
        s0: uint64x2_t,
        s1: uint64x2_t,
        s4: uint64x2_t,
        s5: uint64x2_t,
        s7: uint64x2_t,
    ) -> uint64x2_t {
        vsha512su1q_u64(vsha512su0q_u64(s0, s1), s7, vextq_u64::<1>(s4, s5))
    }

    macro_rules! schedule {
        ($s0:ident, $s1:ident, $s4:ident, $s5:ident, $s7:ident) => {
            $s0 = next_words($s0, $s1, $s4, $s5, $s7);
        };
    }

    macro_rules! rounds16 {
        (
            $ab:ident, $cd:ident, $ef:ident, $gh:ident, $k:ident,
            $s0:ident, $s1:ident, $s2:ident, $s3:ident, $s4:ident, $s5:ident, $s6:ident, $s7:ident,
            $t:expr, $next:expr
        ) => {
            rounds2!($ab, $cd, $ef, $gh, $k, $s0, $t);
            rounds2!($gh, $ab, $cd, $ef, $k, $s1, $t + 2);
            rounds2!($ef, $gh, $ab, $cd, $k, $s2, $t + 4);
            rounds2!($cd, $ef, $gh, $ab, $k, $s3, $t + 6);
            rounds2!($ab, $cd, $ef, $gh, $k, $s4, $t + 8);
            rounds2!($gh, $ab, $cd, $ef, $k, $s5, $t + 10);
            rounds2!($ef, $gh, $ab, $cd, $k, $s6, $t + 12);
            rounds2!($cd, $ef, $gh, $ab, $k, $s7, $t + 14);
            if $next {
                schedule!($s0, $s1, $s4, $s5, $s7);
                schedule!($s1, $s2, $s5, $s6, $s0);
                schedule!($s2, $s3, $s6, $s7, $s1);
                schedule!($s3, $s4, $s7, $s0, $s2);
                schedule!($s4, $s5, $s0, $s1, $s3);
                schedule!($s5, $s6, $s1, $s2, $s4);
                schedule!($s6, $s7, $s2, $s3, $s5);
                schedule!($s7, $s0, $s3, $s4, $s6);
            }
        };
    }

    #[target_feature(enable = "neon,sha3")]
    pub(super) fn blocks(state: &mut [u64; 8], data: &[u8]) {
        let mut ab = u64x2(&[state[0], state[1]]);
        let mut cd = u64x2(&[state[2], state[3]]);
        let mut ef = u64x2(&[state[4], state[5]]);
        let mut gh = u64x2(&[state[6], state[7]]);
        for block in data.as_chunks::<SHA512_BLOCK_LEN>().0 {
            let k = black_box(&K512);
            let saved = [ab, cd, ef, gh];
            let mut s0 = words(block, 0);
            let mut s1 = words(block, 1);
            let mut s2 = words(block, 2);
            let mut s3 = words(block, 3);
            let mut s4 = words(block, 4);
            let mut s5 = words(block, 5);
            let mut s6 = words(block, 6);
            let mut s7 = words(block, 7);
            rounds16!(ab, cd, ef, gh, k, s0, s1, s2, s3, s4, s5, s6, s7, 0, true);
            rounds16!(ab, cd, ef, gh, k, s0, s1, s2, s3, s4, s5, s6, s7, 16, true);
            rounds16!(ab, cd, ef, gh, k, s0, s1, s2, s3, s4, s5, s6, s7, 32, true);
            rounds16!(ab, cd, ef, gh, k, s0, s1, s2, s3, s4, s5, s6, s7, 48, true);
            rounds16!(ab, cd, ef, gh, k, s0, s1, s2, s3, s4, s5, s6, s7, 64, false);
            ab = vaddq_u64(ab, saved[0]);
            cd = vaddq_u64(cd, saved[1]);
            ef = vaddq_u64(ef, saved[2]);
            gh = vaddq_u64(gh, saved[3]);
        }
        state[0] = vgetq_lane_u64::<0>(ab);
        state[1] = vgetq_lane_u64::<1>(ab);
        state[2] = vgetq_lane_u64::<0>(cd);
        state[3] = vgetq_lane_u64::<1>(cd);
        state[4] = vgetq_lane_u64::<0>(ef);
        state[5] = vgetq_lane_u64::<1>(ef);
        state[6] = vgetq_lane_u64::<0>(gh);
        state[7] = vgetq_lane_u64::<1>(gh);
    }

    macro_rules! rounds16_pair {
        (
            $ab:ident, $cd:ident, $ef:ident, $gh:ident,
            $s0:ident, $s1:ident, $s2:ident, $s3:ident, $s4:ident, $s5:ident, $s6:ident, $s7:ident,
            $pq:ident, $rs:ident, $tu:ident, $vw:ident,
            $r0:ident, $r1:ident, $r2:ident, $r3:ident, $r4:ident, $r5:ident, $r6:ident, $r7:ident,
            $k:ident, $t:expr
        ) => {
            rounds2!($ab, $cd, $ef, $gh, $k, $s0, $t);
            rounds2!($pq, $rs, $tu, $vw, $k, $r0, $t);
            rounds2!($gh, $ab, $cd, $ef, $k, $s1, $t + 2);
            rounds2!($vw, $pq, $rs, $tu, $k, $r1, $t + 2);
            rounds2!($ef, $gh, $ab, $cd, $k, $s2, $t + 4);
            rounds2!($tu, $vw, $pq, $rs, $k, $r2, $t + 4);
            rounds2!($cd, $ef, $gh, $ab, $k, $s3, $t + 6);
            rounds2!($rs, $tu, $vw, $pq, $k, $r3, $t + 6);
            rounds2!($ab, $cd, $ef, $gh, $k, $s4, $t + 8);
            rounds2!($pq, $rs, $tu, $vw, $k, $r4, $t + 8);
            rounds2!($gh, $ab, $cd, $ef, $k, $s5, $t + 10);
            rounds2!($vw, $pq, $rs, $tu, $k, $r5, $t + 10);
            rounds2!($ef, $gh, $ab, $cd, $k, $s6, $t + 12);
            rounds2!($tu, $vw, $pq, $rs, $k, $r6, $t + 12);
            rounds2!($cd, $ef, $gh, $ab, $k, $s7, $t + 14);
            rounds2!($rs, $tu, $vw, $pq, $k, $r7, $t + 14);
        };
    }

    macro_rules! schedule16 {
        ($s0:ident, $s1:ident, $s2:ident, $s3:ident, $s4:ident, $s5:ident, $s6:ident, $s7:ident) => {
            schedule!($s0, $s1, $s4, $s5, $s7);
            schedule!($s1, $s2, $s5, $s6, $s0);
            schedule!($s2, $s3, $s6, $s7, $s1);
            schedule!($s3, $s4, $s7, $s0, $s2);
            schedule!($s4, $s5, $s0, $s1, $s3);
            schedule!($s5, $s6, $s1, $s2, $s4);
            schedule!($s6, $s7, $s2, $s3, $s5);
            schedule!($s7, $s0, $s3, $s4, $s6);
        };
    }

    #[target_feature(enable = "neon,sha3")]
    pub(super) fn block_pair(
        state_a: &mut [u64; 8],
        block_a: &[u8],
        state_b: &mut [u64; 8],
        block_b: &[u8],
    ) {
        let k = black_box(&K512);
        let mut ab = u64x2(&[state_a[0], state_a[1]]);
        let mut cd = u64x2(&[state_a[2], state_a[3]]);
        let mut ef = u64x2(&[state_a[4], state_a[5]]);
        let mut gh = u64x2(&[state_a[6], state_a[7]]);
        let mut pq = u64x2(&[state_b[0], state_b[1]]);
        let mut rs = u64x2(&[state_b[2], state_b[3]]);
        let mut tu = u64x2(&[state_b[4], state_b[5]]);
        let mut vw = u64x2(&[state_b[6], state_b[7]]);
        let mut s0 = words(block_a, 0);
        let mut s1 = words(block_a, 1);
        let mut s2 = words(block_a, 2);
        let mut s3 = words(block_a, 3);
        let mut s4 = words(block_a, 4);
        let mut s5 = words(block_a, 5);
        let mut s6 = words(block_a, 6);
        let mut s7 = words(block_a, 7);
        let mut r0 = words(block_b, 0);
        let mut r1 = words(block_b, 1);
        let mut r2 = words(block_b, 2);
        let mut r3 = words(block_b, 3);
        let mut r4 = words(block_b, 4);
        let mut r5 = words(block_b, 5);
        let mut r6 = words(block_b, 6);
        let mut r7 = words(block_b, 7);
        rounds16_pair!(
            ab, cd, ef, gh, s0, s1, s2, s3, s4, s5, s6, s7, pq, rs, tu, vw, r0, r1, r2, r3, r4, r5,
            r6, r7, k, 0
        );
        schedule16!(s0, s1, s2, s3, s4, s5, s6, s7);
        schedule16!(r0, r1, r2, r3, r4, r5, r6, r7);
        rounds16_pair!(
            ab, cd, ef, gh, s0, s1, s2, s3, s4, s5, s6, s7, pq, rs, tu, vw, r0, r1, r2, r3, r4, r5,
            r6, r7, k, 16
        );
        schedule16!(s0, s1, s2, s3, s4, s5, s6, s7);
        schedule16!(r0, r1, r2, r3, r4, r5, r6, r7);
        rounds16_pair!(
            ab, cd, ef, gh, s0, s1, s2, s3, s4, s5, s6, s7, pq, rs, tu, vw, r0, r1, r2, r3, r4, r5,
            r6, r7, k, 32
        );
        schedule16!(s0, s1, s2, s3, s4, s5, s6, s7);
        schedule16!(r0, r1, r2, r3, r4, r5, r6, r7);
        rounds16_pair!(
            ab, cd, ef, gh, s0, s1, s2, s3, s4, s5, s6, s7, pq, rs, tu, vw, r0, r1, r2, r3, r4, r5,
            r6, r7, k, 48
        );
        schedule16!(s0, s1, s2, s3, s4, s5, s6, s7);
        schedule16!(r0, r1, r2, r3, r4, r5, r6, r7);
        rounds16_pair!(
            ab, cd, ef, gh, s0, s1, s2, s3, s4, s5, s6, s7, pq, rs, tu, vw, r0, r1, r2, r3, r4, r5,
            r6, r7, k, 64
        );
        add_store(state_a, [ab, cd, ef, gh]);
        add_store(state_b, [pq, rs, tu, vw]);
    }

    #[inline]
    #[target_feature(enable = "neon")]
    fn add_store(state: &mut [u64; 8], v: [uint64x2_t; 4]) {
        add_store2(state, 0, v[0]);
        add_store2(state, 2, v[1]);
        add_store2(state, 4, v[2]);
        add_store2(state, 6, v[3]);
    }

    #[inline]
    #[target_feature(enable = "neon")]
    #[expect(
        clippy::indexing_slicing,
        reason = "`Hw512.add_store2_spec` proves both indices in bounds for `i` up to 6, as at every call"
    )]
    fn add_store2(state: &mut [u64; 8], i: usize, v: uint64x2_t) {
        let sum = vaddq_u64(v, u64x2(&[state[i], state[i + 1]]));
        state[i] = vgetq_lane_u64::<0>(sum);
        state[i + 1] = vgetq_lane_u64::<1>(sum);
    }
}
