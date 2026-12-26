use core::arch::aarch64::{
    uint32x4_t, vaddq_u32, vdupq_n_u32, vgetq_lane_u32, vreinterpretq_u8_p128,
    vreinterpretq_u32_p128, vreinterpretq_u32_u8, vrev32q_u8, vsha1cq_u32, vsha1h_u32, vsha1mq_u32,
    vsha1pq_u32, vsha1su0q_u32, vsha1su1q_u32,
};

use crate::{BLOCK_LEN, K};

const GROUPS_PER_QUARTER: usize = 5;
const SCHEDULED_GROUPS: usize = 16;

const _: () = assert!(4 * GROUPS_PER_QUARTER * 4 == 80);

#[inline]
pub(crate) fn available() -> bool {
    #[cfg(all(target_feature = "sha2", target_feature = "aes"))]
    {
        true
    }
    #[cfg(all(
        not(all(target_feature = "sha2", target_feature = "aes")),
        feature = "std"
    ))]
    {
        std::arch::is_aarch64_feature_detected!("sha2")
            && std::arch::is_aarch64_feature_detected!("aes")
    }
    #[cfg(all(
        not(all(target_feature = "sha2", target_feature = "aes")),
        not(feature = "std")
    ))]
    {
        false
    }
}

#[inline]
pub(crate) fn compress(state: &mut [u32; 5], blocks: &[[u8; BLOCK_LEN]]) {
    if blocks.is_empty() {
        return;
    }
    assert!(available(), "the CPU has FEAT_SHA1 and FEAT_AES");
    // SAFETY: `available` holds, so the CPU has Rust's `sha2` feature, which covers FEAT_SHA1,
    // and its `aes` feature, which the 128-bit moves need; `neon` is in the build (the `cfg` on
    // `mod aarch64`). `kernel` takes plain references and reads no memory through pointers.
    unsafe { kernel(state, blocks) }
}

#[target_feature(enable = "sha2,aes")]
fn words(a: u32, b: u32, c: u32, d: u32) -> uint32x4_t {
    let packed =
        u128::from(a) | (u128::from(b) << 32) | (u128::from(c) << 64) | (u128::from(d) << 96);
    vreinterpretq_u32_p128(packed)
}

#[expect(
    clippy::indexing_slicing,
    reason = "`Sha1.kernel_spec` proves every index in bounds"
)]
#[target_feature(enable = "sha2,aes")]
fn kernel(state: &mut [u32; 5], blocks: &[[u8; BLOCK_LEN]]) {
    let [first, second, third, fourth, mut e] = *state;
    let mut abcd = words(first, second, third, fourth);
    for block in blocks {
        let (abcd_in, e_in) = (abcd, e);
        let (quarters, _) = block.as_chunks::<16>();
        let mut m = [
            big_endian_words(&quarters[0]),
            big_endian_words(&quarters[1]),
            big_endian_words(&quarters[2]),
            big_endian_words(&quarters[3]),
        ];
        let [k0, k1, k2, k3] = K;
        (abcd, e) = quarter::<0>(abcd, e, &mut m, k0);
        (abcd, e) = quarter::<1>(abcd, e, &mut m, k1);
        (abcd, e) = quarter::<2>(abcd, e, &mut m, k2);
        (abcd, e) = quarter::<3>(abcd, e, &mut m, k3);
        abcd = vaddq_u32(abcd, abcd_in);
        e = e.wrapping_add(e_in);
    }
    *state = [
        vgetq_lane_u32::<0>(abcd),
        vgetq_lane_u32::<1>(abcd),
        vgetq_lane_u32::<2>(abcd),
        vgetq_lane_u32::<3>(abcd),
        e,
    ];
}

#[inline]
#[target_feature(enable = "sha2,aes")]
fn big_endian_words(quarter: &[u8; 16]) -> uint32x4_t {
    let octets = vreinterpretq_u8_p128(u128::from_le_bytes(*quarter));
    vreinterpretq_u32_u8(vrev32q_u8(octets))
}

#[inline]
#[target_feature(enable = "sha2")]
fn quarter<const PART: usize>(
    mut abcd: uint32x4_t,
    mut e: u32,
    m: &mut [uint32x4_t; 4],
    k: u32,
) -> (uint32x4_t, u32) {
    for group in 0..GROUPS_PER_QUARTER {
        let [m0, m1, m2, m3] = *m;
        let wk = vaddq_u32(m0, vdupq_n_u32(k));
        let next = vsha1h_u32(vgetq_lane_u32::<0>(abcd));
        abcd = match PART {
            0 => vsha1cq_u32(abcd, e, wk),
            2 => vsha1mq_u32(abcd, e, wk),
            _ => vsha1pq_u32(abcd, e, wk),
        };
        e = next;
        let scheduled = if PART * GROUPS_PER_QUARTER + group < SCHEDULED_GROUPS {
            vsha1su1q_u32(vsha1su0q_u32(m0, m1, m2), m3)
        } else {
            m0
        };
        *m = [m1, m2, m3, scheduled];
    }
    (abcd, e)
}
