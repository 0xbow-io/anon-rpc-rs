use core::arch::aarch64::{
    uint32x4_t, vaddq_u32, vcombine_u32, vcreate_u32, vdupq_n_u32, vgetq_lane_u32, vsha1cq_u32,
    vsha1h_u32, vsha1mq_u32, vsha1pq_u32, vsha1su0q_u32, vsha1su1q_u32,
};

use crate::{BLOCK_LEN, K};

const GROUPS_PER_QUARTER: usize = 5;
const SCHEDULED_GROUPS: usize = 16;

const _: () = assert!(4 * GROUPS_PER_QUARTER * 4 == 80);

#[inline]
pub(crate) fn available() -> bool {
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
pub(crate) fn compress(state: &mut [u32; 5], blocks: &[[u8; BLOCK_LEN]]) {
    assert!(available(), "the CPU has FEAT_SHA1");
    // SAFETY: `available` holds, so the CPU has Rust's `sha2` feature, which covers FEAT_SHA1;
    // `neon` is in the build (the `cfg` on `mod aarch64`). `kernel` takes plain references and
    // reads no memory through pointers.
    unsafe { kernel(state, blocks) }
}

#[target_feature(enable = "sha2")]
fn words(a: u32, b: u32, c: u32, d: u32) -> uint32x4_t {
    let low = u64::from(a) | (u64::from(b) << 32);
    let high = u64::from(c) | (u64::from(d) << 32);
    vcombine_u32(vcreate_u32(low), vcreate_u32(high))
}

#[target_feature(enable = "sha2")]
fn kernel(state: &mut [u32; 5], blocks: &[[u8; BLOCK_LEN]]) {
    let [first, second, third, fourth, mut e] = *state;
    let mut abcd = words(first, second, third, fourth);
    for block in blocks {
        let (abcd_in, e_in) = (abcd, e);
        let [
            w0,
            w1,
            w2,
            w3,
            w4,
            w5,
            w6,
            w7,
            w8,
            w9,
            w10,
            w11,
            w12,
            w13,
            w14,
            w15,
        ] = block.as_chunks::<4>().0
        else {
            return;
        };
        let be = |bytes: &[u8; 4]| u32::from_be_bytes(*bytes);
        let mut m = [
            words(be(w0), be(w1), be(w2), be(w3)),
            words(be(w4), be(w5), be(w6), be(w7)),
            words(be(w8), be(w9), be(w10), be(w11)),
            words(be(w12), be(w13), be(w14), be(w15)),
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
