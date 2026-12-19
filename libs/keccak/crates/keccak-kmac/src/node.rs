#![forbid(unsafe_code)]

use crate::permutation::{LANES, State};
use crate::wipe::{wipe, wipe_digest};

#[inline(never)]
pub(crate) fn keccak256_64(data: &[u8; 64]) -> [u8; 32] {
    let mut lanes = padded_block(data);
    let mut digest = lanes_0_to_3(&mut lanes);
    wipe(&mut lanes);
    let out = digest_bytes(&digest);
    wipe_digest(&mut digest);
    out
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `padded_block_eq` proves every index in range"
)]
fn padded_block(data: &[u8; 64]) -> State {
    let mut lanes = [0; LANES];
    let mut i = 0;
    // Bound: the eight lanes of the message.
    while i < 8 {
        let j = 8 * i;
        lanes[i] = u64::from_le_bytes([
            data[j],
            data[j + 1],
            data[j + 2],
            data[j + 3],
            data[j + 4],
            data[j + 5],
            data[j + 6],
            data[j + 7],
        ]);
        i += 1;
    }
    lanes[8] = 0x01;
    lanes[16] = 0x80 << 56;
    lanes
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `digest_bytes_eq` proves every index in range"
)]
fn digest_bytes(digest: &[u64; 4]) -> [u8; 32] {
    let mut out = [0; 32];
    let mut i = 0;
    // Bound: the four lanes of the digest.
    while i < 4 {
        let b = digest[i].to_le_bytes();
        let j = 8 * i;
        out[j] = b[0];
        out[j + 1] = b[1];
        out[j + 2] = b[2];
        out[j + 3] = b[3];
        out[j + 4] = b[4];
        out[j + 5] = b[5];
        out[j + 6] = b[6];
        out[j + 7] = b[7];
        i += 1;
    }
    out
}

#[inline]
fn lanes_0_to_3(s: &mut State) -> [u64; 4] {
    #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
    if crate::simd::neon::sha3_available() {
        return crate::simd::neon::keccak_f1600_lanes_0_to_3_sha3(s);
    }
    crate::scalar::keccak_f1600_lanes_0_to_3(s)
}
