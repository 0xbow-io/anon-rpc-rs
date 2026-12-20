#![no_std]
#![deny(
    unsafe_op_in_unsafe_fn,
    clippy::missing_safety_doc,
    clippy::multiple_unsafe_ops_per_block,
    clippy::undocumented_unsafe_blocks
)]
#![cfg_attr(
    not(test),
    deny(
        clippy::expect_used,
        clippy::get_unwrap,
        clippy::indexing_slicing,
        clippy::panic,
        clippy::todo,
        clippy::unimplemented,
        clippy::unreachable,
        clippy::unwrap_used,
    )
)]

#[cfg(all(
    target_arch = "aarch64",
    target_feature = "neon",
    not(all(target_feature = "sha2", target_feature = "aes")),
    feature = "std"
))]
extern crate std;

#[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
#[expect(
    unsafe_code,
    reason = "a #[target_feature] kernel needs an unsafe call from code without the attribute"
)]
mod aarch64;
#[cfg(all(kani, target_arch = "aarch64", target_feature = "neon"))]
mod proofs;

pub const BLOCK_LEN: usize = 64;
pub const DIGEST_LEN: usize = 20;
const LENGTH_LEN: usize = 8;
const IV: [u32; 5] = [
    0x6745_2301,
    0xefcd_ab89,
    0x98ba_dcfe,
    0x1032_5476,
    0xc3d2_e1f0,
];
const K: [u32; 4] = [0x5a82_7999, 0x6ed9_eba1, 0x8f1b_bcdc, 0xca62_c1d6];
const ROUNDS: usize = 80;
const ROUNDS_PER_PART: usize = 20;

const _: () = assert!(DIGEST_LEN == IV.len() * 4);
const _: () = assert!(LENGTH_LEN < BLOCK_LEN);
const _: () = assert!(ROUNDS == K.len() * ROUNDS_PER_PART);

#[derive(Clone, Debug)]
pub struct Sha1 {
    state: [u32; 5],
    block: [u8; BLOCK_LEN],
    bytes: [u32; 2],
    #[cfg(feature = "fuzz")]
    portable_only: bool,
}

impl Default for Sha1 {
    fn default() -> Self {
        Self::new()
    }
}

impl Sha1 {
    pub const fn new() -> Self {
        Self {
            state: IV,
            block: [0; BLOCK_LEN],
            bytes: [0; 2],
            #[cfg(feature = "fuzz")]
            portable_only: false,
        }
    }

    #[cfg(feature = "fuzz")]
    pub const fn new_portable() -> Self {
        let mut hash = Self::new();
        hash.portable_only = true;
        hash
    }

    #[expect(clippy::cast_possible_truncation, reason = "the remainder is below 64")]
    const fn used(&self) -> usize {
        (self.bytes[0] % BLOCK_LEN as u32) as usize
    }

    const fn length(&self) -> u64 {
        (self.bytes[0] as u64) | ((self.bytes[1] as u64) << 32)
    }

    fn compress_blocks(&mut self, blocks: Option<&[[u8; BLOCK_LEN]]>) {
        #[cfg(feature = "fuzz")]
        let kernel = !self.portable_only;
        #[cfg(not(feature = "fuzz"))]
        let kernel = true;
        let blocks = blocks.unwrap_or(core::slice::from_ref(&self.block));
        compress(&mut self.state, blocks, kernel);
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`Sha1.update_spec` proves every range in bounds"
    )]
    #[expect(
        clippy::cast_possible_truncation,
        reason = "the length is kept as its low and high 32 bits"
    )]
    pub fn update(&mut self, mut data: &[u8]) {
        let used = self.used();
        let length = self.length().wrapping_add(data.len() as u64);
        self.bytes = [length as u32, (length >> 32) as u32];
        if used > 0 {
            let taken = data.len().min(BLOCK_LEN - used);
            let (head, tail) = data.split_at(taken);
            self.block[used..used + taken].copy_from_slice(head);
            data = tail;
            if used + taken < BLOCK_LEN {
                return;
            }
            self.compress_blocks(None);
        }
        let (whole, rest) = data.as_chunks::<BLOCK_LEN>();
        self.compress_blocks(Some(whole));
        let mut block = [0; BLOCK_LEN];
        block[..rest.len()].copy_from_slice(rest);
        self.block = block;
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`Sha1.finalize_spec` proves every index and range in bounds"
    )]
    pub fn finalize(mut self) -> [u8; DIGEST_LEN] {
        let used = self.used();
        let bits = self.length().wrapping_mul(8).to_be_bytes();
        self.block[used] = 0x80;
        if used < BLOCK_LEN - LENGTH_LEN {
            self.block[BLOCK_LEN - LENGTH_LEN..].copy_from_slice(&bits);
            self.compress_blocks(None);
        } else {
            let mut last = [self.block, [0; BLOCK_LEN]];
            last[1][BLOCK_LEN - LENGTH_LEN..].copy_from_slice(&bits);
            self.compress_blocks(Some(&last));
        }
        let mut out = [0; DIGEST_LEN];
        let mut i = 0;
        // Bound: one iteration for each of the five words of the hash value.
        while i < IV.len() {
            out[4 * i..4 * i + 4].copy_from_slice(&self.state[i].to_be_bytes());
            i += 1;
        }
        out
    }
}

pub fn sha1(data: &[u8]) -> [u8; DIGEST_LEN] {
    let mut hash = Sha1::new();
    hash.update(data);
    hash.finalize()
}

fn compress(state: &mut [u32; 5], blocks: &[[u8; BLOCK_LEN]], kernel: bool) {
    #[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
    if kernel && aarch64::available() {
        aarch64::compress(state, blocks);
        return;
    }
    #[cfg(not(all(target_arch = "aarch64", target_feature = "neon")))]
    let _ = kernel;
    for block in blocks {
        portable(state, block);
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "`Sha1.portable_spec` proves every index in bounds"
)]
fn portable(state: &mut [u32; 5], block: &[u8; BLOCK_LEN]) {
    let mut w = [0u32; ROUNDS];
    let mut t = 0;
    // Bound: one iteration for each of the 16 words of the block.
    while t < 16 {
        w[t] = u32::from_be_bytes([
            block[4 * t],
            block[4 * t + 1],
            block[4 * t + 2],
            block[4 * t + 3],
        ]);
        t += 1;
    }
    // Bound: the 64 expanded schedule words of FIPS 180-4 section 6.1.2.
    while t < ROUNDS {
        w[t] = (w[t - 16] ^ w[t - 14] ^ w[t - 8] ^ w[t - 3]).rotate_left(1);
        t += 1;
    }
    let mut working = *state;
    rounds::<0>(&mut working, &w);
    rounds::<1>(&mut working, &w);
    rounds::<2>(&mut working, &w);
    rounds::<3>(&mut working, &w);
    let mut i = 0;
    // Bound: one iteration for each of the five words of the hash value.
    while i < IV.len() {
        state[i] = state[i].wrapping_add(working[i]);
        i += 1;
    }
}

#[expect(
    clippy::many_single_char_names,
    reason = "FIPS 180-4 names the working variables a to e"
)]
#[expect(
    clippy::indexing_slicing,
    reason = "`Sha1.rounds_spec` proves every index in bounds"
)]
fn rounds<const PART: usize>(working: &mut [u32; 5], w: &[u32; ROUNDS]) {
    let [mut a, mut b, mut c, mut d, mut e] = *working;
    let [k0, k1, k2, k3] = K;
    let mut t = PART * ROUNDS_PER_PART;
    // Bound: one iteration for each of the 20 rounds of this part.
    while t < (PART + 1) * ROUNDS_PER_PART {
        let (f, k) = match PART {
            0 => ((b & c) | (!b & d), k0),
            1 => (b ^ c ^ d, k1),
            2 => ((b & c) | (b & d) | (c & d), k2),
            _ => (b ^ c ^ d, k3),
        };
        let temp = a
            .rotate_left(5)
            .wrapping_add(f)
            .wrapping_add(e)
            .wrapping_add(k)
            .wrapping_add(w[t]);
        (e, d, c, b, a) = (d, c, b.rotate_left(30), a, temp);
        t += 1;
    }
    *working = [a, b, c, d, e];
}
