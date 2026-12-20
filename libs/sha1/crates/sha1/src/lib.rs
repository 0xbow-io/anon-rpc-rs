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
    not(target_feature = "sha2"),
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

const _: () = assert!(DIGEST_LEN == IV.len() * 4);
const _: () = assert!(LENGTH_LEN < BLOCK_LEN);

#[derive(Clone, Debug)]
pub struct Sha1 {
    state: [u32; 5],
    block: [u8; BLOCK_LEN],
    used: usize,
    bytes: u64,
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
            used: 0,
            bytes: 0,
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

    fn compress(&mut self, blocks: Option<&[[u8; BLOCK_LEN]]>) {
        #[cfg(feature = "fuzz")]
        let kernel = !self.portable_only;
        #[cfg(not(feature = "fuzz"))]
        let kernel = true;
        let blocks = blocks.unwrap_or(core::slice::from_ref(&self.block));
        compress(&mut self.state, blocks, kernel);
    }

    pub fn update(&mut self, mut data: &[u8]) {
        assert!(self.used < BLOCK_LEN);
        self.bytes = self.bytes.wrapping_add(data.len() as u64);
        if self.used > 0 {
            let taken = data.len().min(BLOCK_LEN - self.used);
            let (head, tail) = data.split_at(taken);
            if let Some(slot) = self.block.get_mut(self.used..self.used + taken) {
                slot.copy_from_slice(head);
            }
            self.used += taken;
            data = tail;
            if self.used < BLOCK_LEN {
                return;
            }
            self.compress(None);
            self.used = 0;
        }
        let (whole, rest) = data.as_chunks::<BLOCK_LEN>();
        self.compress(Some(whole));
        if let Some(slot) = self.block.get_mut(..rest.len()) {
            slot.copy_from_slice(rest);
        }
        self.used = rest.len();
        assert!(self.used < BLOCK_LEN);
    }

    pub fn finalize(mut self) -> [u8; DIGEST_LEN] {
        let bits = self.bytes.wrapping_mul(8).to_be_bytes();
        let mut padding = [0u8; BLOCK_LEN + LENGTH_LEN];
        let pad_len = if self.used < BLOCK_LEN - LENGTH_LEN {
            BLOCK_LEN - LENGTH_LEN - self.used
        } else {
            2 * BLOCK_LEN - LENGTH_LEN - self.used
        };
        if let Some(first) = padding.first_mut() {
            *first = 0x80;
        }
        let total = pad_len + LENGTH_LEN;
        if let Some(length) = padding.get_mut(pad_len..total) {
            length.copy_from_slice(&bits);
        }
        self.update(padding.get(..total).unwrap_or(&[]));
        assert_eq!(self.used, 0);
        let mut out = [0; DIGEST_LEN];
        for (chunk, word) in out.as_chunks_mut::<4>().0.iter_mut().zip(self.state) {
            *chunk = word.to_be_bytes();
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

fn portable(state: &mut [u32; 5], block: &[u8; BLOCK_LEN]) {
    let mut w = [0u32; 80];
    for (word, bytes) in w.iter_mut().zip(block.as_chunks::<4>().0) {
        *word = u32::from_be_bytes(*bytes);
    }
    let mut t = 16;
    // Bound: the 64 expanded schedule words of FIPS 180-4 section 6.1.2.
    while t < 80 {
        let next = w.get(t - 3).copied().unwrap_or(0)
            ^ w.get(t - 8).copied().unwrap_or(0)
            ^ w.get(t - 14).copied().unwrap_or(0)
            ^ w.get(t - 16).copied().unwrap_or(0);
        if let Some(word) = w.get_mut(t) {
            *word = next.rotate_left(1);
        }
        t += 1;
    }
    let mut working = *state;
    let [first, second, third, fourth] = w.as_chunks::<20>().0 else {
        return;
    };
    rounds::<0>(&mut working, first);
    rounds::<1>(&mut working, second);
    rounds::<2>(&mut working, third);
    rounds::<3>(&mut working, fourth);
    for (word, add) in state.iter_mut().zip(working) {
        *word = word.wrapping_add(add);
    }
}

#[expect(
    clippy::many_single_char_names,
    reason = "FIPS 180-4 names the working variables a to e"
)]
fn rounds<const PART: usize>(working: &mut [u32; 5], w: &[u32; 20]) {
    let [mut a, mut b, mut c, mut d, mut e] = *working;
    let [k0, k1, k2, k3] = K;
    for w in w {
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
            .wrapping_add(*w);
        (e, d, c, b, a) = (d, c, b.rotate_left(30), a, temp);
    }
    *working = [a, b, c, d, e];
}
