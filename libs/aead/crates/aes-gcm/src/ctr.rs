use ct_wipe::Wipe;

use crate::aes::{Aes, Backend, Block};

const BATCH_BLOCKS: usize = 4;
const BATCH_BYTES: usize = BATCH_BLOCKS * 16;

const _: () = assert!(BATCH_BYTES == 64);

/// AES in counter mode (SP 800-38A section 6.5) with a 128-bit big-endian
/// counter that wraps modulo 2^128, as Tor's relay cell encryption uses it.
pub struct Ctr {
    aes: Aes,
    counter: u128,
    keystream: [u8; BATCH_BYTES],
    used: usize,
}

impl Ctr {
    /// A keystream under `key`, 16 or 32 bytes, starting at counter block `iv`.
    ///
    /// # Panics
    ///
    /// Panics when `key` is neither 16 nor 32 bytes.
    pub fn new(key: &[u8], iv: &[u8; 16]) -> Self {
        assert!(key.len() == 16 || key.len() == 32);
        Self {
            aes: Aes::new(key, Backend::detect()),
            counter: u128::from_be_bytes(*iv),
            keystream: [0; BATCH_BYTES],
            used: BATCH_BYTES,
        }
    }

    /// XOR the next `data.len()` bytes of keystream into `data`.
    pub fn apply(&mut self, data: &mut [u8]) {
        for byte in data {
            if self.used == BATCH_BYTES {
                self.refill();
            }
            assert!(self.used < BATCH_BYTES);
            if let Some(key) = self.keystream.get(self.used) {
                *byte ^= key;
            }
            self.used += 1;
        }
    }

    fn refill(&mut self) {
        let mut blocks: [Block; BATCH_BLOCKS] = [[0; 16]; BATCH_BLOCKS];
        for block in &mut blocks {
            *block = self.counter.to_be_bytes();
            self.counter = self.counter.wrapping_add(1);
        }
        self.aes.encrypt4(&mut blocks);
        for (chunk, block) in self.keystream.as_chunks_mut::<16>().0.iter_mut().zip(&blocks) {
            *chunk = *block;
        }
        blocks.wipe();
        self.used = 0;
    }
}

impl Drop for Ctr {
    fn drop(&mut self) {
        self.keystream.wipe();
        self.counter = 0;
    }
}
