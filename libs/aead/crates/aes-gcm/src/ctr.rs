use ct_wipe::Wipe;

use crate::aes::{Aes, Backend, Block};

const BATCH_BLOCKS: usize = 4;
const BATCH_BYTES: usize = BATCH_BLOCKS * 16;

const _: () = assert!(BATCH_BYTES == 64);

pub struct Ctr {
    aes: Aes,
    counter: u128,
    keystream: [u8; BATCH_BYTES],
    used: usize,
}

impl Ctr {
    pub fn new(key: &[u8], iv: &[u8; 16]) -> Self {
        assert!(key.len() == 16 || key.len() == 32);
        Self {
            aes: Aes::new(key, Backend::detect()),
            counter: u128::from_be_bytes(*iv),
            keystream: [0; BATCH_BYTES],
            used: BATCH_BYTES,
        }
    }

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
