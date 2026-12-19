use ct_wipe::Wipe;

use crate::aes::{Aes, Backend, Block};

const BLOCK_BYTES: usize = 16;
const BATCH_BLOCKS: usize = 4;
const BATCH_BYTES: usize = BATCH_BLOCKS * BLOCK_BYTES;
#[cfg(target_arch = "aarch64")]
const LOW_WORD_BLOCKS: u128 = 1 << 32;

const _: () = assert!(BATCH_BYTES == 64);
const _: () = assert!(BATCH_BYTES.is_multiple_of(BLOCK_BYTES));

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

    pub fn accelerated(&self) -> bool {
        self.aes.backend() != Backend::Portable
    }

    pub fn apply(&mut self, data: &mut [u8]) {
        let data = self.xor_cached(data);
        let whole_len = data.len() - data.len() % BATCH_BYTES;
        let (whole, tail) = data.split_at_mut(whole_len);
        self.bulk(whole);
        if !tail.is_empty() {
            self.refill();
            let rest = self.xor_cached(tail);
            assert_eq!(rest.len(), 0);
        }
    }

    fn xor_cached<'a>(&mut self, data: &'a mut [u8]) -> &'a mut [u8] {
        assert!(self.used <= BATCH_BYTES);
        let cached = self.keystream.get(self.used..).unwrap_or_default();
        let take = cached.len().min(data.len());
        let (head, rest) = data.split_at_mut(take);
        xor(head, cached);
        self.used += take;
        rest
    }

    fn bulk(&mut self, data: &mut [u8]) {
        assert!(data.len().is_multiple_of(BATCH_BYTES));
        assert!(self.used == BATCH_BYTES || data.is_empty());
        #[cfg(target_arch = "aarch64")]
        if self.aes.backend() == Backend::Armv8 {
            self.bulk_gctr(data);
            return;
        }
        for chunk in data.as_chunks_mut::<BATCH_BYTES>().0 {
            let mut blocks = self.next_blocks();
            self.aes.encrypt4(&mut blocks);
            xor(chunk, blocks.as_flattened());
            blocks.wipe();
        }
    }

    #[cfg(target_arch = "aarch64")]
    fn bulk_gctr(&mut self, data: &mut [u8]) {
        let mut rest = data;
        // Bound: each turn consumes the blocks up to the next wrap of the counter's low 32
        // bits, at least one block, and a slice holds fewer than 2^60 blocks.
        while !rest.is_empty() {
            let low = self.counter % LOW_WORD_BLOCKS;
            let before_wrap = LOW_WORD_BLOCKS - low;
            let blocks = (rest.len() / BLOCK_BYTES) as u128;
            let run = blocks.min(before_wrap);
            let run_len = usize::try_from(run).unwrap_or(usize::MAX) * BLOCK_BYTES;
            let (now, later) = rest.split_at_mut(run_len.min(rest.len()));
            let j0 = (self.counter - low) | (low.wrapping_sub(1) % LOW_WORD_BLOCKS);
            let pad = self.aes.gctr(&j0.to_be_bytes(), now);
            assert!(pad.is_some());
            if let Some(mut pad) = pad {
                pad.wipe();
            }
            self.counter = self.counter.wrapping_add(run);
            rest = later;
        }
    }

    fn next_blocks(&mut self) -> [Block; BATCH_BLOCKS] {
        let mut blocks: [Block; BATCH_BLOCKS] = [[0; 16]; BATCH_BLOCKS];
        for block in &mut blocks {
            *block = self.counter.to_be_bytes();
            self.counter = self.counter.wrapping_add(1);
        }
        blocks
    }

    fn refill(&mut self) {
        let mut blocks = self.next_blocks();
        self.aes.encrypt4(&mut blocks);
        self.keystream.copy_from_slice(blocks.as_flattened());
        blocks.wipe();
        self.used = 0;
    }
}

fn xor(data: &mut [u8], keystream: &[u8]) {
    assert!(data.len() <= keystream.len());
    for (byte, key) in data.iter_mut().zip(keystream) {
        *byte ^= key;
    }
}

impl Drop for Ctr {
    fn drop(&mut self) {
        self.keystream.wipe();
        self.counter = 0;
    }
}
