#![forbid(unsafe_code)]

use core::fmt;
use core::hint::black_box;

use ct_wipe::Wipe;

use crate::compress::{BLOCK_BYTES, IV, State, compress};

pub const OUTPUT_BYTES_MAX: usize = 64;
pub const KEY_BYTES_MAX: usize = 64;
pub const BLOCK_LEN: usize = BLOCK_BYTES;

const ZEROS: [u8; BLOCK_BYTES] = [0; BLOCK_BYTES];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParamError {
    OutputLength,
    KeyLength,
}

impl fmt::Display for ParamError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::OutputLength => "a BLAKE2b output is 1 to 64 bytes",
            Self::KeyLength => "a BLAKE2b key is at most 64 bytes",
        })
    }
}

impl core::error::Error for ParamError {}

#[derive(Clone)]
pub struct Blake2b {
    h: State,
    counter: u128,
    buf: [u8; BLOCK_BYTES],
    buf_len: usize,
    out_len: usize,
}

impl fmt::Debug for Blake2b {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Blake2b")
            .field("out_len", &self.out_len)
            .finish_non_exhaustive()
    }
}

impl Blake2b {
    pub fn new(out_len: usize) -> Result<Self, ParamError> {
        Self::new_keyed(&[], out_len)
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "the key is checked to be at most the 128-byte block"
    )]
    pub fn new_keyed(key: &[u8], out_len: usize) -> Result<Self, ParamError> {
        if out_len == 0 || out_len > OUTPUT_BYTES_MAX {
            return Err(ParamError::OutputLength);
        }
        if key.len() > KEY_BYTES_MAX {
            return Err(ParamError::KeyLength);
        }
        let mut h = IV;
        h[0] ^= 0x0101_0000 ^ ((key.len() as u64) << 8) ^ out_len as u64;
        let mut hasher = Self {
            h,
            counter: 0,
            buf: [0; BLOCK_BYTES],
            buf_len: 0,
            out_len,
        };
        if !key.is_empty() {
            hasher.buf[..key.len()].copy_from_slice(key);
            hasher.buf_len = BLOCK_BYTES;
        }
        Ok(hasher)
    }

    pub fn out_len(&self) -> usize {
        self.out_len
    }

    pub fn update(&mut self, data: &[u8]) -> &mut Self {
        self.absorb_unwiped(data);
        crate::wipe::wipe_frames();
        self
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`take` is at most the buffer's free space and the data's length"
    )]
    #[inline(never)]
    fn absorb_unwiped(&mut self, data: &[u8]) {
        let mut data = data;
        if data.is_empty() {
            return;
        }
        if self.buf_len > 0 {
            let take = (BLOCK_BYTES - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];
            if data.is_empty() {
                return;
            }
            self.counter = self.counter.wrapping_add(BLOCK_BYTES as u128);
            compress(&mut self.h, &self.buf, self.counter, false);
            self.buf = [0; BLOCK_BYTES];
            self.buf_len = 0;
        }
        let (blocks, tail) = data.as_chunks::<BLOCK_BYTES>();
        let (blocks, last) = if tail.is_empty() {
            match blocks.split_last() {
                Some((last, blocks)) => (blocks, last.as_slice()),
                None => (blocks, tail),
            }
        } else {
            (blocks, tail)
        };
        for block in blocks {
            self.counter = self.counter.wrapping_add(BLOCK_BYTES as u128);
            compress(&mut self.h, block, self.counter, false);
        }
        self.buf[..last.len()].copy_from_slice(last);
        self.buf_len = last.len();
    }

    #[inline(never)]
    fn finish_unwiped(&self, out: &mut [u8]) {
        let mut h = self.h;
        let counter = self.counter.wrapping_add(self.buf_len as u128);
        compress(&mut h, &self.buf, counter, true);
        put_words(&h, out);
    }

    pub fn finalize_into(&self, out: &mut [u8]) -> Result<(), ParamError> {
        if out.len() != self.out_len {
            return Err(ParamError::OutputLength);
        }
        self.finish_unwiped(out);
        crate::wipe::wipe_short_frames();
        Ok(())
    }
}

fn put_words(h: &State, out: &mut [u8]) {
    let (whole, tail) = out.as_chunks_mut::<8>();
    let count = whole.len();
    for (bytes, word) in whole.iter_mut().zip(h) {
        *bytes = word.to_le_bytes();
    }
    if let Some(word) = h.get(count) {
        let word = word.to_le_bytes();
        let len = tail.len();
        tail.copy_from_slice(word.get(..len).unwrap_or_default());
    }
}

impl Drop for Blake2b {
    fn drop(&mut self) {
        self.h.wipe();
        self.buf.wipe();
    }
}

#[inline(never)]
pub fn blake2b(out: &mut [u8], key: &[u8], input: &[u8]) -> Result<(), ParamError> {
    if out.is_empty() || out.len() > OUTPUT_BYTES_MAX {
        return Err(ParamError::OutputLength);
    }
    if key.len() > KEY_BYTES_MAX {
        return Err(ParamError::KeyLength);
    }
    let mut h = oneshot_unwiped(out.len(), key, input);
    put_words(&h, out);
    h.wipe();
    crate::wipe::wipe_short_frames();
    Ok(())
}

#[inline(never)]
#[expect(
    clippy::indexing_slicing,
    reason = "the caller checked the key to be at most 64 of the block's 128 bytes"
)]
fn oneshot_unwiped(out_len: usize, key: &[u8], input: &[u8]) -> State {
    let mut h = IV;
    h[0] ^= 0x0101_0000 ^ ((key.len() as u64) << 8) ^ out_len as u64;
    let mut counter = 0u128;
    if !key.is_empty() {
        let mut block = *black_box(&ZEROS);
        block[..key.len()].copy_from_slice(key);
        counter = BLOCK_BYTES as u128;
        compress(&mut h, &block, counter, input.is_empty());
        if input.is_empty() {
            return h;
        }
    }
    let (blocks, tail) = input.as_chunks::<BLOCK_BYTES>();
    let (blocks, last) = match blocks.split_last() {
        Some((last, blocks)) if tail.is_empty() => (blocks, last.as_slice()),
        _ => (blocks, tail),
    };
    for block in blocks {
        counter = counter.wrapping_add(BLOCK_BYTES as u128);
        compress(&mut h, block, counter, false);
    }
    let mut block = *black_box(&ZEROS);
    block[..last.len()].copy_from_slice(last);
    counter = counter.wrapping_add(last.len() as u128);
    compress(&mut h, &block, counter, true);
    h
}

pub fn blake2b_512(input: &[u8]) -> [u8; 64] {
    let mut out = [0u8; 64];
    let hashed = blake2b(&mut out, &[], input);
    assert!(hashed.is_ok(), "64 bytes is a BLAKE2b output length");
    out
}

pub fn blake2b_mac_256(key: &[u8; KEY_BYTES_MAX], input: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    let hashed = blake2b(&mut out, key, input);
    assert!(
        hashed.is_ok(),
        "a 64-byte key and a 32-byte output are valid"
    );
    out
}
