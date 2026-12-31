#![forbid(unsafe_code)]

use crate::chunk::Output;
use crate::hasher::{Hasher, context_key, fill_from};
use crate::portable::{
    BLOCK_LEN, BLOCK_LEN_U32, CHUNK_END, CHUNK_LEN, CHUNK_START, Cv, DERIVE_KEY_MATERIAL, IV,
    KEY_LEN, KEYED_HASH, OUT_LEN, compress_cv, key_words, words,
};
use crate::wipe;

#[expect(
    clippy::indexing_slicing,
    reason = "`last` holds at most one block, which fits the buffer"
)]
#[inline(always)]
#[expect(clippy::inline_always, reason = "the block words stay in registers")]
pub(crate) fn single_chunk(input: &[u8], key: &Cv, flags: u32) -> Output {
    assert!(input.len() <= CHUNK_LEN, "the input fits in one chunk");
    let full_blocks = input.len().saturating_sub(1) / BLOCK_LEN;
    let (full, last) = input.split_at(full_blocks * BLOCK_LEN);
    let mut cv = *key;
    let mut start = CHUNK_START;
    for block in full.as_chunks::<BLOCK_LEN>().0 {
        cv = compress_cv(&cv, &words(block), 0, BLOCK_LEN_U32, flags | start);
        start = 0;
    }
    let mut buf = [0u8; BLOCK_LEN];
    buf[..last.len()].copy_from_slice(last);
    Output {
        cv,
        block: words(&buf),
        block_len: u32::try_from(last.len()).unwrap_or(BLOCK_LEN_U32),
        counter: 0,
        flags: flags | start | CHUNK_END,
    }
}

#[derive(Clone, Copy)]
enum Key<'a> {
    Iv,
    Bytes(&'a [u8; KEY_LEN]),
}

impl Key<'_> {
    #[inline(always)]
    #[expect(
        clippy::inline_always,
        reason = "the words go straight to the compression"
    )]
    fn words(self) -> Cv {
        match self {
            Self::Iv => IV,
            Self::Bytes(bytes) => key_words(bytes),
        }
    }
}

#[inline(always)]
#[expect(
    clippy::inline_always,
    reason = "each caller picks the path without a call"
)]
fn root(input: &[u8], key: Key<'_>, flags: u32) -> [u8; OUT_LEN] {
    if input.len() <= CHUNK_LEN {
        short_root(input, key, flags)
    } else {
        long_root(input, key, flags)
    }
}

#[inline(never)]
fn short_root(input: &[u8], key: Key<'_>, flags: u32) -> [u8; OUT_LEN] {
    single_chunk(input, &key.words(), flags).root_hash()
}

#[inline(never)]
fn long_root(input: &[u8], key: Key<'_>, flags: u32) -> [u8; OUT_LEN] {
    let mut hasher = Hasher::with_key(key.words(), flags);
    hasher.absorb(input);
    hasher.root_unwiped()
}

#[expect(
    clippy::inline_always,
    reason = "`wipe_stack` must run from the frame that called the compressions"
)]
#[inline(always)]
fn wipe_after(len: usize) {
    if len <= CHUNK_LEN {
        wipe::wipe_short_frames();
    } else {
        wipe::wipe_frames();
    }
}

#[inline]
pub fn hash(input: &[u8]) -> [u8; OUT_LEN] {
    let hash = root(input, Key::Iv, 0);
    wipe_after(input.len());
    hash
}

#[inline]
pub fn keyed_hash(key: &[u8; KEY_LEN], input: &[u8]) -> [u8; OUT_LEN] {
    let hash = root(input, Key::Bytes(key), KEYED_HASH);
    wipe_after(input.len());
    hash
}

#[inline]
pub fn derive_key(context: &str, material: &[u8]) -> [u8; OUT_LEN] {
    let context_key = context_key(context);
    let key = root(material, Key::Bytes(&context_key), DERIVE_KEY_MATERIAL);
    if context.len() <= CHUNK_LEN {
        wipe_after(material.len());
    } else {
        wipe::wipe_frames();
    }
    key
}

pub fn hash_xof(input: &[u8], out: &mut [u8]) {
    xof_root(input, out);
    wipe::wipe_frames();
}

#[inline(never)]
fn xof_root(input: &[u8], out: &mut [u8]) {
    if input.len() <= CHUNK_LEN {
        fill_from(&single_chunk(input, &IV, 0), 0, out);
    } else {
        let mut hasher = Hasher::new();
        hasher.absorb(input);
        fill_from(&hasher.final_output(), 0, out);
    }
}
