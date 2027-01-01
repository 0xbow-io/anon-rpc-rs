#![forbid(unsafe_code)]

use crate::chunk::{ChunkState, Output};
use crate::hasher::{Hasher, fill_from};
use crate::kernel;
use crate::portable::{
    BLOCK_LEN, BLOCK_LEN_U32, CHUNK_END, CHUNK_LEN, CHUNK_START, Cv, DERIVE_KEY_CONTEXT,
    DERIVE_KEY_MATERIAL, IV, KEY_LEN, KEYED_HASH, OUT_LEN, compress_cv, key_words, parent_words,
    words,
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

pub(crate) const TREE_CHUNKS_MAX: usize = 16;

#[expect(
    clippy::indexing_slicing,
    reason = "`count` starts at the input's chunks, at most TREE_CHUNKS_MAX, and only falls"
)]
fn tree_root(input: &[u8], key: &Cv, flags: u32) -> Output {
    let mut count = input.len().div_ceil(CHUNK_LEN);
    assert!(
        (2..=TREE_CHUNKS_MAX).contains(&count),
        "an input of 2 to 16 chunks"
    );
    let (whole, tail) = input.as_chunks::<CHUNK_LEN>();
    let mut cvs = [[0u32; 8]; TREE_CHUNKS_MAX];
    kernel::hash_chunks(whole, key, 0, flags, &mut cvs[..whole.len()]);
    if !tail.is_empty() {
        let mut last = ChunkState::new(key, whole.len() as u64, flags);
        last.update(tail);
        cvs[whole.len()] = last.output().chaining_value();
    }
    let mut parents = [[0u32; 16]; TREE_CHUNKS_MAX / 2];
    // Bound: each pass pairs `count` values, at most TREE_CHUNKS_MAX, down to half, rounded up.
    while count > 2 {
        let pairs = count / 2;
        for (words, pair) in parents.iter_mut().zip(cvs[..count].as_chunks::<2>().0) {
            *words = parent_words(&pair[0], &pair[1]);
        }
        let odd = cvs[count - 1];
        kernel::hash_parents(&parents[..pairs], key, flags, &mut cvs[..pairs]);
        if count % 2 == 1 {
            cvs[pairs] = odd;
        }
        count = count.div_ceil(2);
    }
    Output::parent(&cvs[0], &cvs[1], key, flags)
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
    } else if input.len() <= TREE_CHUNKS_MAX * CHUNK_LEN {
        tree_hash(input, key, flags)
    } else {
        long_root(input, key, flags)
    }
}

#[inline(never)]
fn tree_hash(input: &[u8], key: Key<'_>, flags: u32) -> [u8; OUT_LEN] {
    tree_root(input, &key.words(), flags).root_hash()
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
        wipe::frames::<{ wipe::CHUNK_FRAMES }>();
    } else if len <= TREE_CHUNKS_MAX * CHUNK_LEN {
        wipe::frames::<{ wipe::TREE_FRAMES }>();
    } else {
        wipe::frames::<{ wipe::HASHER_FRAMES }>();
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

pub(crate) fn context_key(context: &str) -> [u8; KEY_LEN] {
    let bytes = context.as_bytes();
    let key = root(bytes, Key::Iv, DERIVE_KEY_CONTEXT);
    if bytes.len() > CHUNK_LEN {
        wipe_after(bytes.len());
    }
    key
}

#[inline]
pub fn derive_key(context: &str, material: &[u8]) -> [u8; OUT_LEN] {
    let context_key = context_key(context);
    let key = root(material, Key::Bytes(&context_key), DERIVE_KEY_MATERIAL);
    wipe_after(material.len());
    key
}

pub fn hash_xof(input: &[u8], out: &mut [u8]) {
    if input.len() <= TREE_CHUNKS_MAX * CHUNK_LEN {
        xof_root(input, out);
        wipe::frames::<{ wipe::TREE_FRAMES }>();
    } else {
        long_xof(input, out);
        wipe::frames::<{ wipe::HASHER_FRAMES }>();
    }
}

#[inline(never)]
fn xof_root(input: &[u8], out: &mut [u8]) {
    let output = if input.len() <= CHUNK_LEN {
        single_chunk(input, &IV, 0)
    } else {
        tree_root(input, &IV, 0)
    };
    fill_from(&output, 0, out);
}

#[inline(never)]
fn long_xof(input: &[u8], out: &mut [u8]) {
    let mut hasher = Hasher::new();
    hasher.absorb(input);
    fill_from(&hasher.final_output(), 0, out);
}
