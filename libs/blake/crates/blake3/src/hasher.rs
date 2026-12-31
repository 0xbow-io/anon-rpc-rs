#![forbid(unsafe_code)]

use core::fmt;

use ct_wipe::Wipe;

use crate::chunk::{ChunkState, Output};
use crate::kernel;
use crate::portable::{
    BLOCK_LEN, CHUNK_LEN, Cv, DERIVE_KEY_CONTEXT, DERIVE_KEY_MATERIAL, IV, KEY_LEN, KEYED_HASH,
    OUT_LEN, block_bytes, key_words, parent_words,
};
use crate::wipe;

pub const CV_STACK_MAX: usize = 54;

pub const SUBTREE_CHUNKS_MAX: usize = 16;

pub const OUTPUT_BYTES_MAX: u64 = u64::MAX;

#[derive(Clone)]
pub struct Hasher {
    key: Cv,
    flags: u32,
    chunk: ChunkState,
    stack: Option<[Cv; CV_STACK_MAX]>,
    stack_len: usize,
    stack_peak: usize,
}

impl fmt::Debug for Hasher {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Hasher").finish_non_exhaustive()
    }
}

impl Default for Hasher {
    fn default() -> Self {
        Self::new()
    }
}

impl Hasher {
    #[inline]
    pub(crate) fn with_key(key: Cv, flags: u32) -> Self {
        Self {
            key,
            flags,
            chunk: ChunkState::new(&key, 0, flags),
            stack: None,
            stack_len: 0,
            stack_peak: 0,
        }
    }

    #[inline]
    pub fn new() -> Self {
        Self::with_key(IV, 0)
    }

    #[inline]
    pub fn new_keyed(key: &[u8; KEY_LEN]) -> Self {
        Self::with_key(key_words(key), KEYED_HASH)
    }

    pub fn new_derive_key(context: &str) -> Self {
        let hasher = Self::derived_unwiped(context);
        wipe::wipe_frames();
        hasher
    }

    #[inline(never)]
    fn derived_unwiped(context: &str) -> Self {
        Self::with_key(key_words(&context_key(context)), DERIVE_KEY_MATERIAL)
    }

    pub fn update(&mut self, input: &[u8]) -> &mut Self {
        if input.len() <= CHUNK_LEN - self.chunk.len() {
            let before = (self.chunk.blocks_compressed(), self.stack_len);
            self.buffer_unwiped(input);
            if (self.chunk.blocks_compressed(), self.stack_len) != before {
                wipe::wipe_short_frames();
            }
        } else {
            self.absorb(input);
            wipe::wipe_frames();
        }
        self
    }

    #[inline(never)]
    fn buffer_unwiped(&mut self, input: &[u8]) {
        let fresh = self.chunk.len() == 0;
        self.chunk.update(input);
        if fresh && !input.is_empty() {
            self.merge_cv_stack(self.chunk.counter());
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`take` and each subtree's length are at most the input's length"
    )]
    #[inline(never)]
    pub(crate) fn absorb(&mut self, input: &[u8]) {
        let mut input = input;
        if self.chunk.len() > 0 {
            let take = (CHUNK_LEN - self.chunk.len()).min(input.len());
            self.chunk.update(&input[..take]);
            input = &input[take..];
            if input.is_empty() {
                return;
            }
            let counter = self.chunk.counter();
            let cv = self.chunk.output().chaining_value();
            self.push_cv(&cv, counter);
            self.chunk = ChunkState::new(&self.key, counter + 1, self.flags);
        }
        // Bound: each pass consumes at least one chunk of `input`.
        while input.len() > CHUNK_LEN {
            let counter = self.chunk.counter();
            let chunks = subtree_chunks(input.len(), counter);
            let (subtree, rest) = input.split_at(chunks * CHUNK_LEN);
            if chunks == 1 {
                let mut cv = [[0; 8]; 1];
                kernel::hash_chunks(
                    subtree.as_chunks().0,
                    &self.key,
                    counter,
                    self.flags,
                    &mut cv,
                );
                self.push_cv(&cv[0], counter);
            } else {
                let [left, right] = subtree_halves(subtree, &self.key, counter, self.flags);
                self.push_cv(&left, counter);
                self.push_cv(&right, counter + (chunks / 2) as u64);
            }
            self.chunk = ChunkState::new(&self.key, counter + chunks as u64, self.flags);
            input = rest;
        }
        if !input.is_empty() {
            self.chunk.update(input);
            self.merge_cv_stack(self.chunk.counter());
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`stack_len` stays within 2 and `CV_STACK_MAX` where it indexes"
    )]
    fn merge_cv_stack(&mut self, chunks: u64) {
        let target = chunks.count_ones() as usize;
        let Some(stack) = self.stack.as_mut() else {
            return;
        };
        // Bound: each pass removes one entry from a stack of at most CV_STACK_MAX.
        while self.stack_len > target {
            let right = stack[self.stack_len - 1];
            let left = stack[self.stack_len - 2];
            stack[self.stack_len - 2] =
                Output::parent(&left, &right, &self.key, self.flags).chaining_value();
            self.stack_len -= 1;
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "the assertion keeps `stack_len` below `CV_STACK_MAX`"
    )]
    fn push_cv(&mut self, cv: &Cv, chunks: u64) {
        self.merge_cv_stack(chunks);
        assert!(
            self.stack_len < CV_STACK_MAX,
            "an input below 2^64 bytes needs at most 54 chaining values"
        );
        let stack = self.stack.get_or_insert([[0; 8]; CV_STACK_MAX]);
        stack[self.stack_len] = *cv;
        self.stack_len += 1;
        self.stack_peak = self.stack_peak.max(self.stack_len);
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`remaining` stays at most `stack_len`, and two entries exist when the chunk is empty"
    )]
    pub(crate) fn final_output(&self) -> Output {
        let stack = match &self.stack {
            Some(stack) if self.stack_len > 0 => stack,
            _ => return self.chunk.output(),
        };
        let mut remaining = self.stack_len;
        let mut output = if self.chunk.len() > 0 {
            self.chunk.output()
        } else {
            assert!(remaining >= 2, "an empty chunk follows a pushed pair");
            remaining -= 2;
            Output::parent(
                &stack[remaining],
                &stack[remaining + 1],
                &self.key,
                self.flags,
            )
        };
        // Bound: each pass consumes one of at most CV_STACK_MAX entries.
        while remaining > 0 {
            remaining -= 1;
            let cv = output.chaining_value();
            output = Output::parent(&stack[remaining], &cv, &self.key, self.flags);
        }
        output
    }

    pub fn finalize(&self) -> [u8; OUT_LEN] {
        let hash = self.root_unwiped();
        if self.stack_len == 0 {
            wipe::wipe_short_frames();
        } else {
            wipe::wipe_frames();
        }
        hash
    }

    #[inline(never)]
    pub(crate) fn root_unwiped(&self) -> [u8; OUT_LEN] {
        self.final_output().root_hash()
    }

    pub fn finalize_xof(&self) -> OutputReader {
        let reader = self.reader_unwiped();
        wipe::wipe_frames();
        reader
    }

    #[inline(never)]
    fn reader_unwiped(&self) -> OutputReader {
        OutputReader {
            output: self.final_output(),
            position: 0,
        }
    }

    pub fn reset(&mut self) -> &mut Self {
        self.wipe_state();
        self.chunk = ChunkState::new(&self.key, 0, self.flags);
        self
    }

    pub fn count(&self) -> u64 {
        self.chunk.counter() * CHUNK_LEN as u64 + self.chunk.len() as u64
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`stack_peak` is at most `CV_STACK_MAX`"
    )]
    fn wipe_state(&mut self) {
        self.chunk.wipe();
        if let Some(stack) = self.stack.as_mut() {
            Cv::wipe_all(&mut stack[..self.stack_peak]);
        }
        self.stack_len = 0;
        self.stack_peak = 0;
    }
}

impl Drop for Hasher {
    fn drop(&mut self) {
        self.wipe_state();
        self.key.wipe();
    }
}

fn subtree_chunks(input_len: usize, counter: u64) -> usize {
    let whole = input_len / CHUNK_LEN;
    let mut chunks = 1usize << whole.ilog2();
    chunks = chunks.min(SUBTREE_CHUNKS_MAX);
    // Bound: each pass halves `chunks`, which starts at most SUBTREE_CHUNKS_MAX.
    while counter & (chunks as u64 - 1) != 0 {
        chunks /= 2;
    }
    chunks
}

#[expect(
    clippy::indexing_slicing,
    reason = "`count` starts at the subtree's chunks, at most SUBTREE_CHUNKS_MAX, and halves"
)]
fn subtree_halves(subtree: &[u8], key: &Cv, counter: u64, flags: u32) -> [Cv; 2] {
    let chunks = subtree.as_chunks::<CHUNK_LEN>().0;
    assert!(
        chunks.len() >= 2 && chunks.len() <= SUBTREE_CHUNKS_MAX,
        "a subtree of 2 to 16 chunks"
    );
    let mut cvs = [[0u32; 8]; SUBTREE_CHUNKS_MAX];
    let mut count = chunks.len();
    kernel::hash_chunks(chunks, key, counter, flags, &mut cvs[..count]);
    let mut parents = [[0u32; 16]; SUBTREE_CHUNKS_MAX / 2];
    // Bound: each pass halves `count`, which starts at most SUBTREE_CHUNKS_MAX.
    while count > 2 {
        let half = count / 2;
        for (words, pair) in parents.iter_mut().zip(cvs[..count].as_chunks::<2>().0) {
            *words = parent_words(&pair[0], &pair[1]);
        }
        kernel::hash_parents(&parents[..half], key, flags, &mut cvs[..half]);
        count = half;
    }
    [cvs[0], cvs[1]]
}

#[inline(never)]
pub(crate) fn context_key(context: &str) -> [u8; KEY_LEN] {
    let bytes = context.as_bytes();
    if bytes.len() <= CHUNK_LEN {
        return crate::oneshot::single_chunk(bytes, &IV, DERIVE_KEY_CONTEXT).root_hash();
    }
    long_context_key(bytes)
}

#[inline(never)]
fn long_context_key(bytes: &[u8]) -> [u8; KEY_LEN] {
    let mut hasher = Hasher::with_key(IV, DERIVE_KEY_CONTEXT);
    hasher.absorb(bytes);
    hasher.root_unwiped()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OutputExhausted;

impl fmt::Display for OutputExhausted {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("the read passes the last byte of BLAKE3's 2^64-byte output")
    }
}

impl core::error::Error for OutputExhausted {}

#[derive(Clone)]
pub struct OutputReader {
    output: Output,
    position: u64,
}

impl fmt::Debug for OutputReader {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OutputReader")
            .field("position", &self.position)
            .finish_non_exhaustive()
    }
}

impl OutputReader {
    pub fn position(&self) -> u64 {
        self.position
    }

    pub fn set_position(&mut self, position: u64) {
        self.position = position;
    }

    pub fn fill(&mut self, out: &mut [u8]) -> Result<(), OutputExhausted> {
        let len = u64::try_from(out.len()).map_err(|_| OutputExhausted)?;
        let end = self.position.checked_add(len).ok_or(OutputExhausted)?;
        fill_unwiped(&self.output, self.position, out);
        self.position = end;
        wipe::wipe_frames();
        Ok(())
    }
}

#[inline(never)]
fn fill_unwiped(output: &Output, position: u64, out: &mut [u8]) {
    fill_from(output, position, out);
}

#[expect(
    clippy::indexing_slicing,
    reason = "`offset` is below 64 and `take` at most the bytes left in the block and in `out`"
)]
pub(crate) fn fill_from(output: &Output, position: u64, out: &mut [u8]) {
    let mut block_index = position / BLOCK_LEN as u64;
    #[expect(clippy::cast_possible_truncation, reason = "a remainder below 64")]
    let offset = (position % BLOCK_LEN as u64) as usize;
    let mut out = out;
    if offset > 0 && !out.is_empty() {
        let mut block = [0u8; BLOCK_LEN];
        block_bytes(&output.root_block(block_index), &mut block);
        let take = (BLOCK_LEN - offset).min(out.len());
        out[..take].copy_from_slice(&block[offset..offset + take]);
        out = &mut out[take..];
        block_index = block_index.wrapping_add(1);
    }
    let (blocks, tail) = out.as_chunks_mut::<BLOCK_LEN>();
    output.root_blocks(block_index, blocks);
    block_index = block_index.wrapping_add(blocks.len() as u64);
    if !tail.is_empty() {
        let mut block = [0u8; BLOCK_LEN];
        block_bytes(&output.root_block(block_index), &mut block);
        let len = tail.len();
        tail.copy_from_slice(&block[..len]);
    }
}

impl Drop for OutputReader {
    fn drop(&mut self) {
        self.output.wipe();
    }
}
