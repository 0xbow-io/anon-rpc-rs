#![forbid(unsafe_code)]

use ct_wipe::Wipe;

use crate::kernel;
use crate::portable::{
    BLOCK_LEN, BLOCK_LEN_U32, CHUNK_END, CHUNK_LEN, CHUNK_START, Cv, OUT_LEN, ROOT, Words,
    compress_cv, compress_xof, cv_bytes, words,
};

#[derive(Clone)]
pub(crate) struct ChunkState {
    cv: Cv,
    counter: u64,
    buf: [u8; BLOCK_LEN],
    buf_len: usize,
    blocks_compressed: usize,
    flags: u32,
}

impl ChunkState {
    #[inline]
    pub(crate) fn new(key: &Cv, counter: u64, flags: u32) -> Self {
        Self {
            cv: *key,
            counter,
            buf: [0; BLOCK_LEN],
            buf_len: 0,
            blocks_compressed: 0,
            flags,
        }
    }

    #[inline]
    pub(crate) fn counter(&self) -> u64 {
        self.counter
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.blocks_compressed * BLOCK_LEN + self.buf_len
    }

    #[inline]
    pub(crate) fn blocks_compressed(&self) -> usize {
        self.blocks_compressed
    }

    #[inline]
    fn start_flag(&self) -> u32 {
        if self.blocks_compressed == 0 {
            CHUNK_START
        } else {
            0
        }
    }

    #[inline]
    fn compress(&mut self, block: &[u8; BLOCK_LEN]) {
        let flags = self.flags | self.start_flag();
        self.cv = compress_cv(&self.cv, &words(block), self.counter, BLOCK_LEN_U32, flags);
        self.blocks_compressed += 1;
    }

    #[inline]
    #[expect(
        clippy::indexing_slicing,
        reason = "`take` is at most the buffer's free space and the input's length"
    )]
    pub(crate) fn update(&mut self, input: &[u8]) {
        assert!(
            input.len() <= CHUNK_LEN - self.len(),
            "the input fits in the chunk"
        );
        let mut input = input;
        if self.buf_len > 0 {
            let take = (BLOCK_LEN - self.buf_len).min(input.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&input[..take]);
            self.buf_len += take;
            input = &input[take..];
            if input.is_empty() {
                return;
            }
            let block = core::mem::replace(&mut self.buf, [0; BLOCK_LEN]);
            self.compress(&block);
            self.buf_len = 0;
        }
        let (blocks, tail) = input.as_chunks::<BLOCK_LEN>();
        let (blocks, last) = if tail.is_empty() {
            match blocks.split_last() {
                Some((last, blocks)) => (blocks, last.as_slice()),
                None => (blocks, tail),
            }
        } else {
            (blocks, tail)
        };
        for block in blocks {
            self.compress(block);
        }
        self.buf[..last.len()].copy_from_slice(last);
        self.buf_len = last.len();
    }

    #[inline]
    pub(crate) fn output(&self) -> Output {
        Output {
            cv: self.cv,
            block: words(&self.buf),
            block_len: block_len(self.buf_len),
            counter: self.counter,
            flags: self.flags | self.start_flag() | CHUNK_END,
        }
    }
}

impl ChunkState {
    #[inline(never)]
    pub(crate) fn root_unwiped(&self) -> [u8; OUT_LEN] {
        self.output().root_hash()
    }
}

impl Wipe for ChunkState {
    #[inline]
    fn wipe(&mut self) {
        self.cv.wipe();
        self.buf.wipe();
        self.buf_len = 0;
        self.blocks_compressed = 0;
    }
}

#[inline]
fn block_len(len: usize) -> u32 {
    u32::try_from(len).unwrap_or(BLOCK_LEN_U32)
}

#[derive(Clone)]
pub(crate) struct Output {
    pub(crate) cv: Cv,
    pub(crate) block: Words,
    pub(crate) block_len: u32,
    pub(crate) counter: u64,
    pub(crate) flags: u32,
}

impl Output {
    #[inline]
    pub(crate) fn parent(left: &Cv, right: &Cv, key: &Cv, flags: u32) -> Self {
        Self {
            cv: *key,
            block: crate::portable::parent_words(left, right),
            block_len: BLOCK_LEN_U32,
            counter: 0,
            flags: flags | crate::portable::PARENT,
        }
    }

    #[inline]
    pub(crate) fn chaining_value(&self) -> Cv {
        compress_cv(
            &self.cv,
            &self.block,
            self.counter,
            self.block_len,
            self.flags,
        )
    }

    #[inline(always)]
    #[expect(
        clippy::inline_always,
        reason = "each one-shot call compresses in one frame"
    )]
    pub(crate) fn root_hash(&self) -> [u8; 32] {
        cv_bytes(&compress_cv(
            &self.cv,
            &self.block,
            0,
            self.block_len,
            self.flags | ROOT,
        ))
    }

    #[inline]
    pub(crate) fn root_block(&self, counter: u64) -> Words {
        compress_xof(
            &self.cv,
            &self.block,
            counter,
            self.block_len,
            self.flags | ROOT,
        )
    }

    #[inline]
    pub(crate) fn root_blocks(&self, counter: u64, out: &mut [[u8; BLOCK_LEN]]) {
        kernel::xof_blocks(
            &self.cv,
            &self.block,
            counter,
            self.block_len,
            self.flags | ROOT,
            out,
        );
    }
}

impl Wipe for Output {
    #[inline]
    fn wipe(&mut self) {
        self.cv.wipe();
        self.block.wipe();
    }
}
