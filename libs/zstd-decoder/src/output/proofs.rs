use std::mem::MaybeUninit;

use super::Out;
use crate::{Blocks, Bytes, Decoder, Result};

const CAPACITY: usize = 8;

#[kani::proof]
#[kani::unwind(9)]
fn hold_keeps_exactly_the_bytes_written() {
    let capacity = kani::any_where(|&n: &usize| n <= CAPACITY);
    let written = kani::any_where(|&n: &usize| n <= capacity);
    let bytes: [u8; CAPACITY] = kani::any();
    let Some(mut out) = Out::new(capacity) else {
        panic!("the harness's allocation succeeds");
    };
    let room = out.room();
    assert!(room.len() >= capacity);
    for (to, &from) in room.iter_mut().zip(&bytes).take(written) {
        *to = MaybeUninit::new(from);
    }
    // SAFETY: the loop wrote the first `written` bytes of the room, in order.
    #[expect(unsafe_code, reason = "the call under proof")]
    let held = unsafe { out.hold(written) };
    assert_eq!(held.len(), written);
    assert!(held.capacity() >= capacity);
    let i: usize = kani::any();
    if i < written {
        assert_eq!(held.get(i), bytes.get(i), "a byte the caller wrote");
    }
}

const HEADER: [u8; 6] = [0x28, 0xb5, 0x2f, 0xfd, 0x20, 0];
const BLOCK: usize = 3;
const FRAME_MAX: usize = HEADER.len() + 2 * (3 + BLOCK);

struct Block {
    raw: bool,
    size: usize,
    bytes: [u8; BLOCK],
}

impl Block {
    fn any(size: usize) -> Block {
        Block {
            raw: kani::any(),
            size,
            bytes: kani::any(),
        }
    }

    fn write(&self, frame: &mut [u8; FRAME_MAX], at: usize, last: bool) -> usize {
        let header = self.size << 3 | usize::from(!self.raw) << 1 | usize::from(last);
        frame[at..at + 3].copy_from_slice(&header.to_le_bytes()[..3]);
        let content = if self.raw { self.size } else { 1 };
        frame[at + 3..at + 3 + content].copy_from_slice(&self.bytes[..content]);
        at + 3 + content
    }

    fn byte(&self, i: usize) -> u8 {
        if self.raw {
            self.bytes[i]
        } else {
            self.bytes[0]
        }
    }
}

fn no_compressed_block<'a: 'a>(
    _blocks: &mut Blocks<'a>,
    _block: &mut Bytes<'a>,
    _scratch: &mut Decoder,
) -> Result<()> {
    unreachable!("the harness's frames hold raw and RLE blocks only")
}

fn decodes_its_blocks(blocks: &[Block]) {
    let mut frame = [0; FRAME_MAX];
    frame[..HEADER.len()].copy_from_slice(&HEADER);
    let len: usize = blocks.iter().map(|block| block.size).sum();
    frame[HEADER.len() - 1] = len as u8;
    let mut at = HEADER.len();
    for (k, block) in blocks.iter().enumerate() {
        at = block.write(&mut frame, at, k + 1 == blocks.len());
    }
    let Ok((out, rest)) = crate::decode(&frame[..at], len, 1 << 10) else {
        panic!("a frame of raw and RLE blocks decodes");
    };
    assert!(rest.is_empty());
    assert_eq!(out.len(), len);
    let i: usize = kani::any();
    let mut start = 0;
    for block in blocks {
        if i >= start && i < start + block.size {
            assert_eq!(out[i], block.byte(i - start), "a byte of its block");
        }
        start += block.size;
    }
}

#[kani::proof]
#[kani::stub(crate::Blocks::block, no_compressed_block)]
#[kani::unwind(5)]
fn decode_hands_out_the_bytes_of_one_block() {
    let size = kani::any_where(|&n: &usize| n <= BLOCK);
    decodes_its_blocks(&[Block::any(size)]);
}

#[kani::proof]
#[kani::stub(crate::Blocks::block, no_compressed_block)]
#[kani::unwind(5)]
fn decode_hands_out_the_bytes_of_two_blocks() {
    decodes_its_blocks(&[Block::any(2), Block::any(BLOCK)]);
}
