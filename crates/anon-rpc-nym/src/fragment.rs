use alloc::boxed::Box;
use alloc::collections::VecDeque;
use alloc::vec::Vec;

use crate::packet::{CONTENT_LEN, FRAGMENT_ID_LEN};
use crate::rng::Drbg;
use crate::wire::{Reader, Short, Writer};

const HEADER_LEN: usize = 7;
pub const PIECE_LEN: usize = CONTENT_LEN - HEADER_LEN;
pub const PIECES_MAX: u8 = 32;
pub const MESSAGE_LEN_MAX: usize = PIECES_MAX as usize * PIECE_LEN - 1;
pub const SETS_MAX: usize = 64;
const FINISHED_MAX: usize = 256;
const FLAG: u32 = 1 << 31;

const _: () = assert!(PIECE_LEN == 1604);

pub type Content = Box<[u8; CONTENT_LEN]>;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct FragmentId {
    pub set: u32,
    pub position: u8,
}

impl FragmentId {
    pub fn bytes(self) -> [u8; FRAGMENT_ID_LEN] {
        let [a, b, c, d] = self.set.to_be_bytes();
        [a, b, c, d, self.position]
    }

    pub fn from_bytes(bytes: [u8; FRAGMENT_ID_LEN]) -> Self {
        let [a, b, c, d, position] = bytes;
        Self {
            set: u32::from_be_bytes([a, b, c, d]),
            position,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TooLong;

pub fn set_id(rng: &mut Drbg) -> u32 {
    u32::try_from(rng.below(u64::from(FLAG) - 1)).unwrap_or(0) + 1
}

pub fn pieces(message_len: usize) -> Result<u8, TooLong> {
    if message_len > MESSAGE_LEN_MAX {
        return Err(TooLong);
    }
    u8::try_from((message_len + 1).div_ceil(PIECE_LEN)).map_err(|_| TooLong)
}

pub fn padding_left(message_len: usize) -> usize {
    let padded = message_len + 1;
    padded.next_multiple_of(PIECE_LEN) - padded
}

pub fn split(
    set: u32,
    message: &[u8],
    mut each: impl FnMut(FragmentId, Content),
) -> Result<u8, TooLong> {
    let total = pieces(message.len())?;
    let mut rest = message;
    let mut marked = false;
    let mut position = 0;
    // Bound: one turn per piece, at most PIECES_MAX.
    while position < total {
        position += 1;
        let mut content = Box::new([0u8; CONTENT_LEN]);
        let mut writer = Writer::new(content.as_mut_slice());
        writer.put(&(set | FLAG).to_be_bytes());
        writer.put(&[total, position, 0]);
        let (piece, after) = rest.split_at(rest.len().min(PIECE_LEN));
        writer.put(piece);
        if after.is_empty() && writer.left() > 0 && !marked {
            writer.put(&[1]);
            marked = true;
        }
        rest = after;
        each(FragmentId { set, position }, content);
    }
    assert!(
        marked && rest.is_empty(),
        "the padding marker ends every message"
    );
    Ok(total)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Dropped {
    Malformed,
    Finished,
    Duplicate,
    Mismatched,
}

impl From<Short> for Dropped {
    fn from(_: Short) -> Self {
        Self::Malformed
    }
}

struct Set {
    id: u32,
    total: u8,
    seen: u32,
    touched_nanos: u64,
    bytes: Vec<u8>,
}

#[derive(Default)]
pub struct Reassembly {
    sets: Vec<Set>,
    finished: VecDeque<u32>,
}

struct Piece<'a> {
    set: u32,
    total: u8,
    position: u8,
    bytes: &'a [u8],
}

fn parse(content: &[u8; CONTENT_LEN]) -> Result<Piece<'_>, Dropped> {
    let mut reader = Reader::new(content);
    let set = u32::from_be_bytes(reader.array()?);
    let [total, position, link] = reader.array()?;
    let framed = set & FLAG != 0 && set != FLAG && link == 0;
    if !framed || position == 0 || position > total || total > PIECES_MAX {
        return Err(Dropped::Malformed);
    }
    Ok(Piece {
        set: set & !FLAG,
        total,
        position,
        bytes: reader.rest(),
    })
}

impl Reassembly {
    pub fn insert(
        &mut self,
        content: &[u8; CONTENT_LEN],
        now_nanos: u64,
    ) -> Result<Option<Vec<u8>>, Dropped> {
        let piece = parse(content)?;
        if self.finished.contains(&piece.set) && !sim_canary!("fragment-finished-set-reopened") {
            return Err(Dropped::Finished);
        }
        let index = self.index_of(piece.set, piece.total, now_nanos);
        let Some(set) = self.sets.get_mut(index) else {
            return Err(Dropped::Malformed);
        };
        if set.total != piece.total {
            return Err(Dropped::Mismatched);
        }
        let bit = 1u32 << (piece.position - 1);
        if set.seen & bit != 0 {
            return Err(Dropped::Duplicate);
        }
        set.seen |= bit;
        set.touched_nanos = now_nanos;
        let at = usize::from(piece.position - 1) * PIECE_LEN;
        let (_, slot) = set.bytes.split_at_mut(at);
        let (slot, _) = slot.split_at_mut(PIECE_LEN);
        slot.copy_from_slice(piece.bytes);
        if set.seen.count_ones() < u32::from(set.total) {
            return Ok(None);
        }
        let set = self.sets.swap_remove(index);
        self.finish(set.id);
        Ok(Some(set.bytes))
    }

    fn finish(&mut self, set: u32) {
        if self.finished.len() == FINISHED_MAX {
            self.finished.pop_front();
        }
        self.finished.push_back(set);
    }

    fn index_of(&mut self, id: u32, total: u8, now_nanos: u64) -> usize {
        let mut index = 0;
        // Bound: one turn per open set, at most SETS_MAX.
        while let Some(set) = self.sets.get(index) {
            if set.id == id {
                return index;
            }
            index += 1;
        }
        if self.sets.len() == SETS_MAX {
            self.drop_oldest();
        }
        self.sets.push(Set {
            id,
            total,
            seen: 0,
            touched_nanos: now_nanos,
            bytes: alloc::vec![0; usize::from(total) * PIECE_LEN],
        });
        self.sets.len() - 1
    }

    fn drop_oldest(&mut self) {
        let mut oldest = None;
        let mut oldest_nanos = 0;
        let mut index = 0;
        // Bound: one turn per open set, at most SETS_MAX.
        while let Some(set) = self.sets.get(index) {
            if oldest.is_none() || set.touched_nanos < oldest_nanos {
                oldest = Some(index);
                oldest_nanos = set.touched_nanos;
            }
            index += 1;
        }
        if let Some(index) = oldest {
            self.sets.swap_remove(index);
        }
    }

    pub fn open_sets(&self) -> usize {
        self.sets.len()
    }
}
