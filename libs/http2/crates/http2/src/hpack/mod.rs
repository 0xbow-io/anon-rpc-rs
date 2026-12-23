mod huffman;
mod table;

use alloc::vec::Vec;

pub use huffman::HuffmanError;
pub(crate) use table::ENTRY_OVERHEAD_BYTES;

use crate::fields::Fields;
use table::{Match, Table};

pub const DECODER_TABLE_BYTES: usize = 4096;
pub const ENCODER_TABLE_BYTES_MAX: usize = 4096;
pub const INTEGER_CONTINUATIONS_MAX: u32 = 4;

const INDEXED: u8 = 0x80;
const INCREMENTAL: u8 = 0x40;
const SIZE_UPDATE: u8 = 0x20;
const NEVER_INDEXED: u8 = 0x10;
const WITHOUT_INDEXING: u8 = 0x00;
const HUFFMAN: u8 = 0x80;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HpackError {
    Truncated,
    Integer,
    Index,
    Huffman(HuffmanError),
    TableSize,
    SizeUpdateAfterField,
    Expansion,
}

pub fn copied_bytes_max(block_bytes: usize, list_bytes_max: usize) -> usize {
    list_bytes_max
        .saturating_mul(2)
        .saturating_add(block_bytes.saturating_mul(4))
        .saturating_add(DECODER_TABLE_BYTES * 2)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Indexing {
    Incremental,
    Without,
    Never,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Decoded {
    pub list_bytes: usize,
    pub copied_bytes: usize,
    pub oversized: bool,
}

struct Input<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Input<'a> {
    fn byte(&mut self) -> Result<u8, HpackError> {
        let byte = self
            .bytes
            .get(self.at)
            .copied()
            .ok_or(HpackError::Truncated)?;
        self.at += 1;
        Ok(byte)
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.at).copied()
    }

    fn take(&mut self, count: usize) -> Result<&'a [u8], HpackError> {
        let end = self.at.checked_add(count).ok_or(HpackError::Truncated)?;
        let taken = self.bytes.get(self.at..end).ok_or(HpackError::Truncated)?;
        self.at = end;
        Ok(taken)
    }

    fn integer(&mut self, prefix_bits: u32) -> Result<usize, HpackError> {
        let mask = (1_u8 << prefix_bits) - 1;
        let first = self.byte()? & mask;
        if first < mask {
            return Ok(usize::from(first));
        }
        let mut value = usize::from(mask);
        for turn in 0..INTEGER_CONTINUATIONS_MAX {
            let byte = self.byte()?;
            value += usize::from(byte & 0x7f) << (7 * turn);
            if byte & 0x80 == 0 {
                return Ok(value);
            }
        }
        Err(HpackError::Integer)
    }

    fn string(&mut self, out: &mut Vec<u8>) -> Result<(), HpackError> {
        let huffman = self.peek().is_some_and(|byte| byte & HUFFMAN != 0);
        let length = self.integer(7)?;
        let raw = self.take(length)?;
        if huffman {
            huffman::decode(raw, out).map_err(HpackError::Huffman)
        } else {
            out.extend_from_slice(raw);
            Ok(())
        }
    }
}

pub(crate) fn write_integer(out: &mut Vec<u8>, flags: u8, prefix_bits: u32, value: usize) {
    let mask = (1_u8 << prefix_bits) - 1;
    assert!(flags & mask == 0, "the flags lie above the prefix");
    if value < usize::from(mask) {
        out.push(flags | u8::try_from(value).unwrap_or(0));
        return;
    }
    out.push(flags | mask);
    let mut rest = value - usize::from(mask);
    // Bound: each turn writes seven of the value's bits.
    while rest >= 0x80 {
        out.push(u8::try_from(rest & 0x7f).unwrap_or(0) | 0x80);
        rest >>= 7;
    }
    out.push(u8::try_from(rest).unwrap_or(0));
}

fn write_string(out: &mut Vec<u8>, bytes: &[u8]) {
    let coded = huffman::encoded_len(bytes);
    if coded <= bytes.len() {
        write_integer(out, HUFFMAN, 7, coded);
        let before = out.len();
        huffman::encode(bytes, out);
        assert!(
            out.len() - before == coded,
            "the coded length is the written length"
        );
    } else {
        write_integer(out, 0, 7, bytes.len());
        out.extend_from_slice(bytes);
    }
}

#[derive(Debug)]
pub struct Decoder {
    table: Table,
}

impl Default for Decoder {
    fn default() -> Self {
        Decoder::new()
    }
}

impl Decoder {
    pub fn new() -> Decoder {
        Decoder {
            table: Table::new(DECODER_TABLE_BYTES),
        }
    }

    pub fn table_bytes(&self) -> usize {
        self.table.size()
    }

    pub fn table_entries(&self) -> usize {
        self.table.len()
    }

    pub fn table_entry(&self, index: usize) -> Option<(&[u8], &[u8])> {
        self.table.get(index)
    }

    pub fn decode(
        &mut self,
        block: &[u8],
        fields: &mut Fields,
        list_bytes_max: usize,
    ) -> Result<Decoded, HpackError> {
        let mut input = Input {
            bytes: block,
            at: 0,
        };
        let mut decoded = Decoded {
            list_bytes: 0,
            copied_bytes: 0,
            oversized: false,
        };
        let copied_max = copied_bytes_max(block.len(), list_bytes_max);
        let mut seen_field = false;
        // Bound: each turn takes at least one byte of the block.
        while let Some(first) = input.peek() {
            if first & 0xe0 == SIZE_UPDATE {
                if seen_field {
                    return Err(HpackError::SizeUpdateAfterField);
                }
                let size = input.integer(5)?;
                if size > DECODER_TABLE_BYTES {
                    return Err(HpackError::TableSize);
                }
                self.table.set_max(size);
                continue;
            }
            seen_field = true;
            if decoded.oversized && first & 0xc0 != INCREMENTAL {
                let (line, copied) = self.skip(&mut input, first, fields)?;
                decoded.list_bytes = decoded.list_bytes.saturating_add(line);
                decoded.copied_bytes = decoded.copied_bytes.saturating_add(copied);
                if decoded.copied_bytes > copied_max {
                    return Err(HpackError::Expansion);
                }
                continue;
            }
            let mark = fields.mark();
            let name_end = self.field(&mut input, first, fields)?;
            let written = fields.bytes_from(mark).len();
            let inserted = if first & 0xc0 == INCREMENTAL {
                written
            } else {
                0
            };
            decoded.copied_bytes = decoded
                .copied_bytes
                .saturating_add(written)
                .saturating_add(inserted);
            if decoded.copied_bytes > copied_max {
                return Err(HpackError::Expansion);
            }
            let line = written + ENTRY_OVERHEAD_BYTES;
            decoded.list_bytes = decoded.list_bytes.saturating_add(line);
            if decoded.oversized || decoded.list_bytes > list_bytes_max {
                decoded.oversized = true;
                fields.truncate(mark);
            } else {
                fields.push_split(mark, name_end);
            }
        }
        assert!(input.at == block.len(), "a block decodes to its end");
        Ok(decoded)
    }

    fn skip(
        &self,
        input: &mut Input<'_>,
        first: u8,
        fields: &mut Fields,
    ) -> Result<(usize, usize), HpackError> {
        if first & INDEXED != 0 {
            let index = input.integer(7)?;
            let (name, value) = self.table.get(index).ok_or(HpackError::Index)?;
            return Ok((name.len() + value.len() + ENTRY_OVERHEAD_BYTES, 0));
        }
        let mark = fields.mark();
        let index = input.integer(4)?;
        let name_bytes = if index == 0 {
            0
        } else {
            self.table.get(index).ok_or(HpackError::Index)?.0.len()
        };
        if index == 0 {
            input.string(fields.scratch())?;
        }
        input.string(fields.scratch())?;
        let copied = fields.bytes_from(mark).len();
        let line = copied + name_bytes + ENTRY_OVERHEAD_BYTES;
        fields.truncate(mark);
        Ok((line, copied))
    }

    fn field(
        &mut self,
        input: &mut Input<'_>,
        first: u8,
        fields: &mut Fields,
    ) -> Result<usize, HpackError> {
        let mark = fields.mark();
        if first & INDEXED != 0 {
            let index = input.integer(7)?;
            let (name, value) = self.table.get(index).ok_or(HpackError::Index)?;
            let out = fields.scratch();
            out.extend_from_slice(name);
            out.extend_from_slice(value);
            return Ok(mark + name.len());
        }
        let (prefix_bits, insert) = if first & 0xc0 == INCREMENTAL {
            (6, true)
        } else {
            (4, false)
        };
        let index = input.integer(prefix_bits)?;
        if index == 0 {
            input.string(fields.scratch())?;
        } else {
            let (name, _) = self.table.get(index).ok_or(HpackError::Index)?;
            fields.scratch().extend_from_slice(name);
        }
        let name_end = fields.mark();
        input.string(fields.scratch())?;
        if insert {
            let written = fields.bytes_from(mark);
            let (name, value) = written.split_at(name_end - mark);
            self.table.insert(name, value);
        }
        Ok(name_end)
    }
}

#[derive(Debug)]
pub struct Encoder {
    table: Table,
    smallest: Option<usize>,
}

impl Default for Encoder {
    fn default() -> Self {
        Encoder::new()
    }
}

impl Encoder {
    pub fn new() -> Encoder {
        Encoder {
            table: Table::new(ENCODER_TABLE_BYTES_MAX),
            smallest: None,
        }
    }

    pub fn table_bytes(&self) -> usize {
        self.table.size()
    }

    pub fn set_peer_table_bytes(&mut self, peer: usize) {
        let max = peer.min(ENCODER_TABLE_BYTES_MAX);
        if max == self.table.max() {
            return;
        }
        let smallest = self.smallest.unwrap_or(self.table.max()).min(max);
        self.smallest = Some(smallest);
        self.table.set_max(max);
    }

    pub fn begin(&mut self, out: &mut Vec<u8>) {
        let Some(smallest) = self.smallest.take() else {
            return;
        };
        if smallest < self.table.max() {
            write_integer(out, SIZE_UPDATE, 5, smallest);
        }
        write_integer(out, SIZE_UPDATE, 5, self.table.max());
    }

    pub fn field(&mut self, name: &[u8], value: &[u8], indexing: Indexing, out: &mut Vec<u8>) {
        let found = self.table.find(name, value);
        if let Match::Field(index) = found
            && indexing != Indexing::Never
        {
            write_integer(out, INDEXED, 7, index);
            return;
        }
        let name_index = match found {
            Match::Field(index) | Match::Name(index) => index,
            Match::None => 0,
        };
        let entry_bytes = name.len() + value.len() + ENTRY_OVERHEAD_BYTES;
        let insert = indexing == Indexing::Incremental && entry_bytes <= self.table.max() / 2;
        let (flags, prefix_bits) = match indexing {
            _ if insert => (INCREMENTAL, 6),
            Indexing::Never => (NEVER_INDEXED, 4),
            Indexing::Incremental | Indexing::Without => (WITHOUT_INDEXING, 4),
        };
        write_integer(out, flags, prefix_bits, name_index);
        if name_index == 0 {
            write_string(out, name);
        }
        write_string(out, value);
        if insert {
            self.table.insert(name, value);
        }
    }
}
