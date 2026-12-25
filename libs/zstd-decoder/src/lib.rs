#![doc = include_str!("../README.md")]
#![cfg_attr(
    not(test),
    deny(
        clippy::expect_used,
        clippy::get_unwrap,
        clippy::indexing_slicing,
        clippy::multiple_unsafe_ops_per_block,
        clippy::panic,
        clippy::todo,
        clippy::undocumented_unsafe_blocks,
        clippy::unimplemented,
        clippy::unreachable,
        clippy::unwrap_used
    )
)]

use std::fmt;
use std::hint::select_unpredictable as pick;
use std::mem::MaybeUninit;

#[cfg(feature = "fuzz")]
pub mod canary;
mod output;
mod wild;

const MAGIC: [u8; 4] = [0x28, 0xb5, 0x2f, 0xfd];
const BLOCK_MAX: usize = 128 << 10;
const HUFFMAN_BITS: u32 = 11;
const STATE_BITS: u32 = 9;
const PEEK: u32 = 57;
const _: () = assert!(PEEK == u64::BITS - 7);
const CHUNK: usize = 32;
const SLACK: usize = 2 * CHUNK;
const _: () = assert!(2 * SLACK == 128);
const CODES: usize = 64;
const HELD: usize = 32 << 10;
const _: () = assert!(
    LITERAL_LENGTH_VALUES.len() <= CODES
        && MATCH_LENGTH_VALUES.len() <= CODES
        && OFFSET_VALUES.len() <= CODES
);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    Invalid(&'static str),
    Longer { at_least: u64 },
    Shorter { held: u64 },
    NoMemory,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Error::Invalid(what) => what,
            Error::Longer { .. } => "the zstd frame holds more bytes than expected",
            Error::Shorter { .. } => "the zstd frame holds fewer bytes than expected",
            Error::NoMemory => "out of memory",
        })
    }
}

impl std::error::Error for Error {}

type Result<T> = std::result::Result<T, Error>;

const CUT: Error = Error::Invalid("the zstd frame ends early");

struct Bytes<'a>(&'a [u8]);

impl<'a> Bytes<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8]> {
        let (taken, rest) = self.0.split_at_checked(n).ok_or(CUT)?;
        self.0 = rest;
        Ok(taken)
    }

    fn byte(&mut self) -> Result<u8> {
        let (&byte, rest) = self.0.split_first().ok_or(CUT)?;
        self.0 = rest;
        Ok(byte)
    }

    #[expect(clippy::indexing_slicing, reason = "`n` is at most 8")]
    fn integer(&mut self, n: usize) -> Result<u64> {
        assert!(n <= 8);
        let mut bytes = [0; 8];
        bytes[..n].copy_from_slice(self.take(n)?);
        Ok(u64::from_le_bytes(bytes))
    }

    fn stream(&mut self, n: usize, frame: &'a [u8]) -> Result<Bits<'a>> {
        let start = frame.len() - self.0.len();
        self.take(n)?;
        Bits::new(frame, start, start + n)
    }
}

struct Header {
    window: u64,
    content: Option<u64>,
    checksum: bool,
}

impl Header {
    fn read(bytes: &mut Bytes<'_>) -> Result<Header> {
        if bytes.take(4)? != MAGIC {
            return Err(Error::Invalid("not a zstd frame"));
        }
        let descriptor = bytes.byte()?;
        #[cfg(feature = "fuzz")]
        let descriptor = canary::reserved_bit(descriptor);
        if descriptor & 8 != 0 {
            return Err(Error::Invalid("a reserved bit of the frame header is set"));
        }
        let single = descriptor & 0x20 != 0;
        let window = Header::window(bytes, single)?;
        if Header::dictionary(bytes, descriptor)? != 0 {
            return Err(Error::Invalid("the zstd frame needs a dictionary"));
        }
        let content = Header::content(bytes, descriptor, single)?;
        Ok(Header {
            window: window.or(content).unwrap_or(0),
            content,
            checksum: descriptor & 4 != 0,
        })
    }

    fn window(bytes: &mut Bytes<'_>, single: bool) -> Result<Option<u64>> {
        if single {
            return Ok(None);
        }
        let byte = bytes.byte()?;
        let base = 1u64 << (10 + (byte >> 3));
        Ok(Some(base + base / 8 * u64::from(byte & 7)))
    }

    fn dictionary(bytes: &mut Bytes<'_>, descriptor: u8) -> Result<u64> {
        match descriptor & 3 {
            0 => Ok(0),
            1 => bytes.integer(1),
            2 => bytes.integer(2),
            _ => bytes.integer(4),
        }
    }

    fn content(bytes: &mut Bytes<'_>, descriptor: u8, single: bool) -> Result<Option<u64>> {
        Ok(match descriptor >> 6 {
            0 if !single => None,
            0 => Some(bytes.integer(1)?),
            1 => Some(bytes.integer(2)? + 256),
            2 => Some(bytes.integer(4)?),
            _ => {
                let content = bytes.integer(8)?;
                if content >= u64::MAX - 1 {
                    return Err(Error::Invalid(
                        "the zstd frame declares a reserved content size",
                    ));
                }
                Some(content)
            }
        })
    }

    fn check(&self, len: usize, window: u64) -> Result<()> {
        match self.content {
            Some(content) if content > len as u64 => Err(Error::Longer { at_least: content }),
            Some(content) if content < len as u64 => Err(Error::Shorter { held: content }),
            _ if self.window > window => {
                Err(Error::Invalid("the zstd frame's window is too large"))
            }
            _ => Ok(()),
        }
    }

    fn room(&self, room: Room, window: u64) -> Result<(usize, bool)> {
        match (room, self.content) {
            (Room::Exact(len), _) => self.check(len, window).map(|()| (len, true)),
            (Room::UpTo(len_max), Some(content)) => {
                let len = usize::try_from(content)
                    .ok()
                    .filter(|&len| len <= len_max)
                    .ok_or(Error::Longer { at_least: content })?;
                self.check(len, window).map(|()| (len, true))
            }
            (Room::UpTo(len_max), None) => self.check(len_max, window).map(|()| (len_max, false)),
        }
    }
}

#[derive(Clone, Copy)]
enum Room {
    Exact(usize),
    UpTo(usize),
}

pub fn decode(frame: &[u8], len: usize, window: u64) -> Result<(Vec<u8>, &[u8])> {
    Decoder::new().decode(frame, len, window)
}

pub fn decode_up_to(frame: &[u8], len_max: usize, window: u64) -> Result<(Vec<u8>, &[u8])> {
    Decoder::new().decode_up_to(frame, len_max, window)
}

pub struct Decoder {
    literals: Vec<MaybeUninit<u8>>,
    huffman: Huffman,
    tables: Tables,
}

impl fmt::Debug for Decoder {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Decoder").finish_non_exhaustive()
    }
}

impl Default for Decoder {
    fn default() -> Decoder {
        Decoder::new()
    }
}

impl Decoder {
    pub fn new() -> Decoder {
        Decoder {
            literals: Vec::new(),
            huffman: Huffman::new(),
            tables: Tables::new(),
        }
    }

    pub fn decode<'f>(
        &mut self,
        frame: &'f [u8],
        len: usize,
        window: u64,
    ) -> Result<(Vec<u8>, &'f [u8])> {
        decode_frame(self, frame, Room::Exact(len), window)
    }

    pub fn decode_up_to<'f>(
        &mut self,
        frame: &'f [u8],
        len_max: usize,
        window: u64,
    ) -> Result<(Vec<u8>, &'f [u8])> {
        decode_frame(self, frame, Room::UpTo(len_max), window)
    }
}

fn decode_frame<'f>(
    scratch: &mut Decoder,
    frame: &'f [u8],
    room: Room,
    window: u64,
) -> Result<(Vec<u8>, &'f [u8])> {
    if frame.len() > usize::MAX / 8 {
        return Err(Error::Invalid("a zstd frame is too long"));
    }
    let mut bytes = Bytes(frame);
    let header = Header::read(&mut bytes)?;
    let (len, exact) = header.room(room, window)?;
    let mut blocks = Blocks::new(frame, len, &header)?;
    blocks.run(&mut bytes, scratch)?;
    if header.checksum {
        bytes.take(4)?;
    }
    Ok((blocks.finish(exact)?, bytes.0))
}

struct Blocks<'a> {
    frame: &'a [u8],
    input: &'a [u8],
    base: usize,
    out: output::Out,
    at: usize,
    len: usize,
    huffman: bool,
    table_bits: [Option<u8>; 3],
    offsets: [usize; 3],
    block_max: usize,
}

fn longer(len: usize) -> Error {
    Error::Longer {
        at_least: len as u64 + 1,
    }
}

impl<'a> Blocks<'a> {
    // Bound: copies of whole chunks write up to `SLACK` bytes past those they copy, into the room
    // past `len`, and a block's literals end `SLACK` past the most it decodes to, with `SLACK` more
    // for copies to read.
    fn new(frame: &'a [u8], len: usize, header: &Header) -> Result<Self> {
        let room = len.checked_add(2 * SLACK).ok_or(Error::NoMemory)?;
        if room >= wild::APART {
            return Err(Error::NoMemory);
        }
        let out = output::Out::new(room).ok_or(Error::NoMemory)?;
        #[cfg(feature = "fuzz")]
        let mut out = out;
        #[cfg(feature = "fuzz")]
        canary::fill(out.room());
        Ok(Blocks {
            frame,
            input: frame,
            base: 0,
            out,
            at: 0,
            len,
            huffman: false,
            table_bits: [None; 3],
            offsets: [1, 4, 8],
            block_max: usize::try_from(header.window)
                .map_or(BLOCK_MAX, |window| window.min(BLOCK_MAX)),
        })
    }

    fn run(&mut self, bytes: &mut Bytes<'a>, scratch: &mut Decoder) -> Result<()> {
        // Bound: each block takes three bytes or more of the frame, as `next` asserts.
        loop {
            if self.next(bytes, scratch)? {
                return Ok(());
            }
        }
    }

    #[inline]
    #[expect(
        clippy::indexing_slicing,
        reason = "`room` checked `end`, and the frame holds 9 bytes or more before a block content"
    )]
    fn next(&mut self, bytes: &mut Bytes<'a>, scratch: &mut Decoder) -> Result<bool> {
        let before = bytes.0.len();
        let block = low(bytes.integer(3)?) as usize;
        let size = block >> 3;
        if size > self.block_max {
            return Err(Error::Invalid("a zstd block is too large"));
        }
        match block >> 1 & 3 {
            0 => self.raw(bytes.take(size)?)?,
            1 => {
                let byte = bytes.byte()?;
                let end = self.room(size)?;
                self.out.room()[self.at..end].fill(MaybeUninit::new(byte));
                self.at = end;
            }
            2 => {
                let mut block = Bytes(bytes.take(size)?);
                let end = self.input.len() - bytes.0.len();
                self.base = end - size - 8;
                self.frame = &self.input[self.base..end];
                self.block(&mut block, scratch)?;
            }
            _ => return Err(Error::Invalid("a zstd block has a reserved kind")),
        }
        assert!(
            bytes.0.len() + 3 <= before,
            "a block takes three bytes or more"
        );
        Ok(block & 1 != 0)
    }

    fn finish(self, exact: bool) -> Result<Vec<u8>> {
        if exact && self.at < self.len {
            return Err(Error::Shorter {
                held: self.at as u64,
            });
        }
        assert!(self.at <= self.len);
        #[expect(unsafe_code, reason = "the output's bytes, which the blocks wrote")]
        // SAFETY: `at` counts the bytes the blocks wrote, from the first: `raw`, the RLE
        // fill, and `block`, through `Wild`, each write the bytes up to the `at` they set.
        let out = unsafe { self.out.hold(self.at) };
        Ok(out)
    }

    fn room(&self, n: usize) -> Result<usize> {
        let end = self.at + n;
        if end > self.len {
            return Err(longer(self.len));
        }
        Ok(end)
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`room` checked `end` against the room `new` reserved"
    )]
    fn raw(&mut self, bytes: &[u8]) -> Result<()> {
        let end = self.room(bytes.len())?;
        let to = &mut self.out.room()[self.at..end];
        #[cfg(feature = "fuzz")]
        let (to, bytes) = canary::unwritten(to, bytes);
        write(to, bytes);
        self.at = end;
        Ok(())
    }

    fn block(&mut self, block: &mut Bytes<'a>, scratch: &mut Decoder) -> Result<()> {
        let mut held = std::mem::take(&mut scratch.literals);
        let decoded = match self.literals(block, &mut held, &mut scratch.huffman) {
            Ok(literals) => self.sequences(block, literals, &mut scratch.tables),
            Err(error) => Err(error),
        };
        scratch.literals = held;
        decoded
    }

    fn place(&self, size: usize) -> Result<Option<usize>> {
        if size + SLACK <= HELD {
            return Ok(None);
        }
        Ok(Some(self.literals_at(size)?))
    }

    fn literals_at(&self, size: usize) -> Result<usize> {
        let end = self.len.min(self.at + self.block_max);
        if size > end - self.at {
            return Err(overflow(end, self.len));
        }
        Ok(end + SLACK - size)
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`block.take(size)` found the literals in the input"
    )]
    fn plain_literals<'b>(
        &mut self,
        block: &mut Bytes<'a>,
        held: &'b mut Vec<MaybeUninit<u8>>,
        kind: u8,
        format: u8,
    ) -> Result<Literals<'b>>
    where
        'a: 'b,
    {
        let (header, shift) = match format {
            0 | 2 => (1, 3),
            1 => (2, 4),
            _ => (3, 4),
        };
        let size = low(block.integer(header)? >> shift) as usize;
        if size > self.block_max {
            return Err(Error::Invalid("a zstd block has too many literals"));
        }
        if kind == 0 {
            let start = self.base + self.frame.len() - block.0.len();
            block.take(size)?;
            if let Some(bytes) = self.input.get(start..start + size + SLACK) {
                return Ok(Literals::Input(bytes));
            }
            let place = self.place(size)?;
            let to = to(&mut self.out, held, place, size);
            write(to, &self.input[start..start + size]);
            return Ok(Literals::new(held, place, size));
        }
        let byte = block.byte()?;
        let place = self.place(size)?;
        to(&mut self.out, held, place, size).fill(MaybeUninit::new(byte));
        Ok(Literals::new(held, place, size))
    }

    fn literals<'b>(
        &mut self,
        block: &mut Bytes<'a>,
        held: &'b mut Vec<MaybeUninit<u8>>,
        huffman: &mut Huffman,
    ) -> Result<Literals<'b>>
    where
        'a: 'b,
    {
        let first = *block.0.first().ok_or(CUT)?;
        let (kind, format) = (first & 3, first >> 2 & 3);
        if kind < 2 {
            self.plain_literals(block, held, kind, format)
        } else {
            self.huffman_literals(block, held, huffman, (kind, format))
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`block.take(compressed)` found the streams in the block"
    )]
    fn huffman_literals<'b>(
        &mut self,
        block: &mut Bytes<'a>,
        held: &'b mut Vec<MaybeUninit<u8>>,
        huffman: &mut Huffman,
        (kind, format): (u8, u8),
    ) -> Result<Literals<'b>>
    where
        'a: 'b,
    {
        let (header, bits) = match format {
            0 | 1 => (3, 10),
            2 => (4, 14),
            _ => (5, 18),
        };
        let sizes = block.integer(header)? >> 4;
        let (size, compressed) = (
            literals_size(sizes, bits),
            literals_size(sizes >> bits, bits),
        );
        if size > self.block_max {
            return Err(Error::Invalid("a zstd block has too many literals"));
        }
        let start = self.frame.len() - block.0.len();
        block.take(compressed)?;
        let frame = &self.frame[..start + compressed];
        let mut streams = Bytes(&frame[start..]);
        if kind == 2 {
            huffman.read(&mut streams, frame)?;
            self.huffman = true;
        }
        let place = self.place(size)?;
        if !self.huffman {
            return Err(Error::Invalid(
                "a zstd block repeats a Huffman table of none",
            ));
        }
        let out = to(&mut self.out, held, place, size);
        let paired = huffman.pair(size, compressed);
        if format == 0 {
            let stream = streams.stream(streams.0.len(), frame)?;
            if paired {
                let part = out.len();
                huffman.decode_paired(frame, [stream.span()], out, part)?;
            } else {
                huffman.decode(stream, out)?;
            }
        } else {
            let sizes = [
                low(streams.integer(2)?) as usize,
                low(streams.integer(2)?) as usize,
                low(streams.integer(2)?) as usize,
            ];
            let spans = [
                streams.stream(sizes[0], frame)?.span(),
                streams.stream(sizes[1], frame)?.span(),
                streams.stream(sizes[2], frame)?.span(),
                streams.stream(streams.0.len(), frame)?.span(),
            ];
            if paired {
                let part = quarter(out.len())?;
                huffman.decode_paired(frame, spans, out, part)?;
            } else {
                huffman.decode_four(frame, spans, out)?;
            }
        }
        Ok(Literals::new(held, place, size))
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`new` reserved `2 * SLACK` bytes past `len`, which `limit` is at most"
    )]
    fn sequences(
        &mut self,
        block: &mut Bytes<'a>,
        literals: Literals<'_>,
        tables: &mut Tables,
    ) -> Result<()> {
        let count = sequence_count(block)?;
        if count == 0 {
            if !block.0.is_empty() {
                return Err(Error::Invalid("bytes follow a zstd block's literals"));
            }
            self.room(literals.count())?;
            let limit = self.len.min(self.at + self.block_max);
            let out = &mut self.out.room()[..limit + 2 * SLACK];
            let mut copier = wild::Wild::new(out, literals, self.at, (limit, self.len));
            self.at = copier.rest(literals.count(), self.at)?;
            return Ok(());
        }
        let modes = block.byte()?;
        if modes & 3 != 0 {
            return Err(Error::Invalid("reserved bits of a zstd block are set"));
        }
        let state_bits = [
            table(
                &LITERAL_LENGTHS,
                modes >> 6,
                &mut self.table_bits[0],
                tables.part(0),
                block,
            )?,
            table(
                &OFFSETS,
                modes >> 4,
                &mut self.table_bits[1],
                tables.part(1),
                block,
            )?,
            table(
                &MATCH_LENGTHS,
                modes >> 2,
                &mut self.table_bits[2],
                tables.part(2),
                block,
            )?,
        ];
        let bits = block.stream(block.0.len(), self.frame)?;
        self.execute(bits, state_bits, count, literals, tables)
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`new` reserved `2 * SLACK` bytes past `len`, which `limit` is at most"
    )]
    fn execute(
        &mut self,
        mut bits: Bits<'_>,
        [length_bits, offset_bits, run_bits]: [u8; 3],
        count: usize,
        literals: Literals<'_>,
        tables: &Tables,
    ) -> Result<()> {
        self.room(literals.count())?;
        let Tables { entries } = tables;
        let limit = self.len.min(self.at + self.block_max);
        let out = &mut self.out.room()[..limit + 2 * SLACK];
        let copier = wild::Wild::new(out, literals, self.at, (limit, self.len));
        let states = [
            bits.take(length_bits),
            bits.take(offset_bits) + (1 << STATE_BITS),
            bits.take(run_bits) + (2 << STATE_BITS),
        ];
        let start = bits.start;
        let mut sequences = Sequences {
            bits: Stream::new(bits),
            tables: entries,
            states,
            cursor: Cursor {
                at: self.at,
                left: literals.count(),
                room: copier.room(self.at, literals.count()),
                history: self.offsets,
            },
            left: count,
        };
        let (mut copier, ran) = if offset_bits == 0 {
            sequences.run::<true>(copier, entries[1 << STATE_BITS])
        } else {
            sequences.run::<false>(copier, 0)
        };
        ran?;
        let Sequences { bits, cursor, .. } = sequences;
        assert_eq!(cursor.room, copier.room(cursor.at, cursor.left));
        if bits.bits(start).left() != Some(0) {
            return Err(Error::Invalid(
                "a zstd block's sequences do not fill its bits",
            ));
        }
        self.offsets = cursor.history;
        self.at = copier.rest(cursor.left, cursor.at)?;
        Ok(())
    }
}

fn sequence_count(block: &mut Bytes<'_>) -> Result<usize> {
    Ok(match usize::from(block.byte()?) {
        first @ 0..128 => first,
        first @ 128..255 => ((first - 128) << 8) + usize::from(block.byte()?),
        _ => low(block.integer(2)?) as usize + 0x7f00,
    })
}

fn literals_size(sizes: u64, bits: u32) -> usize {
    low(sizes & ((1 << bits) - 1)) as usize
}

fn table(
    codes: &Codes,
    modes: u8,
    table_bits: &mut Option<u8>,
    (table, first): (&mut Table, u16),
    block: &mut Bytes<'_>,
) -> Result<u8> {
    match modes & 3 {
        0 => codes.default(table, table_bits, first),
        1 => codes.repeated(table, table_bits, first, block.byte()?)?,
        2 => codes.read(table, table_bits, first, block)?,
        _ => {}
    }
    table_bits.ok_or(Error::Invalid("a zstd block repeats a table of none"))
}

struct Sequences<'s, 'b> {
    bits: Stream<'b>,
    tables: &'s [u64; 4 << STATE_BITS],
    states: [u32; 3],
    cursor: Cursor,
    left: usize,
}

impl Sequences<'_, '_> {
    #[inline(never)]
    fn run<'o, const FIXED: bool>(
        &mut self,
        mut copier: wild::Wild<'o>,
        fixed: u64,
    ) -> (wild::Wild<'o>, Result<()>) {
        let (mut bits, mut states, mut cursor) = (self.bits, self.states, self.cursor);
        let (tables, mut left) = (self.tables, self.left);
        // Bound: `left` falls by one each round, from the block's count of sequences.
        while left > 0 {
            left -= 1;
            let sequence = match decode_sequence::<FIXED>(
                &mut bits,
                (tables, fixed),
                &mut states,
                &mut cursor.history,
                left > 0,
            ) {
                Ok(sequence) => sequence,
                Err(error) => return (copier, Err(error)),
            };
            #[cfg(feature = "fuzz")]
            assert_eq!(cursor.room, copier.room(cursor.at, cursor.left));
            #[expect(
                unsafe_code,
                reason = "the block's cursor, which this loop alone advances"
            )]
            // SAFETY: `cursor` starts at the block's first byte with its literals and
            // `copier.room`, in `Blocks::execute`, and advances by each sequence `copier` accepts.
            let (next, accepted) = unsafe { copier.sequence(cursor, sequence) };
            copier = next;
            if let Err(error) = accepted {
                return (copier, Err(error));
            }
            cursor.advance(sequence);
        }
        (self.bits, self.states, self.cursor, self.left) = (bits, states, cursor, left);
        (copier, Ok(()))
    }
}

const _: () = assert!(usize::BITS >= u32::BITS);

#[derive(Clone, Copy)]
struct Sequence {
    literals: usize,
    back: usize,
    length: usize,
}

impl Sequence {
    #[inline]
    fn signed_length(self) -> isize {
        isize::try_from(self.length).unwrap_or(isize::MAX)
    }

    #[inline]
    fn new(literals: u32, back: usize, length: u32) -> Sequence {
        Sequence {
            literals: literals as usize,
            back,
            length: length as usize,
        }
    }
}

#[derive(Clone, Copy)]
struct Cursor {
    at: usize,
    left: usize,
    room: isize,
    history: [usize; 3],
}

impl Cursor {
    #[inline]
    fn advance(&mut self, sequence: Sequence) {
        self.left -= sequence.literals;
        self.at += sequence.literals + sequence.length;
        self.room -= sequence.signed_length();
    }
}

#[inline]
fn decode_sequence<const FIXED: bool>(
    bits: &mut Stream<'_>,
    (tables, fixed): (&[u64; 4 << STATE_BITS], u64),
    states: &mut [u32; 3],
    history: &mut [usize; 3],
    more: bool,
) -> Result<Sequence> {
    let length = entry(tables, states[0]);
    let offset = if FIXED {
        Entry::unpack(fixed)
    } else {
        entry(tables, states[1])
    };
    let run = entry(tables, states[2]);

    let first = bits.peek().bits;
    let (offset_extra, run_extra) = (u32::from(offset.extra), u32::from(run.extra));
    let offset_value = offset.base + field(first, 0, offset.extra);
    let match_length = run.base + field(first, offset_extra, run.extra);
    let extra = offset_extra + run_extra;
    let mut all = first;
    let mut from = extra;
    if extra + u32::from(length.extra) + 3 * STATE_BITS > PEEK {
        (*bits, all) = refill(*bits, extra);
        from = 0;
    }
    let literal_length = length.base + field(all, from, length.extra);
    let lengths = from + u32::from(length.extra);
    let mut used = lengths;
    if more {
        let after = lengths + u32::from(length.bits);
        let last = lengths + (u32::from(length.bits) + u32::from(run.bits));
        states[0] = u32::from(length.next) + field(all, lengths, length.bits);
        states[2] = u32::from(run.next) + field(all, after, run.bits);
        if !FIXED {
            states[1] = u32::from(offset.next) + field(all, last, offset.bits);
        }
        used = last + u32::from(offset.bits);
    }
    bits.skip(used);
    let back = match offset.extra {
        0 => {
            let [first, second, third] = *history;
            let swap = literal_length == 0;
            *history = [pick(swap, second, first), pick(swap, first, second), third];
            history[0]
        }
        1 => distance(history, offset_value as usize, literal_length)?,
        _ => {
            let back = offset_value as usize - 3;
            #[cfg(feature = "fuzz")]
            let back = canary::offset(back);
            *history = [back, history[0], history[1]];
            back
        }
    };
    Ok(Sequence::new(literal_length, back, match_length))
}

#[inline]
fn field(bits: u64, at: u32, n: u8) -> u32 {
    #[cfg(feature = "fuzz")]
    assert!(n < 32);
    low(bits << at >> 1 >> (63 - u32::from(n)))
}

#[cold]
fn refused(what: &'static str) -> Error {
    Error::Invalid(what)
}

#[cold]
fn overflow(limit: usize, len: usize) -> Error {
    if limit == len {
        longer(len)
    } else {
        Error::Invalid("a zstd block decodes to too many bytes")
    }
}

#[cold]
#[inline]
fn refill(mut bits: Stream<'_>, extra: u32) -> (Stream<'_>, u64) {
    bits.skip(extra);
    let all = bits.peek().bits;
    (bits, all)
}

#[inline]
fn distance(history: &mut [usize; 3], value: usize, literals: u32) -> Result<usize> {
    #[cfg(feature = "fuzz")]
    assert!(value == 2 || value == 3);
    let [first, second, third] = *history;
    let distance = match value + usize::from(literals == 0) {
        2 => {
            *history = [second, first, third];
            return Ok(second);
        }
        3 => third,
        _ => first.wrapping_sub(1),
    };
    if distance == 0 {
        return Err(Error::Invalid("a zstd match reads from itself"));
    }
    *history = [distance, first, second];
    Ok(distance)
}

#[derive(Clone, Copy)]
enum Literals<'b> {
    Input(&'b [u8]),
    Held(&'b [MaybeUninit<u8>]),
    Output { start: usize, count: usize },
}

impl<'b> Literals<'b> {
    #[expect(
        clippy::indexing_slicing,
        reason = "`to` sized the held bytes for `size` literals and `SLACK` more"
    )]
    fn new(held: &'b [MaybeUninit<u8>], place: Option<usize>, size: usize) -> Literals<'b> {
        match place {
            Some(start) => Literals::Output { start, count: size },
            None => Literals::Held(&held[..size + SLACK]),
        }
    }

    fn count(self) -> usize {
        match self {
            Literals::Input(bytes) => bytes.len() - SLACK,
            Literals::Held(bytes) => bytes.len() - SLACK,
            Literals::Output { count, .. } => count,
        }
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "`literals_at` places the literals within the output room, and `held` is resized here"
)]
fn to<'b>(
    out: &'b mut output::Out,
    held: &'b mut Vec<MaybeUninit<u8>>,
    place: Option<usize>,
    size: usize,
) -> &'b mut [MaybeUninit<u8>] {
    if let Some(at) = place {
        return &mut out.room()[at..at + size];
    }
    output::resize(held, size + SLACK);
    #[cfg(feature = "fuzz")]
    canary::fill_held(held);
    &mut held[..size]
}

#[cfg(not(kani))]
fn write(to: &mut [MaybeUninit<u8>], from: &[u8]) {
    to.write_copy_of_slice(from);
}

#[cfg(kani)]
fn write(to: &mut [MaybeUninit<u8>], from: &[u8]) {
    assert_eq!(to.len(), from.len());
    for (to, &from) in to.iter_mut().zip(from) {
        to.write(from);
    }
}

#[derive(Clone, Copy)]
struct Bits<'a> {
    frame: &'a [u8],
    start: usize,
    at: usize,
}

#[derive(Clone, Copy)]
struct Span {
    start: usize,
    at: usize,
}

#[inline]
fn peek_at(frame: &[u8], at: usize) -> u64 {
    let first = at.wrapping_add(7).wrapping_sub(64) / 8;
    word(frame, first) << (at.wrapping_neg() % 8)
}

#[inline]
fn word(frame: &[u8], first: usize) -> u64 {
    if let Some(rest) = frame.get(first..)
        && let Some(bytes) = rest.first_chunk()
    {
        u64::from_le_bytes(*bytes)
    } else {
        0
    }
}

struct Peek {
    bits: u64,
    taken: u32,
}

#[inline]
fn low(value: u64) -> u32 {
    let [a, b, c, d, ..] = value.to_le_bytes();
    u32::from_le_bytes([a, b, c, d])
}

impl Peek {
    #[inline]
    fn take(&mut self, n: u8) -> u32 {
        #[cfg(feature = "fuzz")]
        assert!(n < 32);
        let n = u32::from(n);
        let value = low(self.bits >> 1 >> (63 - n));
        self.bits <<= n;
        self.taken += n;
        value
    }
}

impl<'a> Bits<'a> {
    #[expect(
        clippy::indexing_slicing,
        reason = "`Bytes::stream` took the stream from the frame"
    )]
    fn new(frame: &'a [u8], start: usize, end: usize) -> Result<Bits<'a>> {
        let last = frame[start..end].last().copied().unwrap_or(0);
        if last == 0 {
            #[cfg(feature = "fuzz")]
            if end > start && canary::unmarked_accepted() {
                return Ok(Bits {
                    frame,
                    start: start * 8,
                    at: end * 8,
                });
            }
            return Err(Error::Invalid("a zstd stream has no last bit"));
        }
        assert!(start >= 8);
        Ok(Bits {
            frame,
            start: start * 8,
            at: end * 8 - 1 - last.leading_zeros() as usize,
        })
    }

    #[inline]
    fn peek(&self) -> Peek {
        Peek {
            bits: peek_at(self.frame, self.at),
            taken: 0,
        }
    }

    #[inline]
    fn marked(&self) -> u64 {
        self.peek().bits | 1
    }

    #[inline]
    fn skip(&mut self, n: u32) {
        self.at = self.at.saturating_sub(n as usize);
    }

    #[inline]
    fn take(&mut self, n: u8) -> u32 {
        let value = self.peek().take(n);
        self.skip(u32::from(n));
        value
    }

    fn left(&self) -> Option<usize> {
        self.at.checked_sub(self.start)
    }

    fn span(&self) -> Span {
        Span {
            start: self.start,
            at: self.at,
        }
    }
}

#[derive(Clone, Copy)]
struct Reader {
    pos: usize,
    shift: u32,
}

impl Reader {
    fn new(at: usize) -> Reader {
        let shift = at.wrapping_neg() % 8;
        Reader {
            pos: ((at + shift) / 8).wrapping_sub(8),
            shift: low(shift as u64),
        }
    }

    #[inline]
    #[expect(
        clippy::indexing_slicing,
        clippy::expect_used,
        reason = "the test above keeps the window within the frame"
    )]
    fn load(self, frame: &[u8]) -> Option<u64> {
        let last = frame.len().checked_sub(8)?;
        if self.pos > last {
            return None;
        }
        let bytes = frame[self.pos..self.pos + 8]
            .first_chunk()
            .expect("8 bytes");
        Some((u64::from_le_bytes(*bytes) | 1) << self.shift)
    }

    #[inline]
    fn advance(&mut self, marked: u64) {
        let read = marked.trailing_zeros();
        self.pos = self.pos.wrapping_sub((read / 8) as usize);
        self.shift = read % 8;
    }

    fn at(self) -> usize {
        (self.pos.wrapping_mul(8)).wrapping_add(64 - self.shift as usize)
    }
}

#[derive(Clone, Copy)]
struct Stream<'a> {
    frame: &'a [u8],
    at: usize,
}

impl<'a> Stream<'a> {
    fn new(bits: Bits<'a>) -> Stream<'a> {
        Stream {
            frame: bits.frame,
            at: bits.at,
        }
    }

    #[inline]
    #[expect(clippy::expect_used, reason = "a range of 8 bytes")]
    fn peek(&self) -> Peek {
        let first = self.at.wrapping_add(7).wrapping_sub(64) / 8;
        let bits = self.frame.get(first..first + 8).map_or(0, |bytes| {
            u64::from_le_bytes(*bytes.first_chunk().expect("8 bytes"))
        });
        Peek {
            bits: bits << (self.at.wrapping_neg() % 8),
            taken: 0,
        }
    }

    #[inline]
    fn skip(&mut self, n: u32) {
        self.at = self.at.wrapping_sub(n as usize);
    }

    fn bits(self, start: usize) -> Bits<'a> {
        let at = if self.at > isize::MAX.unsigned_abs() {
            0
        } else {
            self.at
        };
        Bits {
            frame: self.frame,
            start,
            at,
        }
    }
}

struct Huffman {
    entries: Box<[u16; 1 << HUFFMAN_BITS]>,
    pairs: Option<Box<[u32; PAIRS]>>,
    paired: bool,
    longest: usize,
    lengths: [u16; HUFFMAN_BITS as usize + 1],
}

const WINDOW_BITS: usize = 56;
const _: () = assert!(WINDOW_BITS == 64 - 8);
const _: () = assert!(5 * HUFFMAN_BITS as usize <= WINDOW_BITS);

const PAIRS: usize = 1 << HUFFMAN_BITS;
const PAIR_ROOM: usize = 16;
const PAIR_ADVANCE: usize = 10;
const PAIR_LOOKUPS: usize = 5;
const _: () = assert!(PAIR_ADVANCE == PAIR_LOOKUPS * 2 && PAIR_ADVANCE <= PAIR_ROOM);

const PAIRED_LEAST: usize = 4096;
const PAIRED_SIXTEENTHS: usize = 13;

const WEIGHT_PEEKS: u32 = 256 / 8;
const WEIGHT_PEEK_STATES: usize = 4 * 2;
const _: () = assert!(WEIGHT_PEEKS as usize * WEIGHT_PEEK_STATES > 255);

impl Huffman {
    #[expect(
        clippy::indexing_slicing,
        reason = "a header of packed weights holds at most 128, in as many half bytes"
    )]
    fn read<'a>(&mut self, bytes: &mut Bytes<'a>, frame: &'a [u8]) -> Result<()> {
        let mut weights = [0u8; 256];
        let header = bytes.byte()?;
        let count = if header < 128 {
            fse_weights(bytes, frame, header, &mut weights)?
        } else {
            let count = usize::from(header - 127);
            let packed = bytes.take(count.div_ceil(2))?;
            let mut i = 0;
            // Bound: `i` counts up to `count`, at most 128.
            while i < count {
                weights[i] = packed[i / 2] >> (4 * (1 - i % 2)) & 15;
                i += 1;
            }
            count
        };
        self.of(&mut weights, count)
    }

    fn new() -> Huffman {
        let mut entries = Box::new([0; 1 << HUFFMAN_BITS]);
        touch(&mut entries[..]);
        Huffman {
            entries,
            pairs: None,
            paired: false,
            longest: HUFFMAN_BITS as usize,
            lengths: [0; HUFFMAN_BITS as usize + 1],
        }
    }

    #[expect(
        clippy::indexing_slicing,
        clippy::expect_used,
        reason = "the weights are at most `HUFFMAN_BITS`, and their shares sum to the table size, as the last assertion checks"
    )]
    fn of(&mut self, weights: &mut [u8; 256], count: usize) -> Result<()> {
        self.paired = false;
        assert!(count <= weights.len());
        if too_long(weights, count) {
            return Err(LONG_CODES);
        }
        let mut sum = 0u32;
        let mut i = 0;
        // Bound: `i` counts up to `count`, at most 256.
        while i < count {
            sum += (1u32 << weights[i]) >> 1;
            i += 1;
        }
        let bits = sum.checked_ilog2().ok_or(WEIGHTS)? + 1;
        let left = (1 << bits) - sum;
        if bits > HUFFMAN_BITS {
            return Err(LONG_CODES);
        }
        if !left.is_power_of_two() {
            return Err(WEIGHTS);
        }
        if count >= weights.len() {
            return Err(WEIGHTS);
        }
        weights[count] = u8::try_from(left.ilog2() + 1).expect("at most 11");
        weights[count + 1..].fill(0);
        let (sorted, starts) = by_weight(weights, count + 1);
        let ones = starts[2] - starts[1];
        if ones < 2 || ones % 2 != 0 {
            return Err(WEIGHTS);
        }
        self.longest = usize::try_from(bits).expect("at most 11");
        self.lengths = [0; HUFFMAN_BITS as usize + 1];
        let at = self.spread_codes(&sorted, &starts, bits);
        assert_eq!(at, 1 << HUFFMAN_BITS);
        Ok(())
    }

    #[expect(
        clippy::indexing_slicing,
        clippy::expect_used,
        reason = "the weights run to `bits`, at most `HUFFMAN_BITS`, and the caller checks that their runs fill the table"
    )]
    fn spread_codes(
        &mut self,
        sorted: &[u8; 256],
        starts: &[usize; HUFFMAN_BITS as usize + 2],
        bits: u32,
    ) -> usize {
        let scale = HUFFMAN_BITS - bits;
        let mut at = 0;
        let mut weight = 1;
        // Bound: `weight` counts up to `bits`, at most `HUFFMAN_BITS`.
        while weight <= bits {
            let symbols = &sorted[starts[weight as usize]..starts[weight as usize + 1]];
            let run = (1usize << (weight - 1)) << scale;
            let code = u16::try_from(bits + 1 - weight).expect("at most 11 bits");
            self.lengths[usize::from(code)] = u16::try_from(symbols.len()).expect("256 symbols");
            let end = at + symbols.len() * run;
            let region = &mut self.entries[at..end];
            match run {
                1 => runs::<1>(region, symbols, code),
                2 => runs::<2>(region, symbols, code),
                4 => runs::<4>(region, symbols, code),
                8 => runs::<8>(region, symbols, code),
                _ => long_runs(region, symbols, code, run),
            }
            at = end;
            weight += 1;
        }
        at
    }

    fn pair(&mut self, size: usize, compressed: usize) -> bool {
        if size < PAIRED_LEAST || 16 * compressed > PAIRED_SIXTEENTHS * size {
            return false;
        }
        if !self.paired {
            self.build_pairs();
            self.paired = true;
        }
        true
    }

    #[expect(
        clippy::indexing_slicing,
        clippy::expect_used,
        reason = "`of` set the lengths of the same table, whose runs sum to `PAIRS`, as the last assertion checks"
    )]
    fn build_pairs(&mut self) {
        let mut pairs = match self.pairs.take() {
            Some(pairs) => pairs,
            None => Box::new([0; PAIRS]),
        };
        let mut row = [0u32; PAIRS / 2];
        let mut at = 0;
        let mut n = HUFFMAN_BITS;
        // Bound: `n` counts down from `HUFFMAN_BITS` to 1.
        while n >= 1 {
            let count = usize::from(self.lengths[n as usize]);
            if count != 0 {
                let run = PAIRS >> n;
                let first_bits = u8::try_from(n).expect("at most 11");
                pair_row(&self.entries, n, first_bits, &mut row);
                let end = at + count * run;
                let (to, from) = (&mut pairs[at..end], &self.entries[at..end]);
                assert_eq!(from[0].to_le_bytes()[0], first_bits);
                match run {
                    1 => pair_runs::<1>(to, from, &row),
                    2 => pair_runs::<2>(to, from, &row),
                    4 => pair_runs::<4>(to, from, &row),
                    8 => pair_runs::<8>(to, from, &row),
                    _ => long_pair_runs(to, from, &row[..run]),
                }
                at = end;
            }
            n -= 1;
        }
        assert_eq!(at, PAIRS);
        self.pairs = Some(pairs);
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`k` is below `N`, and `rounds` keeps each place at or before the end of its part"
    )]
    fn decode_paired<const N: usize>(
        &self,
        frame: &[u8],
        spans: [Span; N],
        out: &mut [MaybeUninit<u8>],
        part: usize,
    ) -> Result<()> {
        assert!(N * part >= out.len() && (N - 1) * part <= out.len());
        let mut ends = [0; N];
        let mut at = [0; N];
        let mut readers = [Reader { pos: 0, shift: 0 }; N];
        let mut k = 0;
        // Bound: `k` counts up to `N`.
        while k < N {
            ends[k] = ((k + 1) * part).min(out.len());
            at[k] = k * part;
            readers[k] = Reader::new(spans[k].at);
            k += 1;
        }
        // Bound: each pass writes a byte or more of every part, up to its end, as the assertion
        // below checks, and a pass with no room in some part ends the loop.
        loop {
            let rounds = rounds(&ends, &at);
            let before = at;
            if rounds == 0 || !self.pair_windows(frame, out, &mut readers, &mut at, rounds) {
                break;
            }
            assert!(
                moved(&before, &at, rounds),
                "each window writes a byte or more of every part"
            );
        }
        let mut k = 0;
        // Bound: `k` counts up to `N`.
        while k < N {
            let bits = Bits {
                frame,
                start: spans[k].start,
                at: readers[k].at(),
            };
            let finished = self.decode(bits, &mut out[at[k]..ends[k]]);
            #[cfg(feature = "fuzz")]
            let finished = finished.or_else(|error| match N {
                4 => canary::four_stream_end(error),
                _ => Err(error),
            });
            finished?;
            k += 1;
        }
        Ok(())
    }

    #[inline]
    #[expect(
        clippy::indexing_slicing,
        clippy::panic,
        clippy::unreachable,
        reason = "`k` is below `N`, the caller built the pairs, and the assertion keeps each window in the output"
    )]
    fn pair_windows<const N: usize>(
        &self,
        frame: &[u8],
        out: &mut [MaybeUninit<u8>],
        readers: &mut [Reader; N],
        at: &mut [usize; N],
        rounds: usize,
    ) -> bool {
        let (true, Some(pairs)) = (self.paired, &self.pairs) else {
            unreachable!("a section decodes two at a time by pairs built");
        };
        let Some(last) = out.len().checked_sub(PAIR_ROOM) else {
            return false;
        };
        let mut round = 0;
        // Bound: `round` counts up to `rounds`.
        while round < rounds {
            let Some(mut marked) = windows(frame, readers) else {
                return false;
            };
            let mut written = [0usize; N];
            let mut lookup = 0;
            // Bound: `lookup` counts up to `PAIR_LOOKUPS`.
            while lookup < PAIR_LOOKUPS {
                let mut k = 0;
                // Bound: `k` counts up to `N`.
                while k < N {
                    let index =
                        usize::try_from(marked[k] >> (64 - HUFFMAN_BITS)).unwrap_or_default();
                    let pair = pairs[index % (1 << HUFFMAN_BITS)];
                    marked[k] = marked[k].wrapping_shl(pair);
                    let end = written[k].min(PAIR_ROOM - 2);
                    assert!(at[k] <= last);
                    let Some(to) = out[at[k]..at[k] + PAIR_ROOM].first_chunk_mut::<PAIR_ROOM>()
                    else {
                        panic!("room for five lookups");
                    };
                    write(&mut to[end..end + 2], &(pair >> 8).to_le_bytes()[..2]);
                    written[k] = end + (pair >> 30) as usize;
                    k += 1;
                }
                lookup += 1;
            }
            let mut k = 0;
            // Bound: `k` counts up to `N`.
            while k < N {
                readers[k].advance(marked[k]);
                at[k] += written[k];
                k += 1;
            }
            round += 1;
        }
        true
    }

    #[inline]
    #[expect(
        clippy::indexing_slicing,
        reason = "the place is taken modulo the table size"
    )]
    fn symbol(&self, bits: &mut u64) -> u8 {
        let at = usize::try_from(*bits >> (64 - HUFFMAN_BITS)).unwrap_or_default();
        let entry = self.entries[at % (1 << HUFFMAN_BITS)];
        *bits = bits.wrapping_shl(u32::from(entry));
        entry.to_le_bytes()[1]
    }

    fn decode(&self, bits: Bits<'_>, out: &mut [MaybeUninit<u8>]) -> Result<()> {
        match self.longest {
            ..=8 => self.decode_by::<7>(bits, out),
            9 => self.decode_by::<6>(bits, out),
            _ => self.decode_by::<5>(bits, out),
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`done` counts whole chunks of the output, and `i` is below `S`"
    )]
    fn decode_by<const S: usize>(&self, bits: Bits<'_>, out: &mut [MaybeUninit<u8>]) -> Result<()> {
        assert!(S * self.longest <= WINDOW_BITS);
        let mut reader = Reader::new(bits.at);
        let (chunks, _rest) = out.as_chunks_mut::<S>();
        let mut done = 0;
        // Bound: `done` counts up to the output's whole chunks.
        while done < chunks.len() {
            let Some(mut marked) = reader.load(bits.frame) else {
                break;
            };
            let mut i = 0;
            // Bound: `i` counts up to `S`.
            while i < S {
                chunks[done][i] = MaybeUninit::new(self.symbol(&mut marked));
                i += 1;
            }
            reader.advance(marked);
            done += 1;
        }
        let bits = Bits {
            at: reader.at(),
            ..bits
        };
        self.finish(bits, &mut out[done * S..])
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`k` counts whole chunks of the output, and `i` is below their length"
    )]
    fn finish(&self, mut bits: Bits<'_>, out: &mut [MaybeUninit<u8>]) -> Result<()> {
        let (chunks, rest) = out.as_chunks_mut::<5>();
        let mut k = 0;
        // Bound: `k` counts up to the output's whole chunks.
        while k < chunks.len() {
            let mut marked = bits.marked();
            let mut i = 0;
            // Bound: `i` counts up to 5.
            while i < 5 {
                chunks[k][i] = MaybeUninit::new(self.symbol(&mut marked));
                i += 1;
            }
            bits.skip(marked.trailing_zeros());
            k += 1;
        }
        let mut marked = bits.marked();
        let mut i = 0;
        // Bound: `i` counts up to the fewer than 5 bytes left.
        while i < rest.len() {
            rest[i] = MaybeUninit::new(self.symbol(&mut marked));
            i += 1;
        }
        bits.skip(marked.trailing_zeros());
        match bits.left() {
            Some(0) => Ok(()),
            Some(_) => Err(Error::Invalid(BITS_LEFT)),
            None => Err(Error::Invalid(PAST_START)),
        }
    }

    fn decode_four(
        &self,
        frame: &[u8],
        spans: [Span; 4],
        out: &mut [MaybeUninit<u8>],
    ) -> Result<()> {
        match self.longest {
            ..=8 => self.decode_four_by::<7>(frame, spans, out),
            9 => self.decode_four_by::<6>(frame, spans, out),
            _ => self.decode_four_by::<5>(frame, spans, out),
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`quads` counts whole chunks of every quarter"
    )]
    fn decode_four_by<const S: usize>(
        &self,
        frame: &[u8],
        spans: [Span; 4],
        out: &mut [MaybeUninit<u8>],
    ) -> Result<()> {
        assert!(S * self.longest <= WINDOW_BITS);
        let quarter = quarter(out.len())?;
        let (a, b, c, d) = quarters(out, quarter);
        let mut readers = [
            Reader::new(spans[0].at),
            Reader::new(spans[1].at),
            Reader::new(spans[2].at),
            Reader::new(spans[3].at),
        ];
        let done = quads::<S>(
            self,
            frame,
            &mut readers,
            &mut *a,
            &mut *b,
            &mut *c,
            &mut *d,
        );
        self.finish_quarter(frame, spans[0].start, readers[0], &mut a[done..])?;
        self.finish_quarter(frame, spans[1].start, readers[1], &mut b[done..])?;
        self.finish_quarter(frame, spans[2].start, readers[2], &mut c[done..])?;
        self.finish_quarter(frame, spans[3].start, readers[3], &mut d[done..])
    }

    fn finish_quarter(
        &self,
        frame: &[u8],
        start: usize,
        reader: Reader,
        out: &mut [MaybeUninit<u8>],
    ) -> Result<()> {
        let bits = Bits {
            frame,
            start,
            at: reader.at(),
        };
        let finished = self.finish(bits, out);
        #[cfg(feature = "fuzz")]
        let finished = finished.or_else(canary::four_stream_end);
        finished
    }
}

#[inline]
#[expect(clippy::indexing_slicing, reason = "`at` is below `S`")]
fn quad<const S: usize>(
    huffman: &Huffman,
    marked: &mut [u64; 4],
    a: &mut [MaybeUninit<u8>; S],
    b: &mut [MaybeUninit<u8>; S],
    c: &mut [MaybeUninit<u8>; S],
    d: &mut [MaybeUninit<u8>; S],
) {
    let mut at = 0;
    // Bound: `at` counts up to `S`.
    while at < S {
        a[at] = MaybeUninit::new(huffman.symbol(&mut marked[0]));
        b[at] = MaybeUninit::new(huffman.symbol(&mut marked[1]));
        c[at] = MaybeUninit::new(huffman.symbol(&mut marked[2]));
        d[at] = MaybeUninit::new(huffman.symbol(&mut marked[3]));
        at += 1;
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "`count` is at most the count of chunks of every quarter"
)]
fn quads<const S: usize>(
    huffman: &Huffman,
    frame: &[u8],
    readers: &mut [Reader; 4],
    a: &mut [MaybeUninit<u8>],
    b: &mut [MaybeUninit<u8>],
    c: &mut [MaybeUninit<u8>],
    d: &mut [MaybeUninit<u8>],
) -> usize {
    let (a, b) = (a.as_chunks_mut::<S>().0, b.as_chunks_mut::<S>().0);
    let (c, d) = (c.as_chunks_mut::<S>().0, d.as_chunks_mut::<S>().0);
    let count = a.len().min(b.len()).min(c.len()).min(d.len());
    let (a, b) = (&mut a[..count], &mut b[..count]);
    let (c, d) = (&mut c[..count], &mut d[..count]);
    fill(huffman, frame, readers, a, b, c, d) * S
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "the quarters hold as many chunks, and `done` is below the count"
)]
fn fill<const S: usize>(
    huffman: &Huffman,
    frame: &[u8],
    readers: &mut [Reader; 4],
    a: &mut [[MaybeUninit<u8>; S]],
    b: &mut [[MaybeUninit<u8>; S]],
    c: &mut [[MaybeUninit<u8>; S]],
    d: &mut [[MaybeUninit<u8>; S]],
) -> usize {
    let mut loads = wild::Loads::new(frame, *readers);
    let mut done = 0;
    // Bound: `done` counts up to the count of chunks.
    while done < a.len() {
        let Some(mut marked) = loads.next(frame) else {
            break;
        };
        quad(
            huffman,
            &mut marked,
            &mut a[done],
            &mut b[done],
            &mut c[done],
            &mut d[done],
        );
        loads.advance(marked);
        done += 1;
    }
    *readers = loads.readers();
    done
}

type QuarterRefs<'o> = (
    &'o mut [MaybeUninit<u8>],
    &'o mut [MaybeUninit<u8>],
    &'o mut [MaybeUninit<u8>],
    &'o mut [MaybeUninit<u8>],
);

#[inline]
#[expect(clippy::indexing_slicing, reason = "`k` is below `N`")]
fn windows<const N: usize>(frame: &[u8], readers: &[Reader; N]) -> Option<[u64; N]> {
    let mut marked = [0; N];
    let mut k = 0;
    // Bound: `k` counts up to `N`.
    while k < N {
        marked[k] = readers[k].load(frame)?;
        k += 1;
    }
    Some(marked)
}

#[expect(clippy::indexing_slicing, reason = "`k` is below `N`")]
fn rounds<const N: usize>(ends: &[usize; N], at: &[usize; N]) -> usize {
    let mut rounds = usize::MAX;
    let mut k = 0;
    // Bound: `k` counts up to `N`.
    while k < N {
        let room = (ends[k] - at[k]).saturating_sub(PAIR_ROOM - PAIR_ADVANCE) / PAIR_ADVANCE;
        rounds = rounds.min(room);
        k += 1;
    }
    rounds
}

#[expect(clippy::indexing_slicing, reason = "`k` is below `N`")]
fn moved<const N: usize>(before: &[usize; N], at: &[usize; N], rounds: usize) -> bool {
    let mut k = 0;
    // Bound: `k` counts up to `N`.
    while k < N {
        if at[k] < before[k] + rounds {
            return false;
        }
        k += 1;
    }
    true
}

#[expect(
    clippy::indexing_slicing,
    reason = "`of` checked `count` against the weights"
)]
fn too_long(weights: &[u8; 256], count: usize) -> bool {
    let mut i = 0;
    // Bound: `i` counts up to `count`, at most 256.
    while i < count {
        if u32::from(weights[i]) > HUFFMAN_BITS {
            return true;
        }
        i += 1;
    }
    false
}

#[expect(
    clippy::indexing_slicing,
    reason = "`read_counts` bounds `symbols` by the counts, and a stream holds at most 255 weights"
)]
fn fse_weights<'a>(
    bytes: &mut Bytes<'a>,
    frame: &'a [u8],
    header: u8,
    weights: &mut [u8; 256],
) -> Result<usize> {
    let mut inner = Bytes(bytes.take(usize::from(header))?);
    let end = frame.len() - bytes.0.len();
    let frame = &frame[..end];
    let mut counts = [0; 256];
    let (log, symbols) = read_counts(&mut inner, &mut counts, 6)?;
    let table = states(log, &counts[..symbols])?;
    let mut bits = inner.stream(inner.0.len(), frame)?;
    let first = bits.take(log);
    let mut state = [first, bits.take(log)];
    if bits.left().is_none() {
        return Err(WEIGHTS);
    }
    let mut count = 0;
    let mut ended = false;
    let mut peeks = 0;
    // Bound: 32 peeks of eight states read more than the 255 weights any stream holds, and the
    // weights' places wrap only past those.
    while peeks < WEIGHT_PEEKS && !ended {
        let left = bits.left();
        let mut peek = bits.peek();
        ended = weight_peek(&table, &mut state, &mut peek, left, weights, &mut count);
        bits.skip(peek.taken);
        peeks += 1;
    }
    if !ended || count > 255 {
        return Err(WEIGHTS);
    }
    let last = state[usize::from(count % 2 == 1)];
    weights[count] = table[last as usize % WEIGHT_STATES].to_le_bytes()[1];
    Ok(count + 1)
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "the places are taken modulo the array sizes"
)]
fn weight_peek(
    table: &[u32; WEIGHT_STATES],
    state: &mut [u32; 2],
    peek: &mut Peek,
    left: Option<usize>,
    weights: &mut [u8; 256],
    count: &mut usize,
) -> bool {
    let mut k = 0;
    // Bound: `k` counts up to `WEIGHT_PEEK_STATES`, four rounds of the two states.
    while k < WEIGHT_PEEK_STATES {
        #[cfg(feature = "fuzz")]
        assert!((state[k % 2] as usize) < WEIGHT_STATES);
        let entry = table[state[k % 2] as usize % WEIGHT_STATES];
        weights[*count % 256] = entry.to_le_bytes()[1];
        *count += 1;
        state[k % 2] = (entry >> 16) + peek.take(entry.to_le_bytes()[0]);
        let past = match left {
            Some(left) => peek.taken as usize > left,
            None => true,
        };
        if past {
            return true;
        }
        k += 1;
    }
    false
}

#[expect(
    clippy::indexing_slicing,
    clippy::expect_used,
    reason = "places are taken modulo the array sizes, and weights run to `HUFFMAN_BITS`"
)]
fn by_weight(
    weights: &[u8; 256],
    symbols: usize,
) -> ([u8; 256], [usize; HUFFMAN_BITS as usize + 2]) {
    const WEIGHTS: usize = 16;
    let quarter = symbols.div_ceil(4);
    assert!(quarter <= 64);
    let mut counts = [[0u8; WEIGHTS]; 4];
    let mut at = 0;
    // Bound: `at` counts up to `quarter`, at most 64.
    while at < quarter {
        let mut part = 0;
        // Bound: `part` counts up to 4.
        while part < 4 {
            counts[part][usize::from(weights[(quarter * part + at) % 256]) % WEIGHTS] += 1;
            part += 1;
        }
        at += 1;
    }
    let mut places = [[0u8; WEIGHTS]; 4];
    let mut starts = [0usize; HUFFMAN_BITS as usize + 2];
    let mut before = 0usize;
    let mut weight = 0;
    // Bound: `weight` counts up to `HUFFMAN_BITS`.
    while weight <= HUFFMAN_BITS as usize {
        starts[weight] = before;
        let mut part = 0;
        // Bound: `part` counts up to 4.
        while part < 4 {
            places[part][weight] = u8::try_from(before).unwrap_or(u8::MAX);
            before += usize::from(counts[part][weight]);
            part += 1;
        }
        weight += 1;
    }
    starts[HUFFMAN_BITS as usize + 1] = before;
    assert_eq!(before, 4 * quarter);
    let mut sorted = [0u8; 256];
    let mut at = 0;
    // Bound: `at` counts up to `quarter`, at most 64.
    while at < quarter {
        let mut part = 0;
        // Bound: `part` counts up to 4.
        while part < 4 {
            let symbol = (quarter * part + at) % 256;
            let weight = usize::from(weights[symbol]) % WEIGHTS;
            let place = places[part][weight];
            sorted[usize::from(place)] = u8::try_from(symbol).expect("256 symbols");
            places[part][weight] = place.wrapping_add(1);
            part += 1;
        }
        at += 1;
    }
    (sorted, starts)
}

#[expect(
    clippy::indexing_slicing,
    reason = "the assertion keeps `k` below the runs"
)]
fn runs<const N: usize>(region: &mut [u16], symbols: &[u8], code: u16) {
    let (runs, rest) = region.as_chunks_mut::<N>();
    assert!(rest.is_empty() && runs.len() == symbols.len());
    let mut k = 0;
    // Bound: `k` counts up to the symbols, as many as the runs.
    while k < symbols.len() {
        runs[k] = [code | u16::from(symbols[k]) << 8; N];
        k += 1;
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "`k` counts the runs of `run` the region holds"
)]
fn long_runs(region: &mut [u16], symbols: &[u8], code: u16, run: usize) {
    let runs = region
        .len()
        .checked_div(run)
        .unwrap_or(0)
        .min(symbols.len());
    let mut k = 0;
    // Bound: `k` counts up to the runs.
    while k < runs {
        region[k * run..(k + 1) * run].fill(code | u16::from(symbols[k]) << 8);
        k += 1;
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "`rest` is below `PAIRS >> n`, at most `PAIRS / 2`, and the entry is taken modulo `PAIRS`"
)]
fn pair_row(entries: &[u16; PAIRS], n: u32, first_bits: u8, row: &mut [u32; PAIRS / 2]) {
    let run = PAIRS >> n;
    assert!(run <= row.len());
    let mut rest = 0;
    // Bound: `rest` counts up to `run`.
    while rest < run {
        let [second_bits, second] = entries[(rest << n) % PAIRS].to_le_bytes();
        let both = n + u32::from(second_bits) <= HUFFMAN_BITS;
        row[rest] = pick(
            both,
            u32::from_le_bytes([first_bits + second_bits, 0, second, 2 << 6]),
            u32::from_le_bytes([first_bits, 0, 0, 1 << 6]),
        );
        rest += 1;
    }
    assert!(
        at_most_two(&row[..run]),
        "a pair holds two symbols at most, as `PAIR_ADVANCE` counts"
    );
}

#[expect(clippy::indexing_slicing, reason = "`k` is below the row's length")]
fn at_most_two(row: &[u32]) -> bool {
    let mut k = 0;
    // Bound: `k` counts up to the row's length.
    while k < row.len() {
        if row[k] >> 30 > 2 {
            return false;
        }
        k += 1;
    }
    true
}

#[expect(
    clippy::indexing_slicing,
    clippy::expect_used,
    reason = "a row of `PAIRS / 2` holds every run of 8 or fewer, and `k` is below both runs' count"
)]
fn pair_runs<const N: usize>(to: &mut [u32], from: &[u16], row: &[u32]) {
    let row = row.first_chunk::<N>().expect("a row of N");
    let (to, _rest) = to.as_chunks_mut::<N>();
    let (from, _rest) = from.as_chunks::<N>();
    let runs = to.len().min(from.len());
    let mut k = 0;
    // Bound: `k` counts up to the runs.
    while k < runs {
        let first = u32::from(from[k][0].to_le_bytes()[1]) << 8;
        let mut j = 0;
        // Bound: `j` counts up to `N`.
        while j < N {
            to[k][j] = row[j] | first;
            j += 1;
        }
        k += 1;
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "`k` counts the runs of the row's length that both hold, and `j` is below it"
)]
fn long_pair_runs(to: &mut [u32], from: &[u16], row: &[u32]) {
    let run = row.len();
    let runs = to.len().checked_div(run).unwrap_or(0);
    let runs = runs.min(from.len().checked_div(run).unwrap_or(0));
    let mut k = 0;
    // Bound: `k` counts up to the runs.
    while k < runs {
        let first = u32::from(from[k * run].to_le_bytes()[1]) << 8;
        let to = &mut to[k * run..(k + 1) * run];
        let mut j = 0;
        // Bound: `j` counts up to the row's length.
        while j < run {
            to[j] = row[j] | first;
            j += 1;
        }
        k += 1;
    }
}

const FOUR_STREAMS_LEAST: usize = 6;

fn quarter(len: usize) -> Result<usize> {
    if len < FOUR_STREAMS_LEAST {
        return Err(QUARTERS);
    }
    let quarter = len.div_ceil(4);
    if 3 * quarter > len {
        return Err(QUARTERS);
    }
    Ok(quarter)
}

fn quarters(out: &mut [MaybeUninit<u8>], quarter: usize) -> QuarterRefs<'_> {
    let (a, rest) = out.split_at_mut(quarter);
    let (b, rest) = rest.split_at_mut(quarter);
    let (c, d) = rest.split_at_mut(quarter);
    (a, b, c, d)
}

#[expect(
    clippy::indexing_slicing,
    reason = "`first` is below the memory's length"
)]
fn touch<T: Copy + Default>(memory: &mut [T]) {
    let step = (4096 / size_of::<T>()).max(1);
    let mut first = 0;
    // Bound: `first` moves `step` places a round through the memory.
    while first < memory.len() {
        memory[first] = std::hint::black_box(T::default());
        first += step;
    }
}

pub(crate) const BITS_LEFT: &str = "a zstd literal stream has bits left over";
pub(crate) const PAST_START: &str = "a zstd literal stream reads past its start";
const QUARTERS: Error = Error::Invalid("a zstd block has too few literals for four streams");
const WEIGHTS: Error = Error::Invalid("a zstd Huffman table is malformed");
const LONG_CODES: Error = Error::Invalid(LONG_CODES_MESSAGE);
const LONG_CODES_MESSAGE: &str = "a zstd Huffman code is longer than 11 bits";
const COUNTS: Error = Error::Invalid("a zstd table is malformed");

fn malformed_counts() -> Error {
    COUNTS
}

fn cut() -> Error {
    CUT
}

#[inline]
fn peek_bits(data: &[u8], at: usize, n: u32) -> u32 {
    #[cfg(feature = "fuzz")]
    assert!(n <= 16);
    u32::from_le_bytes(window(data, at / 8)) >> (at % 8) & ((1 << n) - 1)
}

#[inline]
fn window(data: &[u8], first: usize) -> [u8; 4] {
    if let Some(rest) = data.get(first..)
        && let Some(window) = rest.first_chunk::<4>()
    {
        *window
    } else {
        tail(data, first)
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "`first + k` is below the data's length"
)]
fn tail(data: &[u8], first: usize) -> [u8; 4] {
    let mut window = [0; 4];
    let mut k = 0;
    // Bound: `k` counts up to 4.
    while k < 4 && first < data.len() && k < data.len() - first {
        window[k] = data[first + k];
        k += 1;
    }
    window
}

#[expect(clippy::expect_used, reason = "`peek_bits` reads 4 bits here")]
fn read_counts(bytes: &mut Bytes<'_>, counts: &mut [i16], max_log: u8) -> Result<(u8, usize)> {
    let log = u8::try_from(peek_bits(bytes.0, 0, 4)).expect("four bits") + 5;
    if log > max_log {
        return Err(COUNTS);
    }
    let (symbols, at) = counts_of(bytes.0, counts, log)?;
    bytes.take(at.div_ceil(8))?;
    Ok((log, symbols))
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    clippy::expect_used,
    reason = "a count takes at most 10 bits, and `symbols` is checked against the counts"
)]
fn counts_of(data: &[u8], counts: &mut [i16], log: u8) -> Result<(usize, usize)> {
    let mut at = 4;
    let mut left = 1u32 << log;
    let mut symbols = 0;
    // Bound: each round writes `counts[symbols]` for a larger `symbols`, and the slice's length
    // refuses the rest.
    while left > 0 {
        let bits = (left + 1).ilog2() + 1;
        let value = peek_bits(data, at, bits);
        let low = value & ((1 << (bits - 1)) - 1);
        let short = (1 << bits) - 2 - left;
        let value = if low < short {
            at += bits as usize - 1;
            low
        } else {
            at += bits as usize;
            if value == low { value } else { value - short }
        };
        let count = i16::try_from(value).expect("at most 2^9 + 1") - 1;
        if symbols >= counts.len() {
            return Err(malformed_counts());
        }
        counts[symbols] = count;
        symbols += 1;
        left = match left.checked_sub(u32::from(count.unsigned_abs())) {
            Some(left) => left,
            None => return Err(malformed_counts()),
        };
        if count == 0 {
            zeroes(data, &mut at, &mut symbols, counts.len())?;
        }
        if at > data.len() * 8 {
            return Err(cut());
        }
    }
    if symbols > counts.len() {
        return Err(malformed_counts());
    }
    Ok((symbols, at))
}

#[inline]
fn zeroes(data: &[u8], at: &mut usize, symbols: &mut usize, len: usize) -> Result<()> {
    // Bound: each round that goes on adds 3 to `symbols`, which the slice's length ends.
    loop {
        let zeroes = peek_bits(data, *at, 2);
        *at += 2;
        *symbols += zeroes as usize;
        if zeroes < 3 {
            return Ok(());
        }
        if *symbols > len {
            return Err(malformed_counts());
        }
    }
}

const SPREAD_ORDER_LEN: usize = (1 << STATE_BITS) + 8;

fn spread<T: Copy + From<u8>, const SLOTS: usize>(
    log: u8,
    counts: &[i16],
    symbols: &mut [T; SLOTS],
    next: &mut [u16],
) -> Result<()> {
    assert!(SLOTS <= 1 << STATE_BITS);
    assert!(1 << log <= SLOTS);
    assert!(counts.len() <= 256);
    assert!(next.len() >= counts.len());
    let size = 1usize << log;
    let mut order = [0u8; SPREAD_ORDER_LEN];
    let high = lay_out(size, counts, symbols, next, &mut order)?;
    scatter(size, high, &order, symbols);
    Ok(())
}

#[expect(
    clippy::indexing_slicing,
    reason = "places are masked to the slots, and the assertions in `spread` bound the rest"
)]
#[inline]
fn lay_out<T: Copy + From<u8>, const SLOTS: usize>(
    size: usize,
    counts: &[i16],
    symbols: &mut [T; SLOTS],
    next: &mut [u16],
    order: &mut [u8; SPREAD_ORDER_LEN],
) -> Result<usize> {
    let mut high = size;
    let mut total = 0usize;
    #[cfg(feature = "fuzz")]
    let mut masked = false;
    for (at, &count) in counts.iter().enumerate() {
        let symbol = u8::try_from(at).unwrap_or(u8::MAX);
        next[at] = count.unsigned_abs();
        if count < 0 {
            high = high.wrapping_sub(1);
            #[cfg(feature = "fuzz")]
            {
                masked |= high >= SLOTS;
            }
            symbols[high % SLOTS] = T::from(symbol);
            continue;
        }
        let count = usize::from(count.unsigned_abs());
        let mut done = 0;
        // Bound: `done` grows by 8 each round until it reaches `count`, which is below 2^15.
        while done < count {
            #[cfg(feature = "fuzz")]
            {
                masked |= total + done >= SLOTS;
            }
            let at = (total + done) % SLOTS;
            order[at..at + 8].copy_from_slice(&[symbol; 8]);
            done += 8;
        }
        total += count;
    }
    if total != high {
        return Err(COUNTS);
    }
    #[cfg(feature = "fuzz")]
    assert!(!masked);
    Ok(high)
}

#[expect(
    clippy::indexing_slicing,
    clippy::expect_used,
    reason = "places are masked to the table, and `lay_out` checked that `high` is the total"
)]
#[inline]
fn scatter<T: Copy + From<u8>, const SLOTS: usize>(
    size: usize,
    high: usize,
    order: &[u8; SPREAD_ORDER_LEN],
    symbols: &mut [T; SLOTS],
) {
    let mask = size - 1;
    let step = size / 2 + size / 8 + 3;
    assert!(!step.is_multiple_of(2));
    let mut at = 0;
    if high == size {
        for &[first, second] in order[..size].as_chunks::<2>().0 {
            symbols[at] = T::from(first);
            symbols[(at + step) & mask] = T::from(second);
            at = (at + 2 * step) & mask;
        }
    } else if high > 0 {
        let mut skips = size - high;
        for &symbol in &order[..high] {
            symbols[at] = T::from(symbol);
            at = (at + step) & mask;
            // Bound: the odd step walks one cycle through all `size` places, so the walk skips
            // each of the `size - high` places at or above `high` once, which `skips` counts.
            while at >= high {
                skips = skips
                    .checked_sub(1)
                    .expect("the walk skips each place at or above `high` once");
                at = (at + step) & mask;
            }
        }
        assert_eq!(skips, 0);
    }
    assert_eq!(at, 0);
}

const WEIGHT_STATES: usize = 1 << 6;

#[expect(
    clippy::indexing_slicing,
    reason = "a symbol is a byte, `next` has 256 places, and `k` is below the table's size"
)]
fn states(log: u8, counts: &[i16]) -> Result<[u32; WEIGHT_STATES]> {
    let mut next = [0u16; 256];
    let mut symbols = [0u8; WEIGHT_STATES];
    spread(log, counts, &mut symbols, &mut next)?;
    let mut states = [0; WEIGHT_STATES];
    let size = (1usize << log).min(WEIGHT_STATES);
    let mut k = 0;
    // Bound: `k` counts up to the table's size, at most `WEIGHT_STATES`.
    while k < size {
        let symbol = symbols[k];
        let (bits, after) = next_state(log, &mut next[usize::from(symbol)]);
        states[k] = u32::from(bits) | u32::from(symbol) << 8 | u32::from(after) << 16;
        k += 1;
    }
    Ok(states)
}

#[inline]
#[expect(clippy::expect_used, reason = "the base-2 logarithm of 16 bits")]
fn next_state(log: u8, next: &mut u16) -> (u8, u16) {
    let bits = log - u8::try_from(next.ilog2()).expect("a log");
    let after = (*next << bits) - (1 << log);
    *next += 1;
    (bits, after)
}

#[derive(Clone, Copy, Default)]
struct Entry {
    base: u32,
    next: u16,
    bits: u8,
    extra: u8,
}

impl Entry {
    fn pack(self) -> u64 {
        u64::from(self.base)
            | u64::from(self.next) << 32
            | u64::from(self.bits) << 48
            | u64::from(self.extra) << 56
    }

    #[inline]
    fn unpack(word: u64) -> Entry {
        let [_, _, _, _, next_low, next_high, bits, extra] = word.to_le_bytes();
        Entry {
            base: low(word),
            next: u16::from_le_bytes([next_low, next_high]),
            bits,
            extra,
        }
    }
}

type Table = [u64; 1 << STATE_BITS];

struct Tables {
    entries: Box<[u64; 4 << STATE_BITS]>,
}

impl Tables {
    fn new() -> Tables {
        let mut entries = Box::new([0; 4 << STATE_BITS]);
        touch(&mut entries[..]);
        Tables { entries }
    }

    #[expect(
        clippy::indexing_slicing,
        clippy::expect_used,
        clippy::panic,
        reason = "`part` is one of three tables, of 512 entries each"
    )]
    fn part(&mut self, part: usize) -> (&mut Table, u16) {
        let first = part << STATE_BITS;
        let Some(table) = self.entries[first..].first_chunk_mut() else {
            panic!("three tables");
        };
        let first = u16::try_from(first).expect("three tables of 512");
        (table, first)
    }
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "the state is taken modulo the size of the tables"
)]
fn entry(entries: &[u64; 4 << STATE_BITS], state: u32) -> Entry {
    Entry::unpack(entries[state as usize % (4 << STATE_BITS)])
}

struct Codes {
    values: &'static [(u32, u8)],
    words: [u64; CODES],
    max_log: u8,
    log: u8,
    counts: &'static [i16],
}

impl Codes {
    fn default(&self, table: &mut Table, table_bits: &mut Option<u8>, first: u16) {
        let built = build(
            self.words(),
            table,
            table_bits,
            (first, self.log),
            self.counts,
        );
        assert!(
            built.is_ok(),
            "RFC 8878 section 3.1.1.3.2.2 fixes the counts, which sum to the table size"
        );
    }

    fn repeated(
        &self,
        table: &mut Table,
        table_bits: &mut Option<u8>,
        first: u16,
        code: u8,
    ) -> Result<()> {
        let Some(&(base, extra)) = self.values.get(usize::from(code)) else {
            return Err(UNKNOWN);
        };
        table[0] = Entry {
            base,
            next: first,
            bits: 0,
            extra,
        }
        .pack();
        *table_bits = Some(0);
        Ok(())
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "a table has at most 53 codes, and `read_counts` bounds `symbols` by them"
    )]
    fn read(
        &self,
        table: &mut Table,
        table_bits: &mut Option<u8>,
        first: u16,
        bytes: &mut Bytes<'_>,
    ) -> Result<()> {
        let mut counts = [0; 64];
        let counts = &mut counts[..self.values.len()];
        let (log, symbols) = read_counts(bytes, counts, self.max_log)?;
        build(
            self.words(),
            table,
            table_bits,
            (first, log),
            &counts[..symbols],
        )
    }

    fn words(&self) -> (&[u64; CODES], usize) {
        (&self.words, self.values.len())
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "`spread` asserts the table size, and the code is taken modulo `CODES`"
)]
fn build(
    (words, codes): (&[u64; CODES], usize),
    table: &mut Table,
    table_bits: &mut Option<u8>,
    (first, log): (u16, u8),
    counts: &[i16],
) -> Result<()> {
    assert!(counts.len() <= codes);
    assert!(counts.len() <= CODES);
    let mut next = [0u16; CODES];
    spread(log, counts, table, &mut next)?;
    *table_bits = Some(log);
    let size = 1usize << log;
    let (log, first) = (u32::from(log), u32::from(first));
    let table = &mut table[..size];
    let mut left = table.len();
    // Bound: `left` counts down from the table's size.
    while left > 0 {
        let k = table.len() - left;
        let code = usize::from(table[k].to_le_bytes()[0]) % CODES;
        let after = u32::from(next[code]);
        #[cfg(feature = "fuzz")]
        assert!(after >= 1 && after >> (log + 1) == 0);
        next[code] += 1;
        let bits = after.leading_zeros() - (31 - log);
        let state = (after << bits) - (1 << log) + first;
        table[k] = words[code] | u64::from(state) << 32 | u64::from(bits) << 48;
        left -= 1;
    }
    Ok(())
}

const UNKNOWN: Error = Error::Invalid("a zstd sequence has an unknown code");

#[expect(
    clippy::indexing_slicing,
    reason = "evaluated at compile time, where an index out of range fails the build"
)]
const fn words(values: &[(u32, u8)]) -> [u64; CODES] {
    let mut words = [0; CODES];
    let mut code = 0;
    // Bound: `code` counts up to the length of `values`.
    while code < values.len() {
        let (base, extra) = values[code];
        words[code] = base as u64 | (extra as u64) << 56;
        code += 1;
    }
    words
}

#[expect(
    clippy::indexing_slicing,
    reason = "evaluated at compile time, where an index out of range fails the build"
)]
const fn values<const N: usize>(least: u32, extra: &[u8]) -> [(u32, u8); N] {
    let mut values = [(0, 0); N];
    let mut base = least;
    let mut code = 0;
    // Bound: `code` counts up to `N`.
    while code < N {
        let bits = match code.checked_sub(N - extra.len()) {
            Some(i) => extra[i],
            None => 0,
        };
        values[code] = (base, bits);
        base += 1 << bits;
        code += 1;
    }
    values
}

const LITERAL_LENGTH_VALUES: [(u32, u8); 36] = values::<36>(
    0,
    &[
        1, 1, 1, 1, 2, 2, 3, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
    ],
);

static LITERAL_LENGTHS: Codes = Codes {
    values: &LITERAL_LENGTH_VALUES,
    words: words(&LITERAL_LENGTH_VALUES),
    max_log: 9,
    log: 6,
    counts: &[
        4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 1, 1, 1,
        1, 1, -1, -1, -1, -1,
    ],
};

const MATCH_LENGTH_VALUES: [(u32, u8); 53] = values::<53>(
    3,
    &[
        1, 1, 1, 1, 2, 2, 3, 3, 4, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
    ],
);

static MATCH_LENGTHS: Codes = Codes {
    values: &MATCH_LENGTH_VALUES,
    words: words(&MATCH_LENGTH_VALUES),
    max_log: 9,
    log: 6,
    counts: &[
        1, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
        1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1,
    ],
};

#[expect(
    clippy::indexing_slicing,
    reason = "evaluated at compile time, where an index out of range fails the build"
)]
const OFFSET_VALUES: [(u32, u8); 32] = {
    let mut values = [(0, 0); 32];
    let mut code = 0;
    // Bound: `code` counts up to 32.
    while code < 32 {
        values[code as usize] = (1 << code, code);
        code += 1;
    }
    values
};

static OFFSETS: Codes = Codes {
    values: &OFFSET_VALUES,
    words: words(&OFFSET_VALUES),
    max_log: 8,
    log: 5,
    counts: &[
        1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1,
    ],
};
