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
    let mut bytes = Bytes(frame);
    let header = Header::read(&mut bytes)?;
    let (len, exact) = header.room(room, window)?;
    let mut blocks = Blocks::new(frame, len, scratch, &header)?;
    blocks.run(&mut bytes)?;
    if header.checksum {
        bytes.take(4)?;
    }
    Ok((blocks.finish(exact)?, bytes.0))
}

struct Blocks<'a, 's> {
    frame: &'a [u8],
    input: &'a [u8],
    base: usize,
    out: Vec<u8>,
    at: usize,
    len: usize,
    scratch: &'s mut Decoder,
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

impl<'a, 's> Blocks<'a, 's> {
    // Bound: copies of whole chunks write up to `SLACK` bytes past those they copy, into the room
    // past `len`, and a block's literals end `SLACK` past the most it decodes to, with `SLACK` more
    // for copies to read.
    fn new(frame: &'a [u8], len: usize, scratch: &'s mut Decoder, header: &Header) -> Result<Self> {
        let mut out = Vec::new();
        let room = len.checked_add(2 * SLACK).ok_or(Error::NoMemory)?;
        out.try_reserve_exact(room).map_err(|_| Error::NoMemory)?;
        #[cfg(feature = "fuzz")]
        canary::fill(&mut out);
        Ok(Blocks {
            frame,
            input: frame,
            base: 0,
            out,
            at: 0,
            len,
            scratch,
            huffman: false,
            table_bits: [None; 3],
            offsets: [1, 4, 8],
            block_max: usize::try_from(header.window)
                .map_or(BLOCK_MAX, |window| window.min(BLOCK_MAX)),
        })
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`room` checked `end`, and the frame holds 9 bytes or more before a block content"
    )]
    fn run(&mut self, bytes: &mut Bytes<'a>) -> Result<()> {
        // Bound: each block takes three bytes or more of the frame, as the assertion below checks.
        loop {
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
                    self.out.spare_capacity_mut()[self.at..end].fill(MaybeUninit::new(byte));
                    self.at = end;
                }
                2 => {
                    let mut block = Bytes(bytes.take(size)?);
                    let end = self.input.len() - bytes.0.len();
                    self.base = end - size - 8;
                    self.frame = &self.input[self.base..end];
                    self.block(&mut block)?;
                }
                _ => return Err(Error::Invalid("a zstd block has a reserved kind")),
            }
            assert!(
                bytes.0.len() + 3 <= before,
                "a block takes three bytes or more"
            );
            if block & 1 != 0 {
                return Ok(());
            }
        }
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
        let out = unsafe { output::hold(self.out, self.at) };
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
        let to = &mut self.out.spare_capacity_mut()[self.at..end];
        #[cfg(feature = "fuzz")]
        let (to, bytes) = canary::unwritten(to, bytes);
        write(to, bytes);
        self.at = end;
        Ok(())
    }

    fn block(&mut self, block: &mut Bytes<'a>) -> Result<()> {
        let mut held = std::mem::take(&mut self.scratch.literals);
        let decoded =
            (self.literals(block, &mut held)).and_then(|literals| self.sequences(block, literals));
        self.scratch.literals = held;
        decoded
    }

    fn place(&self, size: usize) -> Result<Option<usize>> {
        if size + SLACK <= HELD {
            return Ok(None);
        }
        self.literals_at(size).map(Some)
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

    #[expect(
        clippy::indexing_slicing,
        reason = "`block.take(compressed)` found the streams in the block"
    )]
    fn literals<'b>(
        &mut self,
        block: &mut Bytes<'a>,
        held: &'b mut Vec<MaybeUninit<u8>>,
    ) -> Result<Literals<'b>>
    where
        'a: 'b,
    {
        let first = *block.0.first().ok_or(CUT)?;
        let (kind, format) = (first & 3, first >> 2 & 3);
        if kind < 2 {
            return self.plain_literals(block, held, kind, format);
        }
        let (header, bits) = match format {
            0 | 1 => (3, 10),
            2 => (4, 14),
            _ => (5, 18),
        };
        let sizes = block.integer(header)? >> 4;
        let size = |sizes: u64| low(sizes & ((1 << bits) - 1)) as usize;
        let (size, compressed) = (size(sizes), size(sizes >> bits));
        if size > self.block_max {
            return Err(Error::Invalid("a zstd block has too many literals"));
        }
        let start = self.frame.len() - block.0.len();
        block.take(compressed)?;
        let frame = &self.frame[..start + compressed];
        let mut streams = Bytes(&frame[start..]);
        if kind == 2 {
            self.scratch.huffman.read(&mut streams, frame)?;
            self.huffman = true;
        }
        let place = self.place(size)?;
        let (true, huffman) = (self.huffman, &mut self.scratch.huffman) else {
            return Err(Error::Invalid(
                "a zstd block repeats a Huffman table of none",
            ));
        };
        let out = to(&mut self.out, held, place, size);
        let paired = huffman.pair(size, compressed);
        if format == 0 {
            let stream = streams.stream(streams.0.len(), frame)?;
            if paired {
                let part = out.len();
                huffman.decode_paired([stream], out, part)?;
            } else {
                huffman.decode(stream, out)?;
            }
        } else {
            let mut sizes = [0; 3];
            for size in &mut sizes {
                *size = low(streams.integer(2)?) as usize;
            }
            let mut bits = [Bits::EMPTY; 4];
            for (bits, size) in bits.iter_mut().zip(sizes) {
                *bits = streams.stream(size, frame)?;
            }
            bits[3] = streams.stream(streams.0.len(), frame)?;
            if paired {
                let part = quarters(out)?[0].len();
                huffman.decode_paired(bits, out, part)?;
            } else {
                huffman.decode_four(bits, out)?;
            }
        }
        Ok(Literals::new(held, place, size))
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`new` reserved `2 * SLACK` bytes past `len`, which `limit` is at most"
    )]
    fn sequences(&mut self, block: &mut Bytes<'a>, literals: Literals<'_>) -> Result<()> {
        let count = match usize::from(block.byte()?) {
            first @ 0..128 => first,
            first @ 128..255 => ((first - 128) << 8) + usize::from(block.byte()?),
            _ => low(block.integer(2)?) as usize + 0x7f00,
        };
        if count == 0 {
            if !block.0.is_empty() {
                return Err(Error::Invalid("bytes follow a zstd block's literals"));
            }
            self.room(literals.count())?;
            let limit = self.len.min(self.at + self.block_max);
            let out = &mut self.out.spare_capacity_mut()[..limit + 2 * SLACK];
            let mut wild = wild::Wild::new(out, literals, self.at, (limit, self.len));
            self.at = wild.rest(literals.count(), self.at)?;
            return Ok(());
        }
        let modes = block.byte()?;
        if modes & 3 != 0 {
            return Err(Error::Invalid("reserved bits of a zstd block are set"));
        }
        let tables = &mut self.scratch.tables;
        let mut state_bits = [0; 3];
        for (part, (((codes, shift), bits), held)) in
            [(&LITERAL_LENGTHS, 6), (&OFFSETS, 4), (&MATCH_LENGTHS, 2)]
                .into_iter()
                .zip(&mut self.table_bits)
                .zip(&mut state_bits)
                .enumerate()
        {
            let mode = modes >> shift & 3;
            let (table, first) = tables.part(part);
            match mode {
                0 => codes.default(table, bits, first),
                1 => codes.repeated(table, bits, first, block.byte()?)?,
                2 => codes.read(table, bits, first, block)?,
                _ => {}
            }
            *held = bits.ok_or(Error::Invalid("a zstd block repeats a table of none"))?;
        }
        let bits = block.stream(block.0.len(), self.frame)?;
        self.execute(bits, state_bits, count, literals)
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
    ) -> Result<()> {
        let Tables { entries } = &self.scratch.tables;
        let limit = self.len.min(self.at + self.block_max);
        let out = &mut self.out.spare_capacity_mut()[..limit + 2 * SLACK];
        let mut wild = wild::Wild::new(out, literals, self.at, (limit, self.len));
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
                room: wild.room(self.at, literals.count()),
                history: self.offsets,
            },
            left: count,
        };
        if offset_bits == 0 {
            sequences.run::<true>(&mut wild, entries[1 << STATE_BITS])?;
        } else {
            sequences.run::<false>(&mut wild, 0)?;
        }
        let Sequences { bits, cursor, .. } = sequences;
        assert_eq!(cursor.room, wild.room(cursor.at, cursor.left));
        if bits.bits(start).left() != Some(0) {
            return Err(Error::Invalid(
                "a zstd block's sequences do not fill its bits",
            ));
        }
        self.offsets = cursor.history;
        self.at = wild.rest(cursor.left, cursor.at)?;
        Ok(())
    }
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
    fn run<const FIXED: bool>(&mut self, wild: &mut wild::Wild<'_>, fixed: u64) -> Result<()> {
        let (mut bits, mut states, mut cursor) = (self.bits, self.states, self.cursor);
        let mut left = self.left;
        // Bound: `left` falls by one each round, from the block's count of sequences.
        while left > 0 {
            left -= 1;
            let sequence = decode_sequence::<FIXED>(
                &mut bits,
                (self.tables, fixed),
                &mut states,
                &mut cursor.history,
                left > 0,
            )?;
            #[cfg(feature = "fuzz")]
            assert_eq!(cursor.room, wild.room(cursor.at, cursor.left));
            #[expect(
                unsafe_code,
                reason = "the block's cursor, which this loop alone advances"
            )]
            // SAFETY: `cursor` starts at the block's first byte with its literals and
            // `wild.room`, in `Blocks::execute`, and advances by each sequence `wild` accepts.
            unsafe {
                wild.sequence(cursor, sequence)?;
            }
            cursor.advance(sequence);
        }
        (self.bits, self.states, self.cursor, self.left) = (bits, states, cursor, left);
        Ok(())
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
    let (all, from) = if extra + u32::from(length.extra) + 3 * STATE_BITS > PEEK {
        (refill(bits, extra).bits, 0)
    } else {
        (first, extra)
    };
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
fn refill(bits: &mut Stream<'_>, extra: u32) -> Peek {
    bits.skip(extra);
    bits.peek()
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
    out: &'b mut Vec<u8>,
    held: &'b mut Vec<MaybeUninit<u8>>,
    place: Option<usize>,
    size: usize,
) -> &'b mut [MaybeUninit<u8>] {
    if let Some(at) = place {
        return &mut out.spare_capacity_mut()[at..at + size];
    }
    if held.capacity() < size + SLACK {
        *held = Vec::new();
        held.reserve_exact(size + SLACK);
    }
    held.resize(size + SLACK, MaybeUninit::uninit());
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

#[inline]
fn peek(frame: &[u8], at: usize) -> u64 {
    let first = at.wrapping_add(7).wrapping_sub(64) / 8;
    let bytes = frame.get(first..).and_then(<[u8]>::first_chunk);
    let bits = bytes.map_or(0, |&bytes| u64::from_le_bytes(bytes));
    bits << (at.wrapping_neg() % 8)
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
    const EMPTY: Bits<'static> = Bits {
        frame: &[],
        start: 0,
        at: 0,
    };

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
            bits: peek(self.frame, self.at),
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
    pairs: Option<Box<[u32; 1 << HUFFMAN_BITS]>>,
    paired: bool,
    longest: usize,
    lengths: [u16; HUFFMAN_BITS as usize + 1],
}

const WINDOW_BITS: usize = 56;
const _: () = assert!(WINDOW_BITS == 64 - 8);
const _: () = assert!(5 * HUFFMAN_BITS as usize <= WINDOW_BITS);

const PAIR_ROOM: usize = 16;
const PAIR_ADVANCE: usize = 10;
const _: () = assert!(PAIR_ADVANCE == 5 * 2 && PAIR_ADVANCE <= PAIR_ROOM);

const PAIRED_LEAST: usize = 4096;
const PAIRED_SIXTEENTHS: usize = 13;

const WEIGHT_PEEKS: u32 = 256 / 8;
const _: () = assert!(WEIGHT_PEEKS * 4 * 2 > 255);

impl Huffman {
    #[expect(
        clippy::indexing_slicing,
        reason = "`read_counts` bounds `symbols` by the counts, the other places are masked, and a header holds at most 128 weights"
    )]
    fn read<'a>(&mut self, bytes: &mut Bytes<'a>, frame: &'a [u8]) -> Result<()> {
        let mut weights = [0u8; 256];
        let mut count = 0;
        let header = bytes.byte()?;
        if header < 128 {
            let mut inner = Bytes(bytes.take(usize::from(header))?);
            let end = frame.len() - bytes.0.len();
            let frame = &frame[..end];
            let mut counts = [0; 256];
            let (log, symbols) = read_counts(&mut inner, &mut counts, 6)?;
            let table = states(log, &counts[..symbols])?;
            let mut bits = inner.stream(inner.0.len(), frame)?;
            let mut state = [(); 2].map(|()| bits.take(log));
            if bits.left().is_none() {
                return Err(WEIGHTS);
            }
            // Bound: 32 peeks of eight states read more than the 255 weights any stream holds, and the
            // weights' places wrap only past those.
            let mut ended = false;
            'weights: for _ in 0..WEIGHT_PEEKS {
                let left = bits.left();
                let mut peek = bits.peek();
                for _ in 0..4 {
                    for state in &mut state {
                        #[cfg(feature = "fuzz")]
                        assert!((*state as usize) < WEIGHT_STATES);
                        let entry = table[*state as usize % WEIGHT_STATES];
                        weights[count % 256] = entry.to_le_bytes()[1];
                        count += 1;
                        *state = (entry >> 16) + peek.take(entry.to_le_bytes()[0]);
                        if left.is_none_or(|left| peek.taken as usize > left) {
                            bits.skip(peek.taken);
                            ended = true;
                            break 'weights;
                        }
                    }
                }
                bits.skip(peek.taken);
            }
            if !ended || count > 255 {
                return Err(WEIGHTS);
            }
            let last = state[usize::from(count % 2 == 1)];
            *weights.get_mut(count).ok_or(WEIGHTS)? =
                table[last as usize % WEIGHT_STATES].to_le_bytes()[1];
            count += 1;
        } else {
            count = usize::from(header - 127);
            let packed = bytes.take(count.div_ceil(2))?;
            for (i, weight) in weights[..count].iter_mut().enumerate() {
                *weight = packed[i / 2] >> (4 * (1 - i % 2)) & 15;
            }
        }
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
        let entries = &mut self.entries;
        let share = |weight: u8| (1u32 << weight) >> 1;
        if weights[..count]
            .iter()
            .any(|&weight| u32::from(weight) > HUFFMAN_BITS)
        {
            return Err(LONG_CODES);
        }
        let sum: u32 = weights[..count].iter().map(|&weight| share(weight)).sum();
        let bits = sum.checked_ilog2().ok_or(WEIGHTS)? + 1;
        let left = (1 << bits) - sum;
        if bits > HUFFMAN_BITS {
            return Err(LONG_CODES);
        }
        if !left.is_power_of_two() {
            return Err(WEIGHTS);
        }
        let last = weights.get_mut(count).ok_or(WEIGHTS)?;
        *last = u8::try_from(left.ilog2() + 1).expect("at most 11");
        weights[count + 1..].fill(0);
        let (sorted, starts) = by_weight(weights, count + 1);
        let ones = starts[2] - starts[1];
        if ones < 2 || ones % 2 != 0 {
            return Err(WEIGHTS);
        }
        self.longest = usize::try_from(bits).expect("at most 11");
        let scale = HUFFMAN_BITS - bits;
        let mut at = 0;
        self.lengths = [0; HUFFMAN_BITS as usize + 1];
        for weight in 1..=bits {
            let symbols = &sorted[starts[weight as usize]..starts[weight as usize + 1]];
            let run = (1usize << (weight - 1)) << scale;
            let code = u16::try_from(bits + 1 - weight).expect("at most 11 bits");
            self.lengths[usize::from(code)] = u16::try_from(symbols.len()).expect("256 symbols");
            let end = at + symbols.len() * run;
            let region = &mut entries[at..end];
            match run {
                1 => runs::<1>(region, symbols, code),
                2 => runs::<2>(region, symbols, code),
                4 => runs::<4>(region, symbols, code),
                8 => runs::<8>(region, symbols, code),
                _ => {
                    for (run, &symbol) in region.chunks_exact_mut(run).zip(symbols) {
                        run.fill(code | u16::from(symbol) << 8);
                    }
                }
            }
            at = end;
        }
        assert_eq!(at, 1 << HUFFMAN_BITS);
        Ok(())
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
        reason = "`of` set the lengths of the same table, whose runs sum to `ENTRIES`, as the last assertion checks"
    )]
    fn build_pairs(&mut self) {
        const ENTRIES: usize = 1 << HUFFMAN_BITS;
        let pairs = self.pairs.get_or_insert_with(|| Box::new([0; ENTRIES]));
        let entries = &self.entries;
        let mut row = [0u32; ENTRIES / 2];
        let mut at = 0;
        for n in (1..=HUFFMAN_BITS).rev() {
            let count = usize::from(self.lengths[n as usize]);
            if count == 0 {
                continue;
            }
            let run = ENTRIES >> n;
            let first_bits = u8::try_from(n).expect("at most 11");
            for (rest, entry) in row[..run].iter_mut().enumerate() {
                let [second_bits, second] = entries[(rest << n) % ENTRIES].to_le_bytes();
                let both = n + u32::from(second_bits) <= HUFFMAN_BITS;
                *entry = pick(
                    both,
                    u32::from_le_bytes([first_bits + second_bits, 0, second, 2 << 6]),
                    u32::from_le_bytes([first_bits, 0, 0, 1 << 6]),
                );
            }
            assert!(
                row[..run].iter().all(|&entry| entry >> 30 <= 2),
                "a pair holds two symbols at most, as `PAIR_ADVANCE` counts"
            );
            let end = at + count * run;
            let (to, from) = (&mut pairs[at..end], &entries[at..end]);
            assert_eq!(from[0].to_le_bytes()[0], first_bits);
            match run {
                1 => pair_runs::<1>(to, from, &row),
                2 => pair_runs::<2>(to, from, &row),
                4 => pair_runs::<4>(to, from, &row),
                8 => pair_runs::<8>(to, from, &row),
                _ => {
                    for (to, from) in to.chunks_exact_mut(run).zip(from.chunks_exact(run)) {
                        let first = u32::from(from[0].to_le_bytes()[1]) << 8;
                        for (pair, entry) in to.iter_mut().zip(&row) {
                            *pair = entry | first;
                        }
                    }
                }
            }
            at = end;
        }
        assert_eq!(at, ENTRIES);
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`k` is below `N`, and `rounds` keeps each place at or before the end of its part"
    )]
    fn decode_paired<const N: usize>(
        &self,
        bits: [Bits<'_>; N],
        out: &mut [MaybeUninit<u8>],
        part: usize,
    ) -> Result<()> {
        let frame = bits[0].frame;
        assert!(bits.iter().all(|bits| std::ptr::eq(bits.frame, frame)));
        assert!(N * part >= out.len() && (N - 1) * part <= out.len());
        let ends: [usize; N] = std::array::from_fn(|k| ((k + 1) * part).min(out.len()));
        let mut at: [usize; N] = std::array::from_fn(|k| k * part);
        let mut readers = bits.map(|bits| Reader::new(bits.at));
        // Bound: each pass writes a byte or more of every part, up to its end, as the assertion
        // below checks, and a pass with no room in some part ends the loop.
        loop {
            let rounds = (0..N)
                .map(|k| (ends[k] - at[k]).saturating_sub(PAIR_ROOM - PAIR_ADVANCE) / PAIR_ADVANCE)
                .min()
                .unwrap_or(0);
            let before = at;
            if rounds == 0 || !self.pair_windows(frame, out, &mut readers, &mut at, rounds) {
                break;
            }
            assert!(
                (0..N).all(|k| at[k] >= before[k] + rounds),
                "each window writes a byte or more of every part"
            );
        }
        for (k, bits) in bits.into_iter().enumerate() {
            let bits = Bits {
                at: readers[k].at(),
                ..bits
            };
            let finished = self.decode(bits, &mut out[at[k]..ends[k]]);
            #[cfg(feature = "fuzz")]
            let finished = finished.or_else(|error| match N {
                4 => canary::four_stream_end(error),
                _ => Err(error),
            });
            finished?;
        }
        Ok(())
    }

    #[inline]
    #[expect(
        clippy::indexing_slicing,
        clippy::expect_used,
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
        for _ in 0..rounds {
            let mut marked = [0; N];
            for (marked, reader) in marked.iter_mut().zip(*readers) {
                let Some(window) = reader.load(frame) else {
                    return false;
                };
                *marked = window;
            }
            let mut written = [0usize; N];
            for _ in 0..5 {
                for k in 0..N {
                    let index =
                        usize::try_from(marked[k] >> (64 - HUFFMAN_BITS)).unwrap_or_default();
                    let pair = pairs[index % (1 << HUFFMAN_BITS)];
                    marked[k] = marked[k].wrapping_shl(pair);
                    let end = written[k].min(PAIR_ROOM - 2);
                    assert!(at[k] <= last);
                    let to: &mut [MaybeUninit<u8>; PAIR_ROOM] = out[at[k]..at[k] + PAIR_ROOM]
                        .first_chunk_mut()
                        .expect("room for five lookups");
                    write(&mut to[end..end + 2], &(pair >> 8).to_le_bytes()[..2]);
                    written[k] = end + (pair >> 30) as usize;
                }
            }
            for k in 0..N {
                readers[k].advance(marked[k]);
                at[k] += written[k];
            }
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
        reason = "`done` counts whole chunks of the output"
    )]
    fn decode_by<const S: usize>(&self, bits: Bits<'_>, out: &mut [MaybeUninit<u8>]) -> Result<()> {
        assert!(S * self.longest <= WINDOW_BITS);
        let mut reader = Reader::new(bits.at);
        let mut done = 0;
        for chunk in out.as_chunks_mut::<S>().0 {
            let Some(mut marked) = reader.load(bits.frame) else {
                break;
            };
            for symbol in chunk {
                *symbol = MaybeUninit::new(self.symbol(&mut marked));
            }
            reader.advance(marked);
            done += S;
        }
        let bits = Bits {
            at: reader.at(),
            ..bits
        };
        self.finish(bits, &mut out[done..])
    }

    fn finish(&self, mut bits: Bits<'_>, out: &mut [MaybeUninit<u8>]) -> Result<()> {
        let (chunks, rest) = out.as_chunks_mut::<5>();
        for chunk in chunks {
            let mut marked = bits.marked();
            for symbol in chunk {
                *symbol = MaybeUninit::new(self.symbol(&mut marked));
            }
            bits.skip(marked.trailing_zeros());
        }
        let mut marked = bits.marked();
        for symbol in rest {
            *symbol = MaybeUninit::new(self.symbol(&mut marked));
        }
        bits.skip(marked.trailing_zeros());
        match bits.left() {
            Some(0) => Ok(()),
            Some(_) => Err(Error::Invalid(BITS_LEFT)),
            None => Err(Error::Invalid(PAST_START)),
        }
    }

    fn decode_four(&self, bits: [Bits<'_>; 4], out: &mut [MaybeUninit<u8>]) -> Result<()> {
        match self.longest {
            ..=8 => self.decode_four_by::<7>(bits, out),
            9 => self.decode_four_by::<6>(bits, out),
            _ => self.decode_four_by::<5>(bits, out),
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`i` is below `S`, and `done` counts whole chunks of every quarter"
    )]
    fn decode_four_by<const S: usize>(
        &self,
        bits: [Bits<'_>; 4],
        out: &mut [MaybeUninit<u8>],
    ) -> Result<()> {
        assert!(S * self.longest <= WINDOW_BITS);
        let [a, b, c, d] = quarters(out)?;
        let frame = bits[0].frame;
        assert!(bits.iter().all(|bits| std::ptr::eq(bits.frame, frame)));
        let mut readers = bits.map(|bits| Reader::new(bits.at));
        let mut done = 0;
        let mut chunks = (a.as_chunks_mut::<S>().0.iter_mut())
            .zip(b.as_chunks_mut::<S>().0)
            .zip(c.as_chunks_mut::<S>().0)
            .zip(d.as_chunks_mut::<S>().0);
        wild::four_windows(frame, &mut readers, |marked| {
            let Some((((a, b), c), d)) = chunks.next() else {
                return false;
            };
            for i in 0..S {
                a[i] = MaybeUninit::new(self.symbol(&mut marked[0]));
                b[i] = MaybeUninit::new(self.symbol(&mut marked[1]));
                c[i] = MaybeUninit::new(self.symbol(&mut marked[2]));
                d[i] = MaybeUninit::new(self.symbol(&mut marked[3]));
            }
            done += S;
            true
        });
        for ((bits, reader), out) in bits.into_iter().zip(readers).zip([a, b, c, d]) {
            let bits = Bits {
                at: reader.at(),
                ..bits
            };
            let finished = self.finish(bits, &mut out[done..]);
            #[cfg(feature = "fuzz")]
            let finished = finished.or_else(canary::four_stream_end);
            finished?;
        }
        Ok(())
    }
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
    for at in 0..quarter {
        for (part, counts) in counts.iter_mut().enumerate() {
            counts[usize::from(weights[(quarter * part + at) % 256]) % WEIGHTS] += 1;
        }
    }
    let mut places = [[0u8; WEIGHTS]; 4];
    let mut starts = [0usize; HUFFMAN_BITS as usize + 2];
    let mut before = 0usize;
    for weight in 0..=HUFFMAN_BITS as usize {
        starts[weight] = before;
        for (counts, places) in counts.iter().zip(&mut places) {
            places[weight] = u8::try_from(before).unwrap_or(u8::MAX);
            before += usize::from(counts[weight]);
        }
    }
    starts[HUFFMAN_BITS as usize + 1] = before;
    assert_eq!(before, 4 * quarter);
    let mut sorted = [0u8; 256];
    for at in 0..quarter {
        for (part, places) in places.iter_mut().enumerate() {
            let symbol = (quarter * part + at) % 256;
            let place = &mut places[usize::from(weights[symbol]) % WEIGHTS];
            sorted[usize::from(*place)] = u8::try_from(symbol).expect("256 symbols");
            *place = place.wrapping_add(1);
        }
    }
    (sorted, starts)
}

fn runs<const N: usize>(region: &mut [u16], symbols: &[u8], code: u16) {
    let (runs, rest) = region.as_chunks_mut::<N>();
    assert!(rest.is_empty() && runs.len() == symbols.len());
    for (run, &symbol) in runs.iter_mut().zip(symbols) {
        *run = [code | u16::from(symbol) << 8; N];
    }
}

#[expect(
    clippy::expect_used,
    reason = "a row of `ENTRIES / 2` holds every run of 8 or fewer"
)]
fn pair_runs<const N: usize>(to: &mut [u32], from: &[u16], row: &[u32]) {
    let row = row.first_chunk::<N>().expect("a row of N");
    for (to, from) in to
        .as_chunks_mut::<N>()
        .0
        .iter_mut()
        .zip(from.as_chunks::<N>().0)
    {
        let first = u32::from(from[0].to_le_bytes()[1]) << 8;
        *to = row.map(|entry| entry | first);
    }
}

const FOUR_STREAMS_LEAST: usize = 6;

fn quarters(out: &mut [MaybeUninit<u8>]) -> Result<[&mut [MaybeUninit<u8>]; 4]> {
    if out.len() < FOUR_STREAMS_LEAST {
        return Err(QUARTERS);
    }
    let quarter = out.len().div_ceil(4);
    let (a, rest) = out.split_at_mut_checked(quarter).ok_or(QUARTERS)?;
    let (b, rest) = rest.split_at_mut_checked(quarter).ok_or(QUARTERS)?;
    let (c, d) = rest.split_at_mut_checked(quarter).ok_or(QUARTERS)?;
    Ok([a, b, c, d])
}

fn touch<T: Copy + Default>(memory: &mut [T]) {
    let step = (4096 / size_of::<T>()).max(1);
    for first in memory.iter_mut().step_by(step) {
        *first = std::hint::black_box(T::default());
    }
}

pub(crate) const BITS_LEFT: &str = "a zstd literal stream has bits left over";
pub(crate) const PAST_START: &str = "a zstd literal stream reads past its start";
const QUARTERS: Error = Error::Invalid("a zstd block has too few literals for four streams");
const WEIGHTS: Error = Error::Invalid("a zstd Huffman table is malformed");
const LONG_CODES: Error = Error::Invalid(LONG_CODES_MESSAGE);
const LONG_CODES_MESSAGE: &str = "a zstd Huffman code is longer than 11 bits";
const COUNTS: Error = Error::Invalid("a zstd table is malformed");

#[expect(
    clippy::expect_used,
    reason = "`peek` reads 4 bits here, and a count takes at most 10"
)]
fn read_counts(bytes: &mut Bytes<'_>, counts: &mut [i16], max_log: u8) -> Result<(u8, usize)> {
    let data = bytes.0;
    let mut at = 0;
    let peek = |at: usize, n: u32| {
        #[cfg(feature = "fuzz")]
        assert!(n <= 16);
        let first = at / 8;
        let window = if let Some(&window) = data.get(first..).and_then(<[u8]>::first_chunk::<4>) {
            window
        } else {
            let mut window = [0; 4];
            for (out, byte) in window.iter_mut().zip(data.iter().skip(first)) {
                *out = *byte;
            }
            window
        };
        u32::from_le_bytes(window) >> (at % 8) & ((1 << n) - 1)
    };
    let log = u8::try_from(peek(at, 4)).expect("four bits") + 5;
    at += 4;
    if log > max_log {
        return Err(COUNTS);
    }
    let mut left = 1u32 << log;
    let mut symbols = 0;
    // Bound: each round writes `counts[symbols]` for a larger `symbols`, and the slice's length
    // refuses the rest.
    while left > 0 {
        let bits = (left + 1).ilog2() + 1;
        let value = peek(at, bits);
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
        *counts.get_mut(symbols).ok_or(COUNTS)? = count;
        symbols += 1;
        left = (left.checked_sub(u32::from(count.unsigned_abs()))).ok_or(COUNTS)?;
        if count == 0 {
            // Bound: each round that goes on adds 3 to `symbols`, which the slice's length ends.
            loop {
                let zeroes = peek(at, 2);
                at += 2;
                symbols += zeroes as usize;
                if zeroes < 3 {
                    break;
                }
                if symbols > counts.len() {
                    return Err(COUNTS);
                }
            }
        }
        if at > data.len() * 8 {
            return Err(CUT);
        }
    }
    if symbols > counts.len() {
        return Err(COUNTS);
    }
    bytes.take(at.div_ceil(8))?;
    Ok((log, symbols))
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
    reason = "a symbol is a byte, and `next` has 256 places"
)]
fn states(log: u8, counts: &[i16]) -> Result<[u32; WEIGHT_STATES]> {
    let mut next = [0u16; 256];
    let mut symbols = [0u8; WEIGHT_STATES];
    spread(log, counts, &mut symbols, &mut next)?;
    let mut states = [0; WEIGHT_STATES];
    for (state, &symbol) in states.iter_mut().zip(&symbols).take(1 << log) {
        let (bits, after) = next_state(log, &mut next[usize::from(symbol)]);
        *state = u32::from(bits) | u32::from(symbol) << 8 | u32::from(after) << 16;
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
        reason = "`part` is one of three tables, of 512 entries each"
    )]
    fn part(&mut self, part: usize) -> (&mut Table, u16) {
        let first = part << STATE_BITS;
        let table = (self.entries[first..].first_chunk_mut()).expect("three tables");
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
    #[expect(
        clippy::expect_used,
        reason = "RFC 8878 section 3.1.1.3.2.2 fixes the counts, which sum to the table size"
    )]
    fn default(&self, table: &mut Table, table_bits: &mut Option<u8>, first: u16) {
        (self.build(table, table_bits, first, self.log, self.counts)).expect("the default codes");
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
        self.build(table, table_bits, first, log, &counts[..symbols])
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`spread` asserts the table size, and the code is taken modulo `CODES`"
    )]
    fn build(
        &self,
        table: &mut Table,
        table_bits: &mut Option<u8>,
        first: u16,
        log: u8,
        counts: &[i16],
    ) -> Result<()> {
        assert!(counts.len() <= self.values.len());
        assert!(counts.len() <= CODES);
        let mut next = [0u16; CODES];
        spread(log, counts, table, &mut next)?;
        *table_bits = Some(log);
        let size = 1usize << log;
        let (log, first) = (u32::from(log), u32::from(first));
        for entry in &mut table[..size] {
            let code = usize::from(entry.to_le_bytes()[0]) % CODES;
            let next = &mut next[code];
            let after = u32::from(*next);
            #[cfg(feature = "fuzz")]
            assert!(after >= 1 && after >> (log + 1) == 0);
            *next += 1;
            let bits = after.leading_zeros() - (31 - log);
            let state = (after << bits) - (1 << log) + first;
            *entry = self.words[code] | u64::from(state) << 32 | u64::from(bits) << 48;
        }
        Ok(())
    }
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
