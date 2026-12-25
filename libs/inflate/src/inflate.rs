use alloc::vec::Vec;

use crate::adler32::adler32;
use crate::crc32::crc32;
use crate::huffman::{
    Alphabet, CODE_BITS_MAX, CODE_LENGTH_BITS_MAX, DISTANCE_BASE, DISTANCE_EXTRA, DISTANCE_SYMBOLS,
    Decoded, END_OF_BLOCK, FAST_BITS, FIXED_DISTANCE_CODE, FIXED_LITERAL_CODE, Huffman,
    LENGTH_BASE, LENGTH_EXTRA, LITERAL_ENTRY, PAIR_BITS, Pairs, entry_base, entry_byte,
    entry_ends_block, entry_extra, entry_is_literal, entry_is_special, entry_used, index,
    pair_bytes, pair_count, pair_is_miss,
};
use crate::output::{
    CHUNK_BYTES, CHUNKED_MATCH_MAX_BYTES, MATCH_MAX_BYTES, Output, copy_back, copy_chunks,
};
use crate::{Error, Status, WINDOW_BYTES, Wrapper};

const LITERALS_PER_REFILL: u32 = 4;
const PAIR_LOOKUPS: u32 = 4;
const PAIR_RUN_MAX_BYTES: usize = 2 * PAIR_LOOKUPS as usize;
const FAST_INPUT_BYTES: usize = 16;
const LENGTH_EXTRA_BITS_MAX: u32 = 5;
const DISTANCE_EXTRA_BITS_MAX: u32 = 13;
const DISTANCE_BITS_MAX: u32 = CODE_BITS_MAX + DISTANCE_EXTRA_BITS_MAX;
const REFILL_BYTES: usize = 8;
const REFILLED_BITS_MIN: u32 = u64::BITS - 8;
const REFILL_WORDS_MAX: u32 = REFILLED_BITS_MIN / 8;
const FAST_WRITE_MAX_BYTES: usize = CHUNKED_MATCH_MAX_BYTES + PAIR_RUN_MAX_BYTES;
const CODE_LENGTH_CODES: usize = 19;
const LITERALS_MAX: u16 = 286;
const DISTANCES_MAX: u16 = 30;
const LENGTHS_MAX: usize = 320;
pub const PAIRS_AFTER_BYTES: usize = 8192;
const ORDER: [u8; CODE_LENGTH_CODES] = [
    16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15,
];
const GZIP_MAGIC: u64 = 0x8b1f;
const DEFLATE_METHOD: u16 = 8;
const WINDOW_BITS_MAX: u64 = 7;
const PRESET_DICTIONARY: u64 = 0x2000;
const HEADER_CRC: u16 = 0x0200;
const EXTRA: u16 = 0x0400;
const NAME: u16 = 0x0800;
const COMMENT: u16 = 0x1000;
const RESERVED_FLAGS: u16 = 0xe000;
const _: () = assert!(LITERALS_MAX as usize + DISTANCES_MAX as usize <= LENGTHS_MAX);
const _: () = assert!(REFILLED_BITS_MIN >= LITERALS_PER_REFILL * FAST_BITS);
const _: () = assert!(REFILLED_BITS_MIN >= DISTANCE_BITS_MAX);
const _: () = assert!(
    REFILLED_BITS_MIN - (LITERALS_PER_REFILL - 1) * FAST_BITS
        >= CODE_BITS_MAX + LENGTH_EXTRA_BITS_MAX
);
const _: () = assert!(REFILL_BYTES * 8 == u64::BITS as usize);
const _: () = assert!(REFILL_WORDS_MAX as usize == REFILL_BYTES - 1);
const _: () = assert!(REFILLED_BITS_MIN == REFILL_WORDS_MAX * 8);
const _: () = assert!(FAST_INPUT_BYTES >= REFILL_BYTES + REFILL_WORDS_MAX as usize);
const _: () =
    assert!(FAST_WRITE_MAX_BYTES >= CHUNKED_MATCH_MAX_BYTES + LITERALS_PER_REFILL as usize - 1);
const _: () = assert!(FAST_WRITE_MAX_BYTES >= CHUNKED_MATCH_MAX_BYTES + PAIR_RUN_MAX_BYTES - 2);
const _: () = assert!(REFILLED_BITS_MIN >= PAIR_LOOKUPS * PAIR_BITS);
const _: () = assert!(
    REFILLED_BITS_MIN - (PAIR_LOOKUPS - 1) * PAIR_BITS >= CODE_BITS_MAX + LENGTH_EXTRA_BITS_MAX
);
const _: () = assert!(FAST_WRITE_MAX_BYTES >= CHUNKED_MATCH_MAX_BYTES);
const _: () = assert!(LENGTH_EXTRA_BITS_MAX == extra_bits_max(&LENGTH_EXTRA));
const _: () = assert!(DISTANCE_EXTRA_BITS_MAX == extra_bits_max(&DISTANCE_EXTRA));
const _: () = assert!(
    DISTANCE_BASE[DISTANCE_SYMBOLS - 1] as usize + (1 << DISTANCE_EXTRA[DISTANCE_SYMBOLS - 1]) - 1
        == WINDOW_BYTES
);

#[expect(
    clippy::indexing_slicing,
    reason = "const evaluation checks every index"
)]
const fn extra_bits_max(extras: &[u8]) -> u32 {
    let (mut most, mut at) = (0, 0);
    // Bound: `at` rises by one each pass up to the table's length.
    while at < extras.len() {
        if extras[at] as u32 > most {
            most = extras[at] as u32;
        }
        at += 1;
    }
    most
}
const _: () = assert!(DISTANCE_SYMBOLS == DISTANCES_MAX as usize);

#[derive(Clone, Copy)]
enum Mode {
    Header,
    DictionaryId,
    Flags,
    Time,
    System,
    ExtraLength,
    Extra,
    Name,
    Comment,
    HeaderCrc,
    Block,
    Stored,
    Copy,
    Table,
    CodeLengthCodes,
    CodeLengths,
    Symbol,
    Literal(u8),
    LengthExtra(u8),
    Distance,
    DistanceExtra(u8),
    Match,
    Check,
    Length,
    Done,
}

enum Step {
    Next(Mode),
    Wait,
}

type Flow = Result<Step, Error>;

#[derive(Clone, Copy)]
enum Table {
    Literals,
    Distances,
}

#[derive(Clone, Copy, Default)]
struct Counts {
    literals: u16,
    distances: u16,
    codes: u16,
}

pub struct Inflate {
    wrapper: Wrapper,
    mode: Mode,
    hold: u64,
    bits: u32,
    flags: u16,
    last: bool,
    length: u32,
    distance: u32,
    check: u32,
    produced: u64,
    block_start: u32,
    after_long: bool,
    counts: Counts,
    have: u16,
    lengths: [u8; LENGTHS_MAX],
    fixed: bool,
    literals: Huffman,
    distances: Huffman,
    pairs: Pairs,
}

impl Inflate {
    pub fn new(wrapper: Wrapper) -> Self {
        Inflate {
            wrapper,
            mode: Mode::Header,
            hold: 0,
            bits: 0,
            flags: 0,
            last: false,
            length: 0,
            distance: 0,
            check: 0,
            produced: 0,
            block_start: 0,
            after_long: false,
            counts: Counts::default(),
            have: 0,
            lengths: [0; LENGTHS_MAX],
            fixed: false,
            literals: Huffman::EMPTY,
            distances: Huffman::EMPTY,
            pairs: Pairs::EMPTY,
        }
    }

    pub fn produced_bytes(&self) -> u64 {
        self.produced
    }

    pub fn inflate(
        &mut self,
        input: &mut &[u8],
        out: &mut Vec<u8>,
        room_bytes: usize,
    ) -> Result<Status, Error> {
        let start = out.len();
        let held = u64::try_from(start).unwrap_or(u64::MAX);
        assert!(
            held >= self.produced.min(WINDOW_BYTES as u64),
            "the output holds the stream's last window of bytes"
        );
        out.reserve_exact(room_bytes);
        let mut room = Output {
            bytes: out,
            start,
            at: start,
            end: start + room_bytes,
        };
        let result = self.run(input, &mut room, start);
        let written = room.at;
        assert!(
            written <= start + room_bytes,
            "the output stays within its room"
        );
        out.truncate(written);
        result
    }

    fn run(
        &mut self,
        input: &mut &[u8],
        out: &mut Output<'_>,
        mut summed: usize,
    ) -> Result<Status, Error> {
        // Bound: each pass takes input bits, writes output, or moves to a mode that does, and a
        // pass that can do neither waits; the stream's end returns.
        loop {
            if let Mode::Check = self.mode {
                self.sum_out(out, summed);
                summed = out.at;
            }
            match self.step(input, out) {
                Ok(Step::Next(Mode::Done)) => {
                    self.mode = Mode::Done;
                    break Ok(Status::StreamEnd);
                }
                Ok(Step::Next(mode)) => self.mode = mode,
                Ok(Step::Wait) => {
                    self.sum_out(out, summed);
                    break Ok(Status::Pending);
                }
                Err(error) => break Err(error),
            }
        }
    }

    fn sum_out(&mut self, out: &Output<'_>, from: usize) {
        self.sum(out.bytes.get(from..out.at).unwrap_or_default());
    }

    fn sum(&mut self, bytes: &[u8]) {
        self.check = match self.wrapper {
            Wrapper::Zlib => adler32(self.check, bytes),
            Wrapper::Gzip => crc32(self.check, bytes),
        };
    }

    fn step(&mut self, input: &mut &[u8], out: &mut Output<'_>) -> Flow {
        match self.mode {
            Mode::Header => self.header(input),
            Mode::DictionaryId => Ok(match self.take(input, 32) {
                Some(_) => return Err(Error::Dictionary),
                None => Step::Wait,
            }),
            Mode::Flags
            | Mode::Time
            | Mode::System
            | Mode::ExtraLength
            | Mode::Extra
            | Mode::Name
            | Mode::Comment
            | Mode::HeaderCrc => self.gzip_header(input),
            Mode::Block => self.block(input),
            Mode::Stored => self.stored(input),
            Mode::Copy => Ok(self.copy(input, out)),
            Mode::Table | Mode::CodeLengthCodes => self.table(input),
            Mode::CodeLengths => self.code_lengths(input),
            Mode::Symbol if input.len() >= FAST_INPUT_BYTES && out.room() != 0 => {
                self.fast(input, out)
            }
            Mode::Symbol => self.symbol(input),
            Mode::Literal(byte) => Ok(self.literal(byte, out)),
            Mode::LengthExtra(extra) => Ok(self.extra(input, extra, Mode::Distance)),
            Mode::Distance => self.distance(input),
            Mode::DistanceExtra(extra) => Ok(self.extra(input, extra, Mode::Match)),
            Mode::Match => self.copy_match(out),
            Mode::Check | Mode::Length => self.trailer(input),
            Mode::Done => Ok(Step::Next(Mode::Done)),
        }
    }

    fn need(&mut self, input: &mut &[u8], count: u32) -> bool {
        assert!(count <= 32 + 8, "a read holds at most 40 bits");
        // Bound: each pass takes one input byte, up to the bits asked for.
        while self.bits < count {
            let Some((&byte, rest)) = input.split_first() else {
                return false;
            };
            self.hold |= u64::from(byte) << self.bits;
            self.bits += 8;
            *input = rest;
        }
        true
    }

    fn peek(&self, count: u32) -> u32 {
        u32::try_from(self.hold & ((1 << count) - 1)).unwrap_or(0)
    }

    fn drop_bits(&mut self, count: u32) {
        assert!(count <= self.bits, "a drop takes held bits");
        self.hold >>= count;
        self.bits -= count;
    }

    fn take(&mut self, input: &mut &[u8], count: u32) -> Option<u32> {
        if !self.need(input, count) {
            return None;
        }
        let value = self.peek(count);
        self.drop_bits(count);
        Some(value)
    }

    fn header(&mut self, input: &mut &[u8]) -> Flow {
        if !self.need(input, 16) {
            return Ok(Step::Wait);
        }
        if self.wrapper == Wrapper::Gzip {
            if self.hold != GZIP_MAGIC {
                return Err(Error::HeaderCheck);
            }
            self.check = crc32(0, &[0x1f, 0x8b]);
            self.drop_bits(16);
            return Ok(Step::Next(Mode::Flags));
        }
        if !((self.peek(8) << 8) + self.peek(16) / 256).is_multiple_of(31) {
            return Err(Error::HeaderCheck);
        }
        if u16::try_from(self.peek(4)).unwrap_or(0) != DEFLATE_METHOD {
            return Err(Error::Method);
        }
        if (self.hold >> 4) & 0xf > WINDOW_BITS_MAX {
            return Err(Error::WindowSize);
        }
        let dictionary = self.hold & PRESET_DICTIONARY != 0;
        self.drop_bits(16);
        self.check = 1;
        Ok(Step::Next(if dictionary {
            Mode::DictionaryId
        } else {
            Mode::Block
        }))
    }

    fn header_bits(&mut self, input: &mut &[u8], count: u32) -> Option<u32> {
        let value = self.take(input, count)?;
        if self.flags & HEADER_CRC != 0 {
            let bytes = value.to_le_bytes();
            self.check = crc32(
                self.check,
                bytes.get(..index(count / 8)).unwrap_or_default(),
            );
        }
        Some(value)
    }

    fn gzip_header(&mut self, input: &mut &[u8]) -> Flow {
        let next = match self.mode {
            Mode::Flags => return self.gzip_flags(input),
            Mode::Time => self.header_bits(input, 32).map(|_| Mode::System),
            Mode::System => self.header_bits(input, 16).map(|_| Mode::ExtraLength),
            Mode::ExtraLength => self.extra_length(input),
            Mode::Extra => self.extra_field(input),
            Mode::Name => self.text_field(input, NAME, Mode::Comment),
            Mode::Comment => self.text_field(input, COMMENT, Mode::HeaderCrc),
            _ => return self.header_crc(input),
        };
        Ok(next.map_or(Step::Wait, Step::Next))
    }

    fn gzip_flags(&mut self, input: &mut &[u8]) -> Flow {
        if !self.need(input, 16) {
            return Ok(Step::Wait);
        }
        self.flags = u16::try_from(self.peek(16)).unwrap_or(0);
        if self.flags & 0xff != DEFLATE_METHOD {
            return Err(Error::Method);
        }
        if self.flags & RESERVED_FLAGS != 0 {
            return Err(Error::HeaderFlags);
        }
        self.header_bits(input, 16);
        Ok(Step::Next(Mode::Time))
    }

    fn extra_length(&mut self, input: &mut &[u8]) -> Option<Mode> {
        if self.flags & EXTRA != 0 {
            self.length = self.header_bits(input, 16)?;
        }
        Some(Mode::Extra)
    }

    fn extra_field(&mut self, input: &mut &[u8]) -> Option<Mode> {
        if self.flags & EXTRA != 0 {
            let taken = index(self.length).min(input.len());
            let (field, rest) = input.split_at(taken);
            if self.flags & HEADER_CRC != 0 {
                self.check = crc32(self.check, field);
            }
            *input = rest;
            self.length -= u32::try_from(taken).unwrap_or(0);
            if self.length != 0 {
                return None;
            }
        }
        Some(Mode::Name)
    }

    fn text_field(&mut self, input: &mut &[u8], flag: u16, next: Mode) -> Option<Mode> {
        if self.flags & flag == 0 {
            return Some(next);
        }
        let (mut taken, mut ended) = (0, false);
        // Bound: `taken` rises by one each pass up to the input's length.
        while let Some(&byte) = input.get(taken) {
            taken += 1;
            if byte == 0 {
                ended = true;
                break;
            }
        }
        let (field, rest) = input.split_at(taken);
        if self.flags & HEADER_CRC != 0 {
            self.check = crc32(self.check, field);
        }
        *input = rest;
        if ended { Some(next) } else { None }
    }

    fn header_crc(&mut self, input: &mut &[u8]) -> Flow {
        if self.flags & HEADER_CRC != 0 {
            if !self.need(input, 16) {
                return Ok(Step::Wait);
            }
            if self.peek(16) != self.check & 0xffff {
                return Err(Error::HeaderCrc);
            }
            self.drop_bits(16);
        }
        self.check = 0;
        Ok(Step::Next(Mode::Block))
    }

    fn block(&mut self, input: &mut &[u8]) -> Flow {
        if self.last {
            self.drop_bits(self.bits % 8);
            return Ok(Step::Next(Mode::Check));
        }
        let Some(header) = self.take(input, 3) else {
            return Ok(Step::Wait);
        };
        self.last = header & 1 != 0;
        self.after_long = self.block_shown() >= PAIRS_AFTER_BYTES;
        self.block_start = self.produced_low();
        Ok(Step::Next(match header >> 1 {
            0 => Mode::Stored,
            1 => {
                self.fixed();
                Mode::Symbol
            }
            2 => {
                self.fixed = false;
                Mode::Table
            }
            _ => return Err(Error::BlockType),
        }))
    }

    fn produced_low(&self) -> u32 {
        u32::try_from(self.produced % (1 << u32::BITS)).unwrap_or(0)
    }

    fn block_shown(&self) -> usize {
        index(self.produced_low().wrapping_sub(self.block_start))
    }

    fn stored(&mut self, input: &mut &[u8]) -> Flow {
        self.drop_bits(self.bits % 8);
        let Some(lengths) = self.take(input, 32) else {
            return Ok(Step::Wait);
        };
        if lengths & 0xffff != !(lengths >> 16) & 0xffff {
            return Err(Error::StoredLengths);
        }
        self.length = lengths & 0xffff;
        Ok(Step::Next(Mode::Copy))
    }

    fn copy(&mut self, input: &mut &[u8], out: &mut Output<'_>) -> Step {
        let taken = index(self.length).min(out.room()).min(input.len());
        if self.length != 0 && taken == 0 {
            return Step::Wait;
        }
        let (bytes, rest) = input.split_at(taken);
        out.extend(bytes);
        *input = rest;
        self.length -= u32::try_from(taken).unwrap_or(0);
        self.produced += u64::try_from(taken).unwrap_or(0);
        Step::Next(if self.length == 0 {
            Mode::Block
        } else {
            Mode::Copy
        })
    }

    fn fixed(&mut self) {
        if self.fixed {
            return;
        }
        self.fixed = true;
        self.literals.clone_from(&FIXED_LITERAL_CODE);
        self.distances.clone_from(&FIXED_DISTANCE_CODE);
        self.pairs.stale();
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`have` stays below the code length codes' count, at most 19"
    )]
    fn table(&mut self, input: &mut &[u8]) -> Flow {
        if let Mode::Table = self.mode {
            let Some(counts) = self.take(input, 14) else {
                return Ok(Step::Wait);
            };
            let counts = Counts {
                literals: u16::try_from(counts & 0x1f).unwrap_or(0) + 257,
                distances: u16::try_from((counts >> 5) & 0x1f).unwrap_or(0) + 1,
                codes: u16::try_from(counts >> 10).unwrap_or(0) + 4,
            };
            if counts.literals > LITERALS_MAX || counts.distances > DISTANCES_MAX {
                return Err(Error::SymbolCounts);
            }
            (self.counts, self.have) = (counts, 0);
            self.lengths[..CODE_LENGTH_CODES].fill(0);
            return Ok(Step::Next(Mode::CodeLengthCodes));
        }
        assert!(
            usize::from(self.counts.codes) <= CODE_LENGTH_CODES,
            "at most 19 codes"
        );
        // Bound: each pass reads one of at most 19 code length code lengths.
        while self.have < self.counts.codes {
            match self.take(input, 3) {
                Some(length) => {
                    self.lengths[usize::from(ORDER[usize::from(self.have)])] =
                        u8::try_from(length).unwrap_or(0);
                    self.have += 1;
                }
                None => break,
            }
        }
        if self.have < self.counts.codes {
            return Ok(Step::Wait);
        }
        if !self
            .distances
            .build(&self.lengths[..CODE_LENGTH_CODES], Alphabet::CodeLengths)
        {
            return Err(Error::CodeLengthsSet);
        }
        self.have = 0;
        Ok(Step::Next(Mode::CodeLengths))
    }

    fn code_lengths(&mut self, input: &mut &[u8]) -> Flow {
        let literals = usize::from(self.counts.literals);
        let total = literals + usize::from(self.counts.distances);
        assert!(total <= LENGTHS_MAX, "the counts fit the lengths");
        // Bound: each pass sets one or more of at most 316 lengths, or ends the loop.
        let read = loop {
            if usize::from(self.have) >= total {
                break Ok(true);
            }
            let Some((symbol, used)) = self.code_length_symbol(input) else {
                break Ok(false);
            };
            match self.repeat(input, symbol, used, total) {
                Ok(Some(step)) => self.have += step,
                Ok(None) => break Ok(false),
                Err(error) => break Err(error),
            }
        };
        if !read? {
            return Ok(Step::Wait);
        }
        if self.lengths.get(usize::from(END_OF_BLOCK)) == Some(&0) {
            return Err(Error::MissingEndOfBlock);
        }
        let lengths = self.lengths.get(..literals).unwrap_or_default();
        if !self.literals.build(lengths, Alphabet::Literals) {
            return Err(Error::LiteralLengthsSet);
        }
        self.pairs_after_table();
        let distances = self.lengths.get(literals..total).unwrap_or_default();
        if !self.distances.build(distances, Alphabet::Distances) {
            return Err(Error::DistancesSet);
        }
        Ok(Step::Next(Mode::Symbol))
    }

    fn pairs_after_table(&mut self) {
        if !(self.pairs.useful() && crate::canary::planted(crate::canary::PAIRS_KEPT)) {
            self.pairs.stale();
        }
    }

    fn code_length_symbol(&mut self, input: &mut &[u8]) -> Option<(u16, u32)> {
        // Bound: each pass takes one more input byte, and a code has at most 15 bits.
        loop {
            let hold = self.hold % (1 << CODE_LENGTH_BITS_MAX);
            match self.distances.decode(hold, self.bits) {
                Decoded::Symbol(symbol, used) => return Some((symbol, used)),
                Decoded::Invalid(used) => return Some((0, used)),
                Decoded::More if self.need(input, self.bits + 1) => {}
                Decoded::More => return None,
            }
        }
    }

    fn repeat(
        &mut self,
        input: &mut &[u8],
        symbol: u16,
        used: u32,
        total: usize,
    ) -> Result<Option<u16>, Error> {
        let at = usize::from(self.have);
        if symbol < 16 {
            self.drop_bits(used);
            if let Some(length) = self.lengths.get_mut(at) {
                *length = u8::try_from(symbol).unwrap_or(0);
            }
            return Ok(Some(1));
        }
        let (extra, base) = match symbol {
            16 => (2, 3),
            17 => (3, 3),
            _ => (7, 11),
        };
        if !self.need(input, used + extra) {
            return Ok(None);
        }
        self.drop_bits(used);
        if symbol == 16 && at == 0 {
            return Err(Error::BitLengthRepeat);
        }
        let count = base + self.peek(extra);
        self.drop_bits(extra);
        if at + index(count) > total {
            return Err(Error::BitLengthRepeat);
        }
        let length = if symbol == 16 {
            self.lengths.get(at - 1).copied().unwrap_or(0)
        } else {
            0
        };
        if let Some(lengths) = self.lengths.get_mut(at..at + index(count)) {
            lengths.fill(length);
        }
        Ok(Some(u16::try_from(count).unwrap_or(0)))
    }

    fn symbol(&mut self, input: &mut &[u8]) -> Flow {
        let Some(symbol) = self.decode(input, Table::Literals)? else {
            return Ok(Step::Wait);
        };
        if let Ok(byte) = u8::try_from(symbol) {
            return Ok(Step::Next(Mode::Literal(byte)));
        }
        Ok(Step::Next(match symbol {
            END_OF_BLOCK => Mode::Block,
            257..LITERALS_MAX => {
                let at = usize::from(symbol - 257);
                let base = LENGTH_BASE.get(at).copied().unwrap_or(0);
                self.length = u32::from(base);
                Mode::LengthExtra(LENGTH_EXTRA.get(at).copied().unwrap_or(0))
            }
            _ => return Err(Error::LiteralLengthCode),
        }))
    }

    fn distance(&mut self, input: &mut &[u8]) -> Flow {
        let Some(symbol) = self.decode(input, Table::Distances)? else {
            return Ok(Step::Wait);
        };
        let at = usize::from(symbol);
        let (Some(&base), Some(&extra)) = (DISTANCE_BASE.get(at), DISTANCE_EXTRA.get(at)) else {
            return Err(Error::DistanceCode);
        };
        self.distance = u32::from(base);
        Ok(Step::Next(Mode::DistanceExtra(extra)))
    }

    fn decode(&mut self, input: &mut &[u8], table: Table) -> Result<Option<u16>, Error> {
        // Bound: each pass takes one more input byte, and a code has at most 15 bits.
        loop {
            let code = match table {
                Table::Literals => &self.literals,
                Table::Distances => &self.distances,
            };
            match code.decode(self.hold, self.bits) {
                Decoded::Symbol(symbol, used) => {
                    self.drop_bits(used);
                    return Ok(Some(symbol));
                }
                Decoded::Invalid(_) => {
                    return Err(match table {
                        Table::Literals => Error::LiteralLengthCode,
                        Table::Distances => Error::DistanceCode,
                    });
                }
                Decoded::More if self.need(input, self.bits + 1) => {}
                Decoded::More => return Ok(None),
            }
        }
    }

    fn extra(&mut self, input: &mut &[u8], extra: u8, next: Mode) -> Step {
        let Some(value) = self.take(input, u32::from(extra)) else {
            return Step::Wait;
        };
        match next {
            Mode::Distance => self.length += value,
            _ => self.distance += value,
        }
        Step::Next(next)
    }

    fn literal(&mut self, byte: u8, out: &mut Output<'_>) -> Step {
        if out.room() == 0 {
            return Step::Wait;
        }
        out.ready(1);
        out.push(byte);
        self.produced += 1;
        Step::Next(Mode::Symbol)
    }

    fn copy_match(&mut self, out: &mut Output<'_>) -> Flow {
        let room = out.room();
        if room == 0 {
            return Ok(Step::Wait);
        }
        if u64::from(self.distance) > self.produced {
            return Err(Error::DistanceTooFarBack);
        }
        let count = index(self.length).min(room);
        out.ready(count);
        out.copy_back(index(self.distance), count);
        self.length -= u32::try_from(count).unwrap_or(0);
        self.produced += u64::try_from(count).unwrap_or(0);
        Ok(Step::Next(if self.length == 0 {
            Mode::Symbol
        } else {
            Mode::Match
        }))
    }

    fn fast(&mut self, input: &mut &[u8], out: &mut Output<'_>) -> Flow {
        assert!(
            self.bits < u64::BITS,
            "the slow path leaves room in the bit buffer"
        );
        assert!(
            self.hold >> self.bits == 0,
            "the bit buffer holds no bits past its count"
        );
        let produced = usize::try_from(self.produced).unwrap_or(usize::MAX);
        let mut run = Run {
            hold: self.hold,
            bits: self.bits,
            at: 0,
            to: out.at,
            stop: 0,
            floor: out.at.saturating_sub(produced),
        };
        let start = out.at;
        let shown = if self.after_long {
            PAIRS_AFTER_BYTES
        } else {
            self.block_shown()
        };
        let mut pairs_at = self
            .pairs
            .due()
            .then(|| start + PAIRS_AFTER_BYTES.saturating_sub(shown));
        // Bound: each pass writes up to its stop, which the readied bytes move on by 280 or
        // more, or takes input bytes, until fewer than 8 remain or the room runs short.
        let result = loop {
            if input.len() < run.at + FAST_INPUT_BYTES {
                break Ok(Mode::Symbol);
            }
            if out.end - run.to < FAST_WRITE_MAX_BYTES {
                out.at = run.to;
                out.ready(out.end - run.to);
                break self.tail_mode(input, out, &mut run);
            }
            out.at = run.to;
            out.ready(FAST_WRITE_MAX_BYTES);
            run.stop = out.end.min(out.bytes.len()) - FAST_WRITE_MAX_BYTES;
            if let Some(at) = pairs_at {
                if run.to >= at {
                    self.pairs.build(&self.literals);
                    pairs_at = None;
                } else {
                    run.stop = run.stop.min(at);
                }
            }
            match self.stretch(input, out.bytes.as_mut_slice(), &mut run) {
                Ok(None) => {}
                Ok(Some(mode)) => break Ok(mode),
                Err(error) => break Err(error),
            }
        };
        let unread = run.bits / 8;
        self.produced += u64::try_from(run.to - start).unwrap_or(0);
        out.at = run.to;
        self.bits = run.bits - unread * 8;
        self.hold = run.hold & ((1 << self.bits) - 1);
        assert!(
            self.bits < 8,
            "the fast path hands back only a partial byte"
        );
        *input = input.get(run.at - index(unread)..).unwrap_or_default();
        result.map(Step::Next)
    }

    #[inline(never)]
    fn stretch(
        &self,
        input: &[u8],
        bytes: &mut [u8],
        run: &mut Run,
    ) -> Result<Option<Mode>, Error> {
        let mut local = *run;
        // Bound: each pass writes one or more bytes up to the stop, or ends the run.
        let result = loop {
            if local.to > local.stop || local.at + FAST_INPUT_BYTES > input.len() {
                break Ok(None);
            }
            local.refill(input);
            let entry = self.literals_run(bytes, &mut local);
            if entry == LITERAL_ENTRY {
                continue;
            }
            match self.fast_symbol(input, bytes, &mut local, entry) {
                Ok(None) => {}
                Ok(Some(mode)) => break Ok(Some(mode)),
                Err(error) => break Err(error),
            }
        };
        *run = local;
        result
    }

    #[inline(never)]
    fn tail(
        &self,
        input: &[u8],
        bytes: &mut [u8],
        run: &mut Run,
        end: usize,
    ) -> Result<Tail, Error> {
        // Bound: each pass writes one or more bytes up to `end`, or ends the tail.
        while run.to < end && run.at + FAST_INPUT_BYTES <= input.len() {
            run.refill(input);
            let entry = self.tail_literals(bytes, run, end);
            if entry == LITERAL_ENTRY || run.to == end {
                continue;
            }
            if let Some(tail) = self.tail_symbol(input, bytes, run, end, entry)? {
                return Ok(tail);
            }
        }
        Ok(Tail::Next(Mode::Symbol))
    }

    #[expect(clippy::indexing_slicing, reason = "`at` stays below the slots' count")]
    fn tail_literals(&self, bytes: &mut [u8], run: &mut Run, end: usize) -> u32 {
        let Some(slots) = bytes.get_mut(run.to..end) else {
            return LITERAL_ENTRY;
        };
        let count = slots.len().min(LITERALS_PER_REFILL as usize);
        let mut at = 0;
        // Bound: `at` rises by one each pass up to four literals.
        loop {
            if at == count {
                break LITERAL_ENTRY;
            }
            let entry = self.literals.fast_entry(run.hold);
            if !entry_is_literal(entry) {
                break entry;
            }
            slots[at] = entry_byte(entry);
            run.to += 1;
            run.drop_entry(entry);
            at += 1;
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "the tail writes below `end`, which the caller readied"
    )]
    fn tail_symbol(
        &self,
        input: &[u8],
        bytes: &mut [u8],
        run: &mut Run,
        end: usize,
        entry: u32,
    ) -> Result<Option<Tail>, Error> {
        let entry = if entry_used(entry) == 0 {
            self.literals.entry(run.hold)?
        } else {
            entry
        };
        run.drop_entry(entry);
        if entry_is_literal(entry) {
            bytes[run.to] = entry_byte(entry);
            run.to += 1;
            return Ok(None);
        }
        if entry_is_special(entry) {
            if entry_ends_block(entry) {
                return Ok(Some(Tail::Next(Mode::Block)));
            }
            return Err(Error::LiteralLengthCode);
        }
        let length = index(entry_base(entry)) + index(run.take(entry_extra(entry)));
        if run.bits < DISTANCE_BITS_MAX {
            run.refill(input);
        }
        let entry = self.distances.entry(run.hold)?;
        run.drop_entry(entry);
        if entry_is_special(entry) {
            return Err(Error::DistanceCode);
        }
        let distance = index(entry_base(entry)) + index(run.take(entry_extra(entry)));
        if distance > run.to - run.floor {
            return Err(Error::DistanceTooFarBack);
        }
        let count = length.min(end - run.to);
        run.to = copy_back(bytes, run.to, distance, count);
        Ok((count < length).then_some(Tail::Match {
            length: length - count,
            distance,
        }))
    }

    fn tail_mode(
        &mut self,
        input: &[u8],
        out: &mut Output<'_>,
        run: &mut Run,
    ) -> Result<Mode, Error> {
        let tail = self.tail(input, out.bytes.as_mut_slice(), run, out.end)?;
        Ok(self.after_tail(tail))
    }

    fn after_tail(&mut self, tail: Tail) -> Mode {
        match tail {
            Tail::Next(mode) => mode,
            Tail::Match { length, distance } => {
                self.length = u32::try_from(length).unwrap_or(0);
                self.distance = u32::try_from(distance).unwrap_or(0);
                Mode::Match
            }
        }
    }

    #[expect(clippy::indexing_slicing, reason = "`at` stays below the slots' count")]
    fn literals_run(&self, bytes: &mut [u8], run: &mut Run) -> u32 {
        if self.pairs.useful() {
            return self.pairs_run(bytes, run);
        }
        let rest = bytes.get_mut(run.to..);
        assert!(
            rest.is_some(),
            "the run's stop leaves room for a literal run"
        );
        let Some(rest) = rest else {
            return LITERAL_ENTRY;
        };
        let slots = rest.first_chunk_mut::<{ LITERALS_PER_REFILL as usize }>();
        assert!(
            slots.is_some(),
            "the run's stop leaves room for a literal run"
        );
        let Some(slots) = slots else {
            return LITERAL_ENTRY;
        };
        let mut entry = self.literals.fast_entry(run.hold);
        let mut at = 0;
        // Bound: `at` rises by one each pass up to four literals.
        loop {
            if at == slots.len() {
                break LITERAL_ENTRY;
            }
            if !entry_is_literal(entry) {
                break entry;
            }
            slots[at] = entry_byte(entry);
            run.to += 1;
            run.drop_entry(entry);
            entry = self.literals.fast_entry(run.hold);
            at += 1;
        }
    }

    fn pairs_run(&self, bytes: &mut [u8], run: &mut Run) -> u32 {
        let rest = bytes.get_mut(run.to..);
        assert!(rest.is_some(), "the run's stop leaves room for a pair run");
        let Some(rest) = rest else {
            return LITERAL_ENTRY;
        };
        let slots = rest.first_chunk_mut::<PAIR_RUN_MAX_BYTES>();
        assert!(slots.is_some(), "the run's stop leaves room for a pair run");
        let Some(slots) = slots else {
            return LITERAL_ENTRY;
        };
        let mut at = 0;
        for _ in 0..PAIR_LOOKUPS {
            let pair = self.pairs.entry(run.hold);
            if pair_is_miss(pair) {
                run.to += at;
                return self.literals.fast_entry(run.hold);
            }
            if let Some(two) = slots.get_mut(at..at + 2) {
                two.copy_from_slice(&pair_bytes(pair));
            }
            at += pair_count(pair);
            run.drop_entry(pair);
        }
        run.to += at;
        LITERAL_ENTRY
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "the run's stop leaves a chunked match's readied bytes past every write"
    )]
    fn fast_symbol(
        &self,
        input: &[u8],
        bytes: &mut [u8],
        run: &mut Run,
        entry: u32,
    ) -> Result<Option<Mode>, Error> {
        let entry = if entry_used(entry) == 0 {
            self.literals.entry(run.hold)?
        } else {
            entry
        };
        run.drop_entry(entry);
        if entry_is_literal(entry) {
            bytes[run.to] = entry_byte(entry);
            run.to += 1;
            return Ok(None);
        }
        if entry_is_special(entry) {
            if entry_ends_block(entry) {
                return Ok(Some(Mode::Block));
            }
            return Err(Error::LiteralLengthCode);
        }
        let length = index(entry_base(entry)) + index(run.take(entry_extra(entry)));
        if run.bits < DISTANCE_BITS_MAX {
            run.refill(input);
        }
        let entry = self.distances.entry(run.hold)?;
        run.drop_entry(entry);
        if entry_is_special(entry) {
            return Err(Error::DistanceCode);
        }
        let distance = index(entry_base(entry)) + index(run.take(entry_extra(entry)));
        if distance > run.to - run.floor {
            return Err(Error::DistanceTooFarBack);
        }
        run.to = if distance >= CHUNK_BYTES {
            copy_chunks(bytes, run.to, distance, length)
        } else {
            copy_back(bytes, run.to, distance, length)
        };
        Ok(None)
    }

    fn trailer(&mut self, input: &mut &[u8]) -> Flow {
        let Some(value) = self.take(input, 32) else {
            return Ok(Step::Wait);
        };
        if let Mode::Check = self.mode {
            let given = match self.wrapper {
                Wrapper::Zlib => value.swap_bytes(),
                Wrapper::Gzip => value,
            };
            if given != self.check {
                return Err(Error::DataCheck);
            }
            if self.wrapper == Wrapper::Zlib {
                return Ok(Step::Next(Mode::Done));
            }
            return Ok(Step::Next(Mode::Length));
        }
        if u64::from(value) != self.produced & u64::from(u32::MAX) {
            return Err(Error::LengthCheck);
        }
        Ok(Step::Next(Mode::Done))
    }
}

#[derive(Clone, Copy)]
enum Tail {
    Next(Mode),
    Match { length: usize, distance: usize },
}

#[derive(Clone, Copy)]
struct Run {
    hold: u64,
    bits: u32,
    at: usize,
    to: usize,
    stop: usize,
    floor: usize,
}

impl Run {
    fn drop_entry(&mut self, entry: u32) {
        #[cfg(feature = "fuzz")]
        assert!(entry_used(entry) <= self.bits, "a code takes held bits");
        self.hold = self.hold.wrapping_shr(entry);
        self.bits -= entry_used(entry);
    }

    fn refill(&mut self, input: &[u8]) {
        let rest = input.get(self.at..).unwrap_or_default();
        let word = rest.first_chunk::<REFILL_BYTES>();
        assert!(word.is_some(), "a refill has eight input bytes");
        let word = u64::from_le_bytes(word.copied().unwrap_or_default());
        self.hold |= word << self.bits;
        self.at += index(REFILL_WORDS_MAX - self.bits / 8);
        self.bits |= REFILLED_BITS_MIN;
    }

    fn drop_bits(&mut self, count: u32) {
        assert!(count <= self.bits, "extra bits are held bits");
        self.hold >>= count;
        self.bits -= count;
    }

    fn take(&mut self, count: u32) -> u32 {
        let value = u32::try_from(self.hold & ((1 << count) - 1)).unwrap_or(0);
        self.drop_bits(count);
        value
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "const evaluation checks every index"
)]
const _: () = assert!(MATCH_MAX_BYTES == LENGTH_BASE[LENGTH_BASE.len() - 1] as usize);
