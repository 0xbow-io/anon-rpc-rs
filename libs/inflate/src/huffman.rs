use crate::Error;

pub(crate) const FAST_BITS: u32 = 10;
pub(crate) const CODE_BITS_MAX: u32 = 15;
pub(crate) const SYMBOLS_MAX: usize = 288;
pub(crate) const LENGTH_SYMBOLS: usize = 29;
pub(crate) const DISTANCE_SYMBOLS: usize = 30;
const FAST_SLOTS: usize = 1 << FAST_BITS;
pub(crate) const CODE_LENGTH_BITS_MAX: u32 = 7;
const CODE_LENGTH_SLOTS: usize = 1 << CODE_LENGTH_BITS_MAX;
pub(crate) const PAIR_BITS: u32 = 12;
const PAIR_SLOTS: usize = 1 << PAIR_BITS;
const PAIR_MISS: u32 = 1 << 6;
const PAIR_TWO_BIT: u32 = 1 << 7;
const PAIR_FIRST_SHIFT: u32 = 8;
const PAIR_SECOND_SHIFT: u32 = 16;
const LENGTH_COUNTS: usize = CODE_BITS_MAX as usize + 1;
const FIXED_LITERALS: usize = 288;
const FIXED_DISTANCES: usize = 32;
#[expect(
    clippy::indexing_slicing,
    reason = "const evaluation checks every index"
)]
const FIXED_LITERAL_LENGTHS: [u8; FIXED_LITERALS] = {
    let mut lengths = [8; FIXED_LITERALS];
    let mut at = 144;
    // Bound: `at` rises by one each pass up to the fixed literal code's length.
    while at < FIXED_LITERALS {
        lengths[at] = if at < 256 {
            9
        } else if at < 280 {
            7
        } else {
            8
        };
        at += 1;
    }
    lengths
};
pub(crate) static FIXED_LITERAL_CODE: Huffman =
    Huffman::complete(&FIXED_LITERAL_LENGTHS, Alphabet::Literals);
pub(crate) static FIXED_DISTANCE_CODE: Huffman =
    Huffman::complete(&[5; FIXED_DISTANCES], Alphabet::Distances);

pub(crate) const LENGTH_BASE: [u16; LENGTH_SYMBOLS] = [
    3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131,
    163, 195, 227, 258,
];
pub(crate) const LENGTH_EXTRA: [u8; LENGTH_SYMBOLS] = [
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0,
];
pub(crate) const DISTANCE_BASE: [u16; DISTANCE_SYMBOLS] = [
    1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537,
    2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577,
];
pub(crate) const DISTANCE_EXTRA: [u8; DISTANCE_SYMBOLS] = [
    0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13,
    13,
];

const ENTRY_LENGTH_MASK: u32 = 15;
const ENTRY_SHIFT_MASK: u32 = u64::BITS - 1;
const ENTRY_OTHER_BIT: u32 = 1 << 6;
const ENTRY_SPECIAL_BIT: u32 = 1 << 7;
const ENTRY_SYMBOL_SHIFT: u32 = 8;
const ENTRY_SYMBOL_MASK: u32 = 0x1ff;
const ENTRY_EXTRA_SHIFT: u32 = 8;
const ENTRY_BASE_SHIFT: u32 = 12;
const ENTRY_BASE_MASK: u32 = 0x7fff;
const ENTRY_INDEX_SHIFT: u32 = 27;
const LENGTH_SYMBOL_FIRST: u16 = 257;
pub(crate) const LITERAL_ENTRY: u32 = 0;
const WALK_ENTRY: u32 = ENTRY_OTHER_BIT | ENTRY_SPECIAL_BIT;
const _: () = assert!(CODE_BITS_MAX <= ENTRY_LENGTH_MASK);
const _: () = assert!(ENTRY_LENGTH_MASK < ENTRY_OTHER_BIT);
const _: () = assert!(ENTRY_SHIFT_MASK < ENTRY_OTHER_BIT);
const _: () = assert!(ENTRY_OTHER_BIT < ENTRY_SPECIAL_BIT);
const _: () = assert!(ENTRY_SPECIAL_BIT < 1 << ENTRY_SYMBOL_SHIFT);
const _: () = assert!(ENTRY_SYMBOL_SHIFT == ENTRY_EXTRA_SHIFT);
const _: () = assert!(ENTRY_SHIFT_MASK + 1 == u64::BITS);
const _: () = assert!(FAST_BITS >= 1);
const _: () = assert!(CODE_LENGTH_BITS_MAX <= FAST_BITS);
const _: () = assert!(FAST_BITS <= CODE_BITS_MAX);
const _: () = assert!(PAIR_BITS > FAST_BITS);
const _: () = assert!(PAIR_BITS <= ENTRY_LENGTH_MASK);
const _: () = assert!(PAIR_MISS == ENTRY_OTHER_BIT);
const _: () = assert!(PAIR_TWO_BIT == ENTRY_SPECIAL_BIT);
const _: () = assert!(PAIR_FIRST_SHIFT == ENTRY_SYMBOL_SHIFT);
const _: () = assert!(PAIR_SECOND_SHIFT == PAIR_FIRST_SHIFT + u8::BITS);
const _: () = assert!(LENGTH_SYMBOL_FIRST == END_OF_BLOCK + 1);
const _: () = assert!(LENGTH_SYMBOL_FIRST as usize + LENGTH_SYMBOLS < SYMBOLS_MAX);
const _: () = assert!(ENTRY_LENGTH_MASK & ENTRY_SHIFT_MASK == ENTRY_LENGTH_MASK);
const _: () = assert!(SYMBOLS_MAX <= ENTRY_SYMBOL_MASK as usize + 1);
const _: () = assert!(ENTRY_EXTRA_SHIFT + 4 == ENTRY_BASE_SHIFT);
const _: () = assert!(ENTRY_BASE_SHIFT + ENTRY_BASE_MASK.count_ones() == ENTRY_INDEX_SHIFT);
const _: () = assert!(DISTANCE_SYMBOLS < 1 << (u32::BITS - ENTRY_INDEX_SHIFT));
const _: () = assert!((DISTANCE_BASE[DISTANCE_SYMBOLS - 1] as u32) <= ENTRY_BASE_MASK);

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Alphabet {
    CodeLengths,
    Literals,
    Distances,
}

pub(crate) enum Decoded {
    Symbol(u16, u32),
    Invalid(u32),
    More,
}

#[derive(Clone)]
pub(crate) struct Huffman {
    fast: [u32; FAST_SLOTS],
    counts: [u16; LENGTH_COUNTS],
    firsts: [u32; LENGTH_COUNTS],
    offsets: [u16; LENGTH_COUNTS],
    symbols: [u16; SYMBOLS_MAX],
    longest: u32,
    alphabet: Alphabet,
}

impl Huffman {
    pub(crate) const EMPTY: Huffman = Huffman {
        fast: [0; FAST_SLOTS],
        counts: [0; LENGTH_COUNTS],
        firsts: [0; LENGTH_COUNTS],
        offsets: [0; LENGTH_COUNTS],
        symbols: [0; SYMBOLS_MAX],
        longest: 0,
        alphabet: Alphabet::CodeLengths,
    };

    #[expect(
        clippy::indexing_slicing,
        reason = "const evaluation checks every index"
    )]
    const fn complete(lengths: &[u8], alphabet: Alphabet) -> Huffman {
        let mut table = Huffman::EMPTY;
        table.alphabet = alphabet;
        let mut symbol: u16 = 0;
        // Bound: `symbol` rises by one each pass up to the alphabet's length.
        while (symbol as usize) < lengths.len() {
            table.counts[lengths[symbol as usize] as usize] += 1;
            symbol += 1;
        }
        zero_unused(&mut table.counts);
        let (mut offsets, mut next, mut code) = ([0u16; LENGTH_COUNTS], [0u32; LENGTH_COUNTS], 0);
        let mut left = 1;
        let mut length: u32 = 1;
        // Bound: `length` rises by one each pass up to the longest code length.
        while length <= CODE_BITS_MAX {
            let at = length as usize;
            if at + 1 < LENGTH_COUNTS {
                offsets[at + 1] = offsets[at] + table.counts[at];
            }
            code = (code + table.counts[at - 1] as u32) << 1;
            next[at] = code;
            left = left * 2 - table.counts[at] as i32;
            if table.counts[at] != 0 {
                table.longest = length;
            }
            length += 1;
        }
        assert!(left == 0, "a constant code is complete");
        (table.firsts, table.offsets) = (next, offsets);
        symbol = 0;
        // Bound: `symbol` rises by one each pass up to the alphabet's length.
        while (symbol as usize) < lengths.len() {
            let bits = lengths[symbol as usize] as u32;
            let at = bits as usize;
            assert!(bits <= FAST_BITS, "a constant code fits the fast table");
            table.symbols[offsets[at] as usize] = symbol;
            offsets[at] += 1;
            let reversed = next[at].reverse_bits() >> (u32::BITS - bits);
            next[at] += 1;
            let entry = bits | FIELDS[alphabet as usize][symbol as usize];
            let mut pattern = reversed as usize;
            // Bound: the pattern steps by a code's span up to the fast table's last slot.
            while pattern < FAST_SLOTS {
                table.fast[pattern] = entry;
                pattern += 1 << bits;
            }
            symbol += 1;
        }
        table
    }

    #[expect(clippy::indexing_slicing, reason = "a code length is below 16")]
    pub(crate) fn build(&mut self, lengths: &[u8], alphabet: Alphabet) -> bool {
        assert!(lengths.len() <= SYMBOLS_MAX, "an alphabet fits the symbols");
        self.alphabet = alphabet;
        self.counts = [0; LENGTH_COUNTS];
        let mut at = 0;
        // Bound: `at` rises by one each pass up to the alphabet's length.
        while at < lengths.len() {
            let length = lengths[at];
            assert!(
                u32::from(length) <= CODE_BITS_MAX,
                "a code length fits 15 bits"
            );
            self.counts[usize::from(length)] += 1;
            at += 1;
        }
        zero_unused(&mut self.counts);
        let mut longest = LENGTH_COUNTS - 1;
        // Bound: `longest` falls by one each pass from 15 to 0.
        while longest > 0 && self.counts[longest] == 0 {
            longest -= 1;
        }
        self.longest = u32::try_from(longest).unwrap_or(0);
        if longest == 0 {
            self.fast.fill(WALK_ENTRY);
            return true;
        }
        let mut left = 1i32;
        let mut length = 1;
        // Bound: `length` rises by one each pass up to 15. Once `left` is negative it stays so.
        while length < LENGTH_COUNTS {
            left = left * 2 - i32::from(self.counts[length]);
            length += 1;
        }
        if left < 0 || (left > 0 && (alphabet == Alphabet::CodeLengths || longest != 1)) {
            return false;
        }
        if left > 0 {
            self.fast.fill(WALK_ENTRY);
        }
        self.place(lengths);
        true
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "offsets stay below the symbols the counts hold, and patterns below the fast table's slots"
    )]
    fn place(&mut self, lengths: &[u8]) {
        let mut offsets = [0u16; LENGTH_COUNTS];
        for length in 1..LENGTH_COUNTS - 1 {
            offsets[length + 1] = offsets[length] + self.counts[length];
        }
        let mut next = [0u32; LENGTH_COUNTS];
        let mut code = 0;
        let mut length = 1;
        // Bound: `length` rises by one each pass up to 15.
        while length < LENGTH_COUNTS {
            code = (code + u32::from(self.counts[length - 1])) << 1;
            next[length] = code;
            length += 1;
        }
        (self.firsts, self.offsets) = (next, offsets);
        let slots = match self.alphabet {
            Alphabet::CodeLengths => CODE_LENGTH_SLOTS,
            _ => FAST_SLOTS,
        };
        let mut symbol = 0u16;
        // Bound: `symbol` rises by one each pass up to the alphabet's length, at most 288.
        while usize::from(symbol) < lengths.len() {
            let length = lengths[usize::from(symbol)];
            if length != 0 {
                self.place_code(&mut offsets, &mut next, slots, symbol, length);
            }
            symbol += 1;
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "offsets stay below the symbols the counts hold, and patterns below the fast table's slots"
    )]
    fn place_code(
        &mut self,
        offsets: &mut [u16; LENGTH_COUNTS],
        next: &mut [u32; LENGTH_COUNTS],
        slots: usize,
        symbol: u16,
        length: u8,
    ) {
        let (at, bits) = (usize::from(length), u32::from(length));
        self.symbols[usize::from(offsets[at])] = symbol;
        offsets[at] += 1;
        let reversed = next[at].reverse_bits() >> (32 - bits);
        next[at] += 1;
        if bits > FAST_BITS {
            self.fast[slot(u64::from(reversed))] = WALK_ENTRY;
            return;
        }
        let entry = bits | fields(self.alphabet, symbol);
        let mut pattern = index(reversed);
        // Bound: the pattern steps by a code's span up to the alphabet's last slot.
        while pattern < slots {
            self.fast[pattern] = entry;
            pattern += 1 << at;
        }
    }

    #[inline]
    #[expect(
        clippy::indexing_slicing,
        reason = "`slot` keeps the index below the fast table's slots"
    )]
    pub(crate) fn decode(&self, hold: u64, bits: u32) -> Decoded {
        let entry = self.fast[slot(hold)];
        let length = entry & ENTRY_LENGTH_MASK;
        let symbol = self.symbol(entry);
        match length {
            0 => self.walk(hold, bits),
            _ if length <= bits => Decoded::Symbol(symbol, length),
            _ => Decoded::More,
        }
    }

    fn symbol(&self, entry: u32) -> u16 {
        if entry & ENTRY_OTHER_BIT == 0 || entry & ENTRY_SPECIAL_BIT != 0 {
            return u16::try_from((entry >> ENTRY_SYMBOL_SHIFT) & ENTRY_SYMBOL_MASK).unwrap_or(0);
        }
        let first = match self.alphabet {
            Alphabet::Literals => LENGTH_SYMBOL_FIRST,
            _ => 0,
        };
        first + u16::try_from(entry >> ENTRY_INDEX_SHIFT).unwrap_or(0)
    }

    #[inline]
    #[expect(
        clippy::indexing_slicing,
        reason = "`slot` keeps the index below the fast table's slots"
    )]
    pub(crate) fn fast_entry(&self, hold: u64) -> u32 {
        self.fast[slot(hold)]
    }

    #[inline]
    pub(crate) fn entry(&self, hold: u64) -> Result<u32, Error> {
        let entry = self.fast_entry(hold);
        if entry & ENTRY_LENGTH_MASK != 0 {
            return Ok(entry);
        }
        match self.walk_long(hold) {
            Some((symbol, used)) => Ok(used | fields(self.alphabet, symbol)),
            _ if self.alphabet == Alphabet::Distances => Err(Error::DistanceCode),
            _ => Err(Error::LiteralLengthCode),
        }
    }

    #[cold]
    #[expect(
        clippy::indexing_slicing,
        reason = "lengths stay within 15, and an index within the counts' symbols"
    )]
    fn walk_long(&self, hold: u64) -> Option<(u16, u32)> {
        let prefix = u32::try_from(hold % (1 << FAST_BITS)).unwrap_or(0);
        let mut code = prefix.reverse_bits() >> (u32::BITS - FAST_BITS);
        for length in FAST_BITS + 1..=self.longest {
            code = code << 1 | u32::from((hold >> (length - 1)) & 1 != 0);
            let delta = code.wrapping_sub(self.firsts[index(length)]);
            if delta < u32::from(self.counts[index(length)]) {
                let at = u32::from(self.offsets[index(length)]) + delta;
                return Some((self.symbols[index(at)], length));
            }
        }
        None
    }

    #[cold]
    #[expect(
        clippy::indexing_slicing,
        reason = "lengths stay within 15, and an index within the counts' symbols"
    )]
    fn walk(&self, hold: u64, bits: u32) -> Decoded {
        if self.longest == 0 {
            return if bits >= 1 {
                Decoded::Invalid(1)
            } else {
                Decoded::More
            };
        }
        let (mut code, mut first, mut at) = (0u32, 0u32, 0u32);
        for length in 1..=self.longest {
            if length > bits {
                return Decoded::More;
            }
            code |= u32::from((hold >> (length - 1)) & 1 != 0);
            let count = u32::from(self.counts[index(length)]);
            if code < first + count {
                return Decoded::Symbol(self.symbols[index(at + code - first)], length);
            }
            at += count;
            first = (first + count) << 1;
            code <<= 1;
        }
        Decoded::Invalid(self.longest)
    }
}

pub(crate) struct Pairs {
    slots: [u32; PAIR_SLOTS],
    useful: bool,
    due: bool,
}

impl Pairs {
    pub(crate) const EMPTY: Pairs = Pairs {
        slots: [PAIR_MISS; PAIR_SLOTS],
        useful: false,
        due: false,
    };

    pub(crate) fn stale(&mut self) {
        (self.useful, self.due) = (false, true);
    }

    pub(crate) fn due(&self) -> bool {
        self.due
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "the loop keeps `pattern` below the fast table's slots"
    )]
    pub(crate) fn build(&mut self, literals: &Huffman) {
        self.due = false;
        self.slots.fill(PAIR_MISS);
        let mut seen = 0;
        let mut pattern = 0;
        // Bound: `pattern` rises by one each pass up to the fast table's slots.
        while pattern < FAST_SLOTS {
            let first = literals.fast[pattern];
            let used = entry_used(first);
            if entry_is_literal(first) && used != 0 && pattern >> used == 0 {
                seen |= self.pair_first(literals, pattern, first);
            }
            pattern += 1;
        }
        self.useful = seen & PAIR_TWO_BIT != 0;
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "the loop keeps `slot` below the pairs' slots, and the remainder keeps the second's \
                  index below the fast table's"
    )]
    fn pair_first(&mut self, literals: &Huffman, pattern: usize, first: u32) -> u32 {
        let used = entry_used(first);
        let single = used | u32::from(entry_byte(first)) << PAIR_FIRST_SHIFT;
        let (mut seen, mut slot, mut at) = (0, pattern, 0);
        // Bound: `slot` steps by the first code's span up to the pairs' slots, so `at` stays
        // below `1 << (PAIR_BITS - used)`.
        while slot < PAIR_SLOTS {
            let second = literals.fast[at % FAST_SLOTS];
            let both = used + entry_used(second);
            let paired = entry_is_literal(second) && entry_used(second) != 0 && both <= PAIR_BITS;
            let pair = (single & !ENTRY_LENGTH_MASK)
                | both
                | PAIR_TWO_BIT
                | u32::from(entry_byte(second)) << PAIR_SECOND_SHIFT;
            let entry = if paired { pair } else { single };
            self.slots[slot] = entry;
            seen |= entry;
            slot += 1 << used;
            at += 1;
        }
        seen
    }

    pub(crate) fn useful(&self) -> bool {
        self.useful
    }

    #[inline]
    #[expect(
        clippy::indexing_slicing,
        reason = "the remainder keeps the slot below the pairs' slots"
    )]
    pub(crate) fn entry(&self, hold: u64) -> u32 {
        self.slots[index(u32::try_from(hold % (1 << PAIR_BITS)).unwrap_or(0))]
    }
}

const fn zero_unused(counts: &mut [u16; LENGTH_COUNTS]) {
    counts[0] = 0;
}

pub(crate) const fn pair_is_miss(entry: u32) -> bool {
    entry & PAIR_MISS != 0
}

pub(crate) const fn pair_count(entry: u32) -> usize {
    if entry & PAIR_TWO_BIT == 0 { 1 } else { 2 }
}

pub(crate) const fn pair_bytes(entry: u32) -> [u8; 2] {
    let [_, first, second, _] = entry.to_le_bytes();
    [first, second]
}

pub(crate) const fn entry_is_literal(entry: u32) -> bool {
    entry & ENTRY_OTHER_BIT == 0
}

pub(crate) const fn entry_is_special(entry: u32) -> bool {
    entry & ENTRY_SPECIAL_BIT != 0
}

pub(crate) const fn entry_ends_block(entry: u32) -> bool {
    (entry >> ENTRY_SYMBOL_SHIFT) & ENTRY_SYMBOL_MASK == END_OF_BLOCK as u32
}

pub(crate) const fn entry_byte(entry: u32) -> u8 {
    entry.to_le_bytes()[1]
}

pub(crate) const fn entry_used(entry: u32) -> u32 {
    entry & ENTRY_LENGTH_MASK
}

pub(crate) const fn entry_extra(entry: u32) -> u32 {
    (entry >> ENTRY_EXTRA_SHIFT) & ENTRY_LENGTH_MASK
}

pub(crate) const fn entry_base(entry: u32) -> u32 {
    (entry >> ENTRY_BASE_SHIFT) & ENTRY_BASE_MASK
}

pub(crate) fn slot(value: u64) -> usize {
    index(u32::try_from(value % (1 << FAST_BITS)).unwrap_or(0))
}

pub(crate) fn index(value: u32) -> usize {
    usize::try_from(value).unwrap_or(usize::MAX)
}

pub(crate) const END_OF_BLOCK: u16 = 256;

#[expect(
    clippy::indexing_slicing,
    reason = "const evaluation checks every index"
)]
const FIELDS: [[u32; SYMBOLS_MAX]; 3] = {
    let mut tables = [[0; SYMBOLS_MAX]; 3];
    let mut at = 0u32;
    // Bound: `at` rises by one each pass up to the symbols' count.
    while (at as usize) < SYMBOLS_MAX {
        let symbol = at << ENTRY_SYMBOL_SHIFT;
        tables[0][at as usize] = symbol;
        tables[1][at as usize] = if at < END_OF_BLOCK as u32 {
            symbol
        } else {
            symbol | ENTRY_OTHER_BIT | ENTRY_SPECIAL_BIT
        };
        tables[2][at as usize] = symbol | ENTRY_OTHER_BIT | ENTRY_SPECIAL_BIT;
        at += 1;
    }
    at = 0;
    // Bound: `at` rises by one each pass up to the length symbols' count.
    while (at as usize) < LENGTH_SYMBOLS {
        tables[1][(LENGTH_SYMBOL_FIRST as u32 + at) as usize] = ENTRY_OTHER_BIT
            | (LENGTH_EXTRA[at as usize] as u32) << ENTRY_EXTRA_SHIFT
            | (LENGTH_BASE[at as usize] as u32) << ENTRY_BASE_SHIFT
            | at << ENTRY_INDEX_SHIFT;
        at += 1;
    }
    at = 0;
    // Bound: `at` rises by one each pass up to the distance symbols' count.
    while (at as usize) < DISTANCE_SYMBOLS {
        tables[2][at as usize] = ENTRY_OTHER_BIT
            | (DISTANCE_EXTRA[at as usize] as u32) << ENTRY_EXTRA_SHIFT
            | (DISTANCE_BASE[at as usize] as u32) << ENTRY_BASE_SHIFT
            | at << ENTRY_INDEX_SHIFT;
        at += 1;
    }
    tables
};

fn fields(alphabet: Alphabet, symbol: u16) -> u32 {
    let Some(table) = FIELDS.get(alphabet as usize) else {
        return WALK_ENTRY;
    };
    match table.get(usize::from(symbol)) {
        Some(&field) => field,
        None => WALK_ENTRY,
    }
}
