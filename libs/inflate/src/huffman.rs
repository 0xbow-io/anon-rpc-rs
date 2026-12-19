use crate::Error;

pub(crate) const FAST_BITS: u32 = 9;
pub(crate) const CODE_BITS_MAX: u32 = 15;
pub(crate) const SYMBOLS_MAX: usize = 288;
pub(crate) const LENGTH_SYMBOLS: usize = 29;
pub(crate) const DISTANCE_SYMBOLS: usize = 30;
const FAST_SLOTS: usize = 1 << FAST_BITS;
const LENGTH_COUNTS: usize = CODE_BITS_MAX as usize + 1;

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
const ENTRY_SYMBOL_SHIFT: u32 = 4;
const ENTRY_SYMBOL_MASK: u32 = 0x1ff;
const ENTRY_EXTRA_SHIFT: u32 = 13;
const ENTRY_BASE_SHIFT: u32 = 17;
const _: () = assert!(CODE_BITS_MAX <= ENTRY_LENGTH_MASK);
const _: () = assert!(SYMBOLS_MAX <= ENTRY_SYMBOL_MASK as usize + 1);
const _: () = assert!(ENTRY_SYMBOL_SHIFT + 9 == ENTRY_EXTRA_SHIFT);
const _: () = assert!(ENTRY_EXTRA_SHIFT + 4 == ENTRY_BASE_SHIFT);
const _: () = assert!((DISTANCE_BASE[DISTANCE_SYMBOLS - 1] as u32) < 1 << (32 - ENTRY_BASE_SHIFT));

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

pub(crate) struct Huffman {
    fast: [u32; FAST_SLOTS],
    mask: u64,
    counts: [u16; LENGTH_COUNTS],
    symbols: [u16; SYMBOLS_MAX],
    longest: u32,
    alphabet: Alphabet,
}

impl Huffman {
    pub(crate) const EMPTY: Huffman = Huffman {
        fast: [0; FAST_SLOTS],
        mask: 0,
        counts: [0; LENGTH_COUNTS],
        symbols: [0; SYMBOLS_MAX],
        longest: 0,
        alphabet: Alphabet::CodeLengths,
    };

    pub(crate) fn mask(&self) -> u64 {
        self.mask
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "a code length is below 16 and the mask below the fast table's slots"
    )]
    pub(crate) fn build(&mut self, lengths: &[u8], alphabet: Alphabet) -> bool {
        assert!(lengths.len() <= SYMBOLS_MAX, "an alphabet fits the symbols");
        self.alphabet = alphabet;
        self.counts = [0; LENGTH_COUNTS];
        for &length in lengths {
            assert!(
                u32::from(length) <= CODE_BITS_MAX,
                "a code length fits 15 bits"
            );
            self.counts[usize::from(length)] += 1;
        }
        self.counts[0] = 0;
        let longest = (1..=CODE_BITS_MAX)
            .rev()
            .find(|&length| self.counts[index(length)] != 0);
        self.longest = longest.unwrap_or(0);
        self.mask = (1 << self.longest.min(FAST_BITS)) - 1;
        self.fast[..=slot(self.mask)].fill(0);
        let Some(longest) = longest else {
            return true;
        };
        let mut left = 1i32;
        for count in &self.counts[1..] {
            left = (left << 1) - i32::from(*count);
            if left < 0 {
                return false;
            }
        }
        if left > 0 && (alphabet == Alphabet::CodeLengths || longest != 1) {
            return false;
        }
        self.place(lengths);
        true
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "offsets stay below the symbols the counts hold, and patterns below the mask"
    )]
    fn place(&mut self, lengths: &[u8]) {
        let mut offsets = [0u16; LENGTH_COUNTS];
        for length in 1..LENGTH_COUNTS - 1 {
            offsets[length + 1] = offsets[length] + self.counts[length];
        }
        let mut next = [0u32; LENGTH_COUNTS];
        let mut code = 0;
        for (first, count) in next[1..].iter_mut().zip(self.counts) {
            code = (code + u32::from(count)) << 1;
            *first = code;
        }
        for (symbol, &length) in (0u16..).zip(lengths) {
            let (at, bits) = (usize::from(length), u32::from(length));
            if length == 0 {
                continue;
            }
            self.symbols[usize::from(offsets[at])] = symbol;
            offsets[at] += 1;
            let reversed = next[at].reverse_bits() >> (32 - bits);
            next[at] += 1;
            if bits <= FAST_BITS {
                let entry = bits
                    | u32::from(symbol) << ENTRY_SYMBOL_SHIFT
                    | extra_and_base(self.alphabet, symbol);
                let mut pattern = index(reversed);
                // Bound: the pattern steps by a code's span up to the fast table's last slot.
                while pattern <= slot(self.mask) {
                    self.fast[pattern] = entry;
                    pattern += 1 << at;
                }
            }
        }
    }

    #[inline]
    #[expect(clippy::indexing_slicing, reason = "the mask keeps the slot below 512")]
    pub(crate) fn decode(&self, hold: u64, bits: u32) -> Decoded {
        let entry = self.fast[slot(hold & self.mask)];
        let length = entry & ENTRY_LENGTH_MASK;
        let symbol = entry_symbol(entry);
        match length {
            0 => self.walk(hold, bits),
            _ if length <= bits => Decoded::Symbol(symbol, length),
            _ => Decoded::More,
        }
    }

    #[inline]
    #[expect(clippy::indexing_slicing, reason = "the mask keeps the slot below 512")]
    pub(crate) fn fast_entry(&self, hold: u64) -> u32 {
        self.fast[slot(hold & self.mask)]
    }

    #[inline]
    pub(crate) fn entry(&self, hold: u64) -> Result<u32, Error> {
        let entry = self.fast_entry(hold);
        if entry & ENTRY_LENGTH_MASK != 0 {
            return Ok(entry);
        }
        match self.walk(hold, CODE_BITS_MAX) {
            Decoded::Symbol(symbol, used) => Ok(used
                | u32::from(symbol) << ENTRY_SYMBOL_SHIFT
                | extra_and_base(self.alphabet, symbol)),
            _ if self.alphabet == Alphabet::Distances => Err(Error::DistanceCode),
            _ => Err(Error::LiteralLengthCode),
        }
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

pub(crate) const fn entry_used(entry: u32) -> u32 {
    entry & ENTRY_LENGTH_MASK
}

pub(crate) const fn entry_symbol(entry: u32) -> u16 {
    ((entry >> ENTRY_SYMBOL_SHIFT) & ENTRY_SYMBOL_MASK) as u16
}

pub(crate) const fn entry_extra(entry: u32) -> u32 {
    (entry >> ENTRY_EXTRA_SHIFT) & ENTRY_LENGTH_MASK
}

pub(crate) const fn entry_base(entry: u32) -> u32 {
    entry >> ENTRY_BASE_SHIFT
}

pub(crate) fn slot(value: u64) -> usize {
    index(u32::try_from(value % (1 << FAST_BITS)).unwrap_or(0))
}

pub(crate) fn index(value: u32) -> usize {
    usize::try_from(value).unwrap_or(usize::MAX)
}

#[expect(
    clippy::indexing_slicing,
    reason = "const evaluation checks every index"
)]
const EXTRA_AND_BASE: [[u32; SYMBOLS_MAX]; 3] = {
    let mut tables = [[0; SYMBOLS_MAX]; 3];
    let mut at = 0;
    while at < LENGTH_SYMBOLS {
        tables[1][257 + at] = (LENGTH_EXTRA[at] as u32) << ENTRY_EXTRA_SHIFT
            | (LENGTH_BASE[at] as u32) << ENTRY_BASE_SHIFT;
        at += 1;
    }
    at = 0;
    while at < DISTANCE_SYMBOLS {
        tables[2][at] = (DISTANCE_EXTRA[at] as u32) << ENTRY_EXTRA_SHIFT
            | (DISTANCE_BASE[at] as u32) << ENTRY_BASE_SHIFT;
        at += 1;
    }
    tables
};

fn extra_and_base(alphabet: Alphabet, symbol: u16) -> u32 {
    EXTRA_AND_BASE
        .get(alphabet as usize)
        .and_then(|table| table.get(usize::from(symbol)))
        .copied()
        .unwrap_or(0)
}
