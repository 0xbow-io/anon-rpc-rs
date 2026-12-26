pub(crate) const POLYNOMIAL: u32 = 0xedb8_8320;
const SLICES: usize = 8;
const LANES: usize = 3;
const WIDE_LANES: usize = 7;
const WIDE_LANE_WORDS: usize = lanes::WIDE_LANE_BYTES / SLICES;
const _: () = assert!(lanes::WIDE_LANE_BYTES.is_multiple_of(SLICES));
const _: () = assert!(WIDE_LANES * lanes::WIDE_LANE_BYTES > LANES * lanes::LANE_BYTES);
const _: () = assert!(lanes::LANE_BYTES.is_multiple_of(SLICES));
const _: () = assert!(SLICES == u64::BITS as usize / 8);

#[expect(
    clippy::indexing_slicing,
    reason = "const evaluation checks every index"
)]
const TABLES: [[u32; 256]; SLICES] = {
    let mut tables = [[0; 256]; SLICES];
    let mut index = 0u32;
    // Bound: `index` rises by one each pass up to 256.
    while index < 256 {
        let mut value = index;
        let mut bit = 0;
        // Bound: `bit` rises by one each pass up to 8.
        while bit < 8 {
            value = if value & 1 == 0 {
                value >> 1
            } else {
                value >> 1 ^ POLYNOMIAL
            };
            bit += 1;
        }
        tables[0][index as usize] = value;
        index += 1;
    }
    let mut table = 1;
    // Bound: `table` rises by one each pass up to the slices.
    while table < SLICES {
        let mut index = 0;
        // Bound: `index` rises by one each pass up to 256.
        while index < 256 {
            let previous = tables[table - 1][index];
            tables[table][index] = previous >> 8 ^ tables[0][(previous & 0xff) as usize];
            index += 1;
        }
        table += 1;
    }
    tables
};

pub(crate) fn crc32(check: u32, bytes: &[u8]) -> u32 {
    let mut crc = !check;
    if !crate::arch::crc32(&mut crc, bytes) {
        crc = portable(crc, bytes);
    }
    !crc
}

#[expect(
    clippy::indexing_slicing,
    reason = "each index stays below the length of the chunks it reads, as the loop tests"
)]
#[expect(
    clippy::needless_range_loop,
    reason = "an index loop over the words costs fewer instructions than the iterator here"
)]
pub(crate) fn portable(crc: u32, bytes: &[u8]) -> u32 {
    let (blocks, rest) = bytes.as_chunks::<{ WIDE_LANES * lanes::WIDE_LANE_BYTES }>();
    let mut crc = crc;
    let mut at = 0;
    // Bound: `at` rises by one each pass up to the wide blocks' count.
    while at < blocks.len() {
        crc = wide_block(crc, &blocks[at]);
        at += 1;
    }
    let (blocks, rest) = rest.as_chunks::<{ LANES * lanes::LANE_BYTES }>();
    at = 0;
    // Bound: `at` rises by one each pass up to the blocks' count.
    while at < blocks.len() {
        crc = block(crc, &blocks[at]);
        at += 1;
    }
    let (words, rest) = rest.as_chunks::<SLICES>();
    // Bound: the range ends at the words' count.
    for at in 0..words.len() {
        crc = word(crc, words[at]);
    }
    at = 0;
    // Bound: `at` rises by one each pass up to the bytes left.
    while at < rest.len() {
        crc = table(0, crc.to_le_bytes()[0] ^ rest[at]) ^ crc >> 8;
        at += 1;
    }
    crc
}

fn block(crc: u32, block: &[u8; LANES * lanes::LANE_BYTES]) -> u32 {
    block_words(crc, block.as_chunks::<SLICES>().0)
}

#[expect(
    clippy::indexing_slicing,
    reason = "`at` stays below a lane's words, so each index stays below the block's words"
)]
fn block_words(crc: u32, words: &[[u8; SLICES]]) -> u32 {
    const LANE_WORDS: usize = lanes::LANE_BYTES / SLICES;
    assert!(
        words.len() == LANES * LANE_WORDS,
        "a block holds three lanes of words"
    );
    let (mut crc, mut one, mut two) = (crc, 0, 0);
    let mut at = 0;
    // Bound: `at` rises by one each pass up to a lane's words.
    while at < LANE_WORDS {
        crc = word(crc, words[at]);
        one = word(one, words[LANE_WORDS + at]);
        two = word(two, words[2 * LANE_WORDS + at]);
        at += 1;
    }
    crc = lanes::skip_lane(crc) ^ one;
    lanes::skip_lane(crc) ^ two
}

fn wide_block(crc: u32, block: &[u8; WIDE_LANES * lanes::WIDE_LANE_BYTES]) -> u32 {
    wide_words(crc, block.as_chunks::<SLICES>().0)
}

#[expect(
    clippy::indexing_slicing,
    reason = "`lane` stays below the lanes and `at` below a lane's words, so each index stays \
              below the block's words"
)]
fn wide_words(crc: u32, words: &[[u8; SLICES]]) -> u32 {
    assert!(
        words.len() == WIDE_LANES * WIDE_LANE_WORDS,
        "a wide block holds seven lanes of words"
    );
    let mut crcs = [0; WIDE_LANES];
    crcs[0] = crc;
    let mut at = 0;
    // Bound: `at` rises by one each pass up to a lane's words.
    while at < WIDE_LANE_WORDS {
        let mut lane = 0;
        // Bound: `lane` rises by one each pass up to the lanes.
        while lane < WIDE_LANES {
            crcs[lane] = word(crcs[lane], words[lane * WIDE_LANE_WORDS + at]);
            lane += 1;
        }
        at += 1;
    }
    let mut crc = crcs[0];
    let mut lane = 1;
    // Bound: `lane` rises by one each pass up to the lanes.
    while lane < WIDE_LANES {
        crc = lanes::skip_wide_lane(crc) ^ crcs[lane];
        lane += 1;
    }
    crc
}

fn word(crc: u32, bytes: [u8; SLICES]) -> u32 {
    let [b0, b1, b2, b3, b4, b5, b6, b7] = bytes;
    let [l0, l1, l2, l3] = (u32::from_le_bytes([b0, b1, b2, b3]) ^ crc).to_le_bytes();
    table(7, l0)
        ^ table(6, l1)
        ^ table(5, l2)
        ^ table(4, l3)
        ^ table(3, b4)
        ^ table(2, b5)
        ^ table(1, b6)
        ^ table(0, b7)
}

#[expect(
    clippy::indexing_slicing,
    reason = "a byte indexes a table of 256 entries, and callers pass table indexes below 8"
)]
fn table(table: usize, byte: u8) -> u32 {
    TABLES[table][usize::from(byte)]
}

pub(crate) mod lanes {
    use super::POLYNOMIAL;

    pub(crate) const LANE_BYTES: usize = 512;
    pub(crate) const WIDE_LANE_BYTES: usize = 1024;
    const SKIP_TABLES: [[u32; 256]; 4] = skip_tables(LANE_BYTES);
    const SKIP_WIDE_TABLES: [[u32; 256]; 4] = skip_tables(WIDE_LANE_BYTES);

    pub(crate) fn skip_lane(crc: u32) -> u32 {
        skip(&SKIP_TABLES, crc)
    }

    pub(crate) fn skip_wide_lane(crc: u32) -> u32 {
        skip(&SKIP_WIDE_TABLES, crc)
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "a byte indexes a table of 256 entries"
    )]
    fn skip(tables: &[[u32; 256]; 4], crc: u32) -> u32 {
        let [a, b, c, d] = crc.to_le_bytes();
        tables[0][usize::from(a)]
            ^ tables[1][usize::from(b)]
            ^ tables[2][usize::from(c)]
            ^ tables[3][usize::from(d)]
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "const evaluation checks every index"
    )]
    const fn skip_tables(lane_bytes: usize) -> [[u32; 256]; 4] {
        let shift = power(8 * lane_bytes);
        let mut tables = [[0; 256]; 4];
        let mut table = 0;
        // Bound: `table` rises by one each pass up to 4.
        while table < 4 {
            let mut value = 0u32;
            // Bound: `value` rises by one each pass up to 256.
            while value < 256 {
                tables[table][value as usize] = multiply(value << (8 * table), shift);
                value += 1;
            }
            table += 1;
        }
        tables
    }

    const fn multiply(a: u32, mut b: u32) -> u32 {
        let mut product = 0;
        let mut bit = 0;
        // Bound: `bit` rises by one each pass up to 32.
        while bit < 32 {
            if a >> (31 - bit) & 1 != 0 {
                product ^= b;
            }
            b = if b & 1 == 0 {
                b >> 1
            } else {
                b >> 1 ^ POLYNOMIAL
            };
            bit += 1;
        }
        product
    }

    const fn power(mut exponent: usize) -> u32 {
        let (mut result, mut square) = (1 << 31, 1 << 30);
        // Bound: each pass halves `exponent`, a `usize`, until it is 0.
        while exponent != 0 {
            if exponent & 1 != 0 {
                result = multiply(result, square);
            }
            square = multiply(square, square);
            exponent >>= 1;
        }
        result
    }
}
