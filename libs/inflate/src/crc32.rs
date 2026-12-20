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

pub(crate) fn portable(crc: u32, bytes: &[u8]) -> u32 {
    let (blocks, rest) = bytes.as_chunks::<{ WIDE_LANES * lanes::WIDE_LANE_BYTES }>();
    let mut crc = blocks.iter().fold(crc, wide_block);
    let (blocks, rest) = rest.as_chunks::<{ LANES * lanes::LANE_BYTES }>();
    for block in blocks {
        let (first, others) = block.split_at(lanes::LANE_BYTES);
        let (second, third) = others.split_at(lanes::LANE_BYTES);
        let (mut one, mut two) = (0, 0);
        let words = first.as_chunks::<SLICES>().0.iter();
        let words = words
            .zip(second.as_chunks::<SLICES>().0)
            .zip(third.as_chunks::<SLICES>().0);
        for ((a, b), c) in words {
            crc = word(crc, *a);
            one = word(one, *b);
            two = word(two, *c);
        }
        crc = lanes::skip_lane(crc) ^ one;
        crc = lanes::skip_lane(crc) ^ two;
    }
    let (words, rest) = rest.as_chunks::<SLICES>();
    for &bytes in words {
        crc = word(crc, bytes);
    }
    for &byte in rest {
        crc = table(0, crc.to_le_bytes()[0] ^ byte) ^ crc >> 8;
    }
    crc
}

#[expect(
    clippy::indexing_slicing,
    reason = "`lane` stays below the lanes and `at` below a lane's words, so each index stays \
              below the block's words"
)]
fn wide_block(crc: u32, block: &[u8; WIDE_LANES * lanes::WIDE_LANE_BYTES]) -> u32 {
    let words = block.as_chunks::<SLICES>().0;
    let mut crcs = [0; WIDE_LANES];
    crcs[0] = crc;
    for at in 0..WIDE_LANE_WORDS {
        for (lane, crc) in crcs.iter_mut().enumerate() {
            *crc = word(*crc, words[lane * WIDE_LANE_WORDS + at]);
        }
    }
    crcs[1..]
        .iter()
        .fold(crcs[0], |crc, &lane| lanes::skip_wide_lane(crc) ^ lane)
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
        let table = |table: usize, byte: u8| tables[table][usize::from(byte)];
        table(0, a) ^ table(1, b) ^ table(2, c) ^ table(3, d)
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
