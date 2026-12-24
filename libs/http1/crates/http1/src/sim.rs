use core::ops::Range;

use inflate_decoder::WINDOW_BYTES;
use inflate_decoder::checksums::crc32;

pub const PAYLOAD_BYTES_MAX: u64 = 100_000;
pub const BOMB_BYTES: usize = 2 << 20;
const BASE_BYTES_MAX: u64 = 300;
const FIELD_BYTES_MAX: u64 = 24;
const EXTRA_BYTES_MAX: u64 = 16;
const MEMBERS_EXTRA_MAX: u64 = 2;
const MATCH_BYTES_MIN: usize = 3;
const MATCH_BYTES_MAX: usize = 258;
const TRAILER_BYTES: usize = 8;
const STORED_BLOCK_BYTES_MAX: usize = 0xffff;
const STORED_HEADER: [u8; 10] = [0x1f, 0x8b, 8, 0, 0, 0, 0, 0, 0, 0xff];
const FHCRC: u8 = 0x02;
const FEXTRA: u8 = 0x04;
const FNAME: u8 = 0x08;
const FCOMMENT: u8 = 0x10;
const FIXED_FIELDS: [Range<usize>; 5] = [0..3, 3..4, 4..8, 8..9, 9..10];
const LENGTH_BASE: [usize; 29] = [
    3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131,
    163, 195, 227, 258,
];
const LENGTH_EXTRA: [u32; 29] = [
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0,
];
const DISTANCE_BASE: [usize; 30] = [
    1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537,
    2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577,
];
const DISTANCE_EXTRA: [u32; 30] = [
    0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13,
    13,
];

const _: () = assert!(DISTANCE_BASE[29] + (1 << DISTANCE_EXTRA[29]) - 1 == WINDOW_BYTES);
const _: () = assert!(LENGTH_BASE[28] == MATCH_BYTES_MAX);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GzipShape {
    Whole,
    Members,
    Truncated,
    Corrupt,
    Bomb,
}

impl GzipShape {
    pub const ALL: [GzipShape; 5] = [
        GzipShape::Whole,
        GzipShape::Members,
        GzipShape::Truncated,
        GzipShape::Corrupt,
        GzipShape::Bomb,
    ];
}

pub struct GzipPeer {
    pub payload: Vec<u8>,
    pub wire: Vec<u8>,
    pub cuts: Vec<usize>,
}

struct Draws(u64);

impl Draws {
    fn below(&mut self, bound: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % bound.max(1)
    }

    fn index(&mut self, bound: usize) -> usize {
        let bound = u64::try_from(bound).unwrap_or(u64::MAX);
        usize::try_from(self.below(bound)).unwrap_or(0)
    }

    fn bytes(&mut self, count: usize) -> Vec<u8> {
        (0..count)
            .map(|_| self.below(256).to_le_bytes()[0])
            .collect()
    }
}

struct Bits {
    out: Vec<u8>,
    held: u64,
    count: u32,
}

impl Bits {
    fn put(&mut self, value: usize, bits: u32) {
        assert!(bits <= 16, "a field is at most 16 bits");
        self.held |= u64::try_from(value).unwrap_or(0) << self.count;
        self.count += bits;
        // Bound: each pass writes a byte and drops 8 of at most 23 held bits.
        while self.count >= 8 {
            self.out.push(self.held.to_le_bytes()[0]);
            self.held >>= 8;
            self.count -= 8;
        }
    }

    fn code(&mut self, code: u32, bits: u32) {
        let reversed = code.reverse_bits() >> (u32::BITS - bits);
        self.put(usize::try_from(reversed).unwrap_or(0), bits);
    }

    fn symbol(&mut self, symbol: u32) {
        match symbol {
            0..=143 => self.code(0x30 + symbol, 8),
            144..=255 => self.code(0x190 + symbol - 144, 9),
            256..=279 => self.code(symbol - 256, 7),
            _ => self.code(0xc0 + symbol - 280, 8),
        }
    }

    fn matched(&mut self, length: usize, distance: usize) {
        let at = LENGTH_BASE
            .iter()
            .rposition(|base| *base <= length)
            .unwrap_or(0);
        let (base, extra) = (LENGTH_BASE.get(at), LENGTH_EXTRA.get(at));
        self.symbol(257 + u32::try_from(at).unwrap_or(0));
        self.put(length - base.unwrap_or(&length), *extra.unwrap_or(&0));
        let at = DISTANCE_BASE
            .iter()
            .rposition(|base| *base <= distance)
            .unwrap_or(0);
        let (base, extra) = (DISTANCE_BASE.get(at), DISTANCE_EXTRA.get(at));
        self.code(u32::try_from(at).unwrap_or(0), 5);
        self.put(distance - base.unwrap_or(&distance), *extra.unwrap_or(&0));
    }

    fn finish(mut self) -> Vec<u8> {
        if self.count > 0 {
            self.put(0, 8 - self.count);
        }
        self.out
    }
}

fn run_at(data: &[u8], at: usize, distance: usize) -> usize {
    let (Some(ahead), Some(behind)) = (data.get(at..), at.checked_sub(distance)) else {
        return 0;
    };
    let behind = data.get(behind..).unwrap_or_default();
    ahead
        .iter()
        .zip(behind)
        .take(MATCH_BYTES_MAX)
        .take_while(|(ahead, behind)| ahead == behind)
        .count()
}

fn deflate_fixed(data: &[u8], distance: usize) -> Vec<u8> {
    let mut bits = Bits {
        out: Vec::new(),
        held: 0,
        count: 0,
    };
    bits.put(1, 1);
    bits.put(1, 2);
    let mut at = 0;
    // Bound: each pass moves `at` on by one byte or by a match of at least three.
    while let Some(&byte) = data.get(at) {
        let length = run_at(data, at, distance);
        if length >= MATCH_BYTES_MIN {
            bits.matched(length, distance);
            at += length;
        } else {
            bits.symbol(u32::from(byte));
            at += 1;
        }
    }
    bits.symbol(256);
    bits.finish()
}

fn field(draws: &mut Draws) -> Vec<u8> {
    let length = 1 + draws.index(usize::try_from(FIELD_BYTES_MAX).unwrap_or(1));
    let mut bytes: Vec<u8> = draws.bytes(length).iter().map(|byte| byte | 1).collect();
    bytes.push(0);
    bytes
}

fn header(draws: &mut Draws, fields: &mut Vec<Range<usize>>) -> Vec<u8> {
    let flags = draws.below(256).to_le_bytes()[0] & (FHCRC | FEXTRA | FNAME | FCOMMENT);
    let mut out = vec![0x1f, 0x8b, 8, flags];
    out.extend(draws.bytes(6));
    fields.extend(FIXED_FIELDS);
    if flags & FEXTRA != 0 {
        let extra_bytes = draws.index(usize::try_from(EXTRA_BYTES_MAX).unwrap_or(0));
        out.extend(u16::try_from(extra_bytes).unwrap_or(0).to_le_bytes());
        fields.push(out.len() - 2..out.len());
        out.extend(draws.bytes(extra_bytes));
        fields.push(out.len() - extra_bytes..out.len());
    }
    for flag in [FNAME, FCOMMENT] {
        if flags & flag != 0 {
            let start = out.len();
            out.extend(field(draws));
            fields.push(start..out.len());
        }
    }
    if flags & FHCRC != 0 {
        let check = crc32(0, &out).to_le_bytes();
        out.extend(check.get(..2).unwrap_or_default());
        fields.push(out.len() - 2..out.len());
    }
    out
}

fn member(draws: &mut Draws, payload: &[u8], distance: usize, cuts: &mut Vec<usize>) -> Vec<u8> {
    let at = cuts.last().copied().unwrap_or(0);
    let mut fields = Vec::new();
    let mut out = header(draws, &mut fields);
    for range in fields.iter().filter(|range| !range.is_empty()) {
        cuts.push(at + range.start + draws.index(range.len()));
    }
    out.extend(deflate_fixed(payload, distance));
    out.extend(crc32(0, payload).to_le_bytes());
    out.extend(u32::try_from(payload.len()).unwrap_or(0).to_le_bytes());
    cuts.push(at + out.len() - 1 - draws.index(TRAILER_BYTES));
    out
}

fn payload(draws: &mut Draws, shape: GzipShape) -> (Vec<u8>, usize) {
    if shape == GzipShape::Bomb {
        return (vec![0; BOMB_BYTES], 1);
    }
    let base_bytes = 1 + draws.index(usize::try_from(BASE_BYTES_MAX).unwrap_or(1));
    let base = draws.bytes(base_bytes);
    let length = usize::try_from(draws.below(PAYLOAD_BYTES_MAX)).unwrap_or(0);
    let payload = base.iter().copied().cycle().take(length).collect();
    let far = WINDOW_BYTES / base_bytes * base_bytes;
    let distance = if draws.below(2) == 0 { base_bytes } else { far };
    (payload, distance)
}

fn spoil(draws: &mut Draws, shape: GzipShape, wire: &mut Vec<u8>, last: usize) {
    match shape {
        GzipShape::Truncated => {
            let kept = last + 1 + draws.index(wire.len() - last - 1);
            wire.truncate(kept);
        }
        GzipShape::Corrupt => {
            let at = wire.len() - TRAILER_BYTES + draws.index(TRAILER_BYTES / 2);
            let bit = 1 << draws.below(8);
            if let Some(byte) = wire.get_mut(at) {
                *byte ^= bit;
            }
        }
        GzipShape::Whole | GzipShape::Members | GzipShape::Bomb => {}
    }
}

pub fn gzip_peer(shape: GzipShape, seed: u64) -> GzipPeer {
    let mut draws = Draws(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let members = match shape {
        GzipShape::Members => 2 + draws.below(MEMBERS_EXTRA_MAX),
        _ => 1,
    };
    let (mut payload_all, mut wire, mut cuts, mut last) = (Vec::new(), Vec::new(), Vec::new(), 0);
    for _ in 0..members {
        let (payload, distance) = payload(&mut draws, shape);
        last = wire.len();
        cuts.push(last);
        wire.extend(member(&mut draws, &payload, distance, &mut cuts));
        payload_all.extend(payload);
    }
    spoil(&mut draws, shape, &mut wire, last);
    cuts.retain(|cut| *cut > 0 && *cut < wire.len());
    cuts.sort_unstable();
    cuts.dedup();
    GzipPeer {
        payload: payload_all,
        wire,
        cuts,
    }
}

pub fn stored_gzip(payload: &[u8]) -> Vec<u8> {
    let mut out = STORED_HEADER.to_vec();
    let count = payload.len().div_ceil(STORED_BLOCK_BYTES_MAX).max(1);
    let empty = payload.is_empty().then_some(&[][..]);
    // Bound: one pass per block of at most 65,535 bytes, and one for an empty payload.
    for (at, block) in payload
        .chunks(STORED_BLOCK_BYTES_MAX)
        .chain(empty)
        .enumerate()
    {
        let length = u16::try_from(block.len()).unwrap_or(u16::MAX);
        out.push(u8::from(at + 1 == count));
        out.extend(length.to_le_bytes());
        out.extend((!length).to_le_bytes());
        out.extend_from_slice(block);
    }
    out.extend(crc32(0, payload).to_le_bytes());
    out.extend(u32::try_from(payload.len()).unwrap_or(0).to_le_bytes());
    out
}

pub fn fixed_gzip(payload: &[u8], distance: usize) -> Vec<u8> {
    assert!(
        (1..=WINDOW_BYTES).contains(&distance),
        "a match distance is within the window"
    );
    let mut out = STORED_HEADER.to_vec();
    out.extend(deflate_fixed(payload, distance));
    out.extend(crc32(0, payload).to_le_bytes());
    out.extend(u32::try_from(payload.len()).unwrap_or(0).to_le_bytes());
    out
}
