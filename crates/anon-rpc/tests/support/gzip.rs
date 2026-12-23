use std::ops::Range;

use inflate_decoder::checksums::crc32;

pub const PAYLOAD_BYTES_MAX: u64 = 100_000;
pub const BOMB_BYTES: usize = 2 << 20;
const BASE_BYTES_MAX: u64 = 300;
const FIELD_BYTES_MAX: u64 = 24;
const MEMBERS_MAX: u64 = 3;
const MATCH_BYTES_MIN: usize = 3;
const MATCH_BYTES_MAX: usize = 258;
const WINDOW_BYTES: usize = 32 << 10;
const FTEXT_FHCRC: u8 = 0x02;
const FEXTRA: u8 = 0x04;
const FNAME: u8 = 0x08;
const FCOMMENT: u8 = 0x10;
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Shape {
    Whole,
    Members,
    Truncated,
    Corrupt,
    Bomb,
}

impl Shape {
    pub const ALL: [Shape; 5] = [
        Shape::Whole,
        Shape::Members,
        Shape::Truncated,
        Shape::Corrupt,
        Shape::Bomb,
    ];
}

pub struct Encoded {
    pub payload: Vec<u8>,
    pub wire: Vec<u8>,
    pub cuts: Vec<usize>,
}

pub struct Draws(u64);

impl Draws {
    pub fn new(seed: u64) -> Draws {
        Draws(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1)
    }

    pub fn below(&mut self, bound: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % bound.max(1)
    }

    fn index(&mut self, bound: usize) -> usize {
        usize::try_from(self.below(u64::try_from(bound).expect("a bound"))).expect("an index")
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
    fn put(&mut self, value: u32, bits: u32) {
        self.held |= u64::from(value) << self.count;
        self.count += bits;
        while self.count >= 8 {
            self.out.push(self.held.to_le_bytes()[0]);
            self.held >>= 8;
            self.count -= 8;
        }
    }

    fn code(&mut self, code: u32, bits: u32) {
        self.put(code.reverse_bits() >> (32 - bits), bits);
    }

    fn symbol(&mut self, symbol: usize) {
        let symbol = u32::try_from(symbol).expect("a symbol");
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
            .expect("a length");
        self.symbol(257 + at);
        self.put(
            u32::try_from(length - LENGTH_BASE[at]).expect("extra"),
            LENGTH_EXTRA[at],
        );
        let at = DISTANCE_BASE
            .iter()
            .rposition(|base| *base <= distance)
            .expect("a distance");
        self.code(u32::try_from(at).expect("a code"), 5);
        self.put(
            u32::try_from(distance - DISTANCE_BASE[at]).expect("extra"),
            DISTANCE_EXTRA[at],
        );
    }

    fn finish(mut self) -> Vec<u8> {
        if self.count > 0 {
            self.put(0, 8 - self.count);
        }
        self.out
    }
}

fn run_at(data: &[u8], at: usize, distance: usize) -> usize {
    if at < distance {
        return 0;
    }
    let most = (data.len() - at).min(MATCH_BYTES_MAX);
    (0..most)
        .take_while(|step| data[at + step] == data[at + step - distance])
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
    while at < data.len() {
        let length = run_at(data, at, distance);
        if length >= MATCH_BYTES_MIN {
            bits.matched(length, distance);
            at += length;
        } else {
            bits.symbol(usize::from(data[at]));
            at += 1;
        }
    }
    bits.symbol(256);
    bits.finish()
}

fn field(draws: &mut Draws) -> Vec<u8> {
    let length = 1 + draws.index(usize::try_from(FIELD_BYTES_MAX).expect("small"));
    draws.bytes(length).iter().map(|byte| byte | 1).collect()
}

fn header(draws: &mut Draws, fields: &mut Vec<Range<usize>>) -> Vec<u8> {
    let flags =
        u8::try_from(draws.below(32)).expect("small") & (FTEXT_FHCRC | FEXTRA | FNAME | FCOMMENT);
    let mut out = vec![0x1f, 0x8b, 8, flags];
    out.extend(draws.bytes(6));
    fields.extend([0..3, 3..4, 4..8, 8..9, 9..10]);
    if flags & FEXTRA != 0 {
        let extra_bytes = draws.index(16);
        let extra = draws.bytes(extra_bytes);
        let length = u16::try_from(extra.len()).expect("small").to_le_bytes();
        out.extend(length);
        fields.push(out.len() - 2..out.len());
        out.extend(&extra);
        fields.push(out.len() - extra.len()..out.len());
    }
    for flag in [FNAME, FCOMMENT] {
        if flags & flag != 0 {
            let start = out.len();
            out.extend(field(draws));
            out.push(0);
            fields.push(start..out.len());
        }
    }
    if flags & FTEXT_FHCRC != 0 {
        let check = crc32(0, &out).to_le_bytes();
        out.extend(&check[..2]);
        fields.push(out.len() - 2..out.len());
    }
    out
}

fn member(
    draws: &mut Draws,
    payload: &[u8],
    distance: usize,
    cuts: &mut Vec<usize>,
    at: usize,
) -> Vec<u8> {
    let mut fields = Vec::new();
    let mut out = header(draws, &mut fields);
    for range in fields.iter().filter(|range| !range.is_empty()) {
        cuts.push(at + range.start + draws.index(range.len()));
    }
    out.extend(deflate_fixed(payload, distance));
    out.extend(crc32(0, payload).to_le_bytes());
    out.extend(u32::try_from(payload.len()).expect("small").to_le_bytes());
    cuts.push(at + out.len() - 1 - draws.index(8));
    out
}

fn payload(draws: &mut Draws) -> (Vec<u8>, usize) {
    let base_bytes = 1 + draws.index(usize::try_from(BASE_BYTES_MAX).expect("small"));
    let base = draws.bytes(base_bytes);
    let length = usize::try_from(draws.below(PAYLOAD_BYTES_MAX)).expect("small");
    let payload = base.iter().copied().cycle().take(length).collect();
    let far = WINDOW_BYTES / base.len() * base.len();
    let distance = [base.len(), far][draws.index(2)];
    (payload, distance)
}

pub fn encoded(shape: Shape, seed: u64) -> Encoded {
    let mut draws = Draws::new(seed);
    let members = match shape {
        Shape::Members => 2 + draws.below(MEMBERS_MAX - 1),
        _ => 1,
    };
    let (mut all, mut wire, mut cuts) = (Vec::new(), Vec::new(), Vec::new());
    let mut last = 0;
    for _ in 0..members {
        let (payload, distance) = match shape {
            Shape::Bomb => (vec![0; BOMB_BYTES], 1),
            _ => payload(&mut draws),
        };
        last = wire.len();
        let at = wire.len();
        wire.extend(member(&mut draws, &payload, distance, &mut cuts, at));
        all.extend(payload);
    }
    match shape {
        Shape::Truncated => wire.truncate(last + 1 + draws.index(wire.len() - last - 1)),
        Shape::Corrupt => {
            let at = wire.len() - 8 + draws.index(4);
            wire[at] ^= 1 << draws.below(8);
        }
        Shape::Whole | Shape::Members | Shape::Bomb => {}
    }
    cuts.retain(|cut| *cut > 0 && *cut < wire.len());
    cuts.sort_unstable();
    cuts.dedup();
    Encoded {
        payload: all,
        wire,
        cuts,
    }
}
