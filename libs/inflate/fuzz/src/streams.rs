use std::io::Write;

use flate2::Compression;
use flate2::write::{DeflateEncoder, ZlibEncoder};
use inflate_decoder::Wrapper;

use crate::draws::Draws;

const ORDER: [usize; 19] = [
    16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15,
];
const PLAIN_LENGTHS: [usize; 6] = [0, 1, 300, 5000, 40_000, 70_000];

pub const KINDS: [&str; 8] = [
    "valid",
    "bit-flipped",
    "byte-replaced",
    "truncated",
    "random-after-header",
    "any-zlib-header",
    "random-dynamic-table",
    "raw-input",
];

pub fn plain(draws: &mut Draws) -> Vec<u8> {
    let mut out = Vec::new();
    let length = PLAIN_LENGTHS[draws.below(PLAIN_LENGTHS.len())];
    while out.len() < length {
        match draws.below(4) {
            0 => {
                let count = draws.below(64);
                out.extend(draws.bytes(count));
            }
            1 => {
                let byte = draws.byte();
                out.extend(std::iter::repeat_n(byte, draws.below(600)));
            }
            2 if !out.is_empty() => {
                let from = draws.below(out.len());
                let count = draws.below(300).min(out.len() - from);
                out.extend_from_within(from..from + count);
            }
            _ => out.extend_from_slice(b"r relay AAAA 192.0.2.1 9001 0\ns Fast Guard Running\n"),
        }
    }
    out.truncate(length);
    out
}

pub fn compressed(draws: &mut Draws, wrapper: Wrapper, data: &[u8]) -> Vec<u8> {
    let level = Compression::new(draws.bits(10));
    let first = draws.below(64).min(data.len());
    let last = data.len().saturating_sub(draws.below(64)).max(first);
    match wrapper {
        Wrapper::Zlib => {
            let mut encoder = ZlibEncoder::new(Vec::new(), level);
            write_in_pieces(&mut encoder, data, first, last);
            encoder.finish().expect("finished")
        }
        Wrapper::Gzip => gzip(draws, level, data, first, last),
    }
}

fn write_in_pieces(encoder: &mut impl Write, data: &[u8], first: usize, last: usize) {
    for piece in [&data[..first], &data[first..last], &data[last..]] {
        encoder.write_all(piece).expect("written");
        encoder.flush().expect("flushed");
    }
}

fn gzip(draws: &mut Draws, level: Compression, data: &[u8], first: usize, last: usize) -> Vec<u8> {
    let flags = u8::try_from(draws.below(16)).expect("flags");
    let mut stream = vec![0x1f, 0x8b, 8, flags << 1];
    stream.extend(draws.bytes(6));
    if flags & 2 != 0 {
        let count = draws.below(40);
        let extra = draws.bytes(count);
        stream.extend_from_slice(&u16::try_from(extra.len()).expect("short").to_le_bytes());
        stream.extend(extra);
    }
    for flag in [4, 8] {
        if flags & flag != 0 {
            let count = draws.below(20);
            stream.extend(draws.bytes(count).iter().map(|byte| byte | 1));
            stream.push(0);
        }
    }
    if flags & 1 != 0 {
        let mut crc = flate2::Crc::new();
        crc.update(&stream);
        stream.extend_from_slice(&crc.sum().to_le_bytes()[..2]);
    }
    let mut encoder = DeflateEncoder::new(Vec::new(), level);
    write_in_pieces(&mut encoder, data, first, last);
    stream.extend(encoder.finish().expect("finished"));
    let mut crc = flate2::Crc::new();
    crc.update(data);
    stream.extend_from_slice(&crc.sum().to_le_bytes());
    stream.extend_from_slice(&u32::try_from(data.len()).expect("short").to_le_bytes());
    stream
}

pub fn stream(draws: &mut Draws, wrapper: Wrapper, raw: &[u8]) -> (usize, Vec<u8>) {
    let data = plain(draws);
    let mut stream = compressed(draws, wrapper, &data);
    let header = if wrapper == Wrapper::Zlib { 2 } else { 10 };
    let kind = draws.below(KINDS.len());
    match kind {
        1 => {
            let at = draws.below(stream.len());
            stream[at] ^= 1 << draws.below(8);
        }
        2 => {
            let at = draws.below(stream.len());
            stream[at] = draws.byte();
        }
        3 => stream.truncate(draws.below(stream.len())),
        4 => {
            stream.truncate(header);
            stream[header - 1] &= !0x08;
            let count = draws.below(200);
            stream.extend(draws.bytes(count));
            if stream.len() > header && draws.below(2) == 0 {
                stream[header] = stream[header] & !0b110 | 0b100;
            }
        }
        5 => any_zlib_header(draws, wrapper, &mut stream),
        6 => {
            stream.truncate(header);
            stream.extend(dynamic(draws));
        }
        7 => {
            stream.truncate(if draws.below(2) == 0 { header } else { 0 });
            stream.extend_from_slice(raw);
        }
        _ => {}
    }
    (kind, stream)
}

fn any_zlib_header(draws: &mut Draws, wrapper: Wrapper, stream: &mut [u8]) {
    if wrapper == Wrapper::Gzip {
        stream[draws.below(10)] ^= 1 << draws.below(8);
        return;
    }
    let method = if draws.below(2) == 0 {
        8
    } else {
        draws.byte() & 0xf
    };
    let first = (draws.byte() & 0xf0) | method;
    let high = draws.byte() & 0xe0;
    let check = (31 - (u16::from(first) << 8 | u16::from(high)) % 31) % 31;
    stream[..2].copy_from_slice(&[first, high | u8::try_from(check).expect("five bits")]);
}

#[derive(Default)]
struct Bits {
    bytes: Vec<u8>,
    used: u32,
}

impl Bits {
    fn put(&mut self, value: u32, count: u32) {
        for bit in 0..count {
            if self.used.is_multiple_of(8) {
                self.bytes.push(0);
            }
            let last = self.bytes.len() - 1;
            self.bytes[last] |= u8::from((value >> bit) & 1 != 0) << (self.used % 8);
            self.used += 1;
        }
    }

    fn code(&mut self, code: u32, length: u32) {
        self.put(code.reverse_bits() >> (32 - length), length);
    }
}

fn dynamic(draws: &mut Draws) -> Vec<u8> {
    let mut bits = Bits::default();
    bits.put(0b101, 3);
    let (literals, distances) = (257 + draws.below(30), 1 + draws.below(30));
    bits.put(u32::try_from(literals - 257).expect("five bits"), 5);
    bits.put(u32::try_from(distances - 1).expect("five bits"), 5);
    bits.put(15, 4);
    let mut code_lengths = [4; 19];
    (
        code_lengths[14],
        code_lengths[15],
        code_lengths[17],
        code_lengths[18],
    ) = (0, 0, 5, 5);
    for symbol in ORDER {
        bits.put(code_lengths[symbol], 3);
    }
    let complete = draws.below(2) == 0;
    let mut have = 0;
    while have < literals + distances + draws.below(2) {
        if complete && have < literals {
            let length = match have {
                0..256 => 9,
                256 => 1,
                _ => 0,
            };
            bits.code(length, 4);
            have += 1;
            continue;
        }
        have += dynamic_symbol(draws, &mut bits);
    }
    let count = draws.below(100);
    bits.bytes.extend(draws.bytes(count));
    bits.bytes
}

fn dynamic_symbol(draws: &mut Draws, bits: &mut Bits) -> usize {
    match draws.below(20) {
        0 => {
            bits.code(14, 4);
            bits.put(draws.bits(4), 2);
            3
        }
        1 => {
            bits.code(30, 5);
            bits.put(draws.bits(8), 3);
            3
        }
        2 => {
            bits.code(31, 5);
            bits.put(draws.bits(128), 7);
            11
        }
        _ => {
            let length = if draws.below(3) == 0 {
                draws.bits(14)
            } else {
                8
            };
            bits.code(length, 4);
            1
        }
    }
}
