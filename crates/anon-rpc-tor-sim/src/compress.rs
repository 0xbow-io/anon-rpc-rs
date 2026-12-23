const STORED_LEN_MAX: usize = 65_535;
const ZSTD_BLOCK_LEN_MAX: usize = 128 * 1_024;
const ZSTD_MAGIC: u32 = 0xFD2F_B528;
const ZSTD_SKIPPABLE_MAGIC: u32 = 0x184D_2A57;
const ZSTD_SKIPPED: &[u8] = b"skippable";
const FRAMES_MAX: usize = 64;
const EMPTY_MEMBERS: usize = FRAMES_MAX - 1;
const ZSTD_WINDOW_8_MIB: u8 = 13 << 3;
const ADLER_MOD: u32 = 65_521;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Encoding {
    Identity,
    Deflate,
    Zstd { content_size: bool },
}

impl Encoding {
    pub fn header(self) -> Option<&'static str> {
        match self {
            Self::Identity => None,
            Self::Deflate => Some("deflate"),
            Self::Zstd { .. } => Some("x-zstd"),
        }
    }
}

fn adler32(data: &[u8]) -> u32 {
    let (mut a, mut b) = (1u32, 0u32);
    for &byte in data {
        a = (a + u32::from(byte)) % ADLER_MOD;
        b = (b + a) % ADLER_MOD;
    }
    (b << 16) | a
}

pub fn zlib_stored(data: &[u8]) -> Vec<u8> {
    let mut out = vec![0x78, 0x01];
    let mut chunks = data.chunks(STORED_LEN_MAX).peekable();
    if chunks.peek().is_none() {
        out.extend_from_slice(&[1, 0, 0, 0xff, 0xff]);
    }
    // Bound: one pass per stored block of the finite input.
    while let Some(chunk) = chunks.next() {
        out.push(u8::from(chunks.peek().is_none()));
        let len = u16::try_from(chunk.len()).expect("a stored block fits u16");
        out.extend_from_slice(&len.to_le_bytes());
        out.extend_from_slice(&(!len).to_le_bytes());
        out.extend_from_slice(chunk);
    }
    out.extend_from_slice(&adler32(data).to_be_bytes());
    out
}

pub fn zlib_members(data: &[u8]) -> Vec<u8> {
    let mut out = zlib_stored(data);
    for _ in 0..EMPTY_MEMBERS {
        out.extend_from_slice(&zlib_stored(&[]));
    }
    out
}

pub fn zstd_frames(data: &[u8]) -> Vec<u8> {
    let (first, second) = data.split_at(data.len() / 2);
    let mut out = zstd_raw(first, false);
    let skipped = u32::try_from(ZSTD_SKIPPED.len()).expect("short");
    for _ in 2..FRAMES_MAX {
        out.extend_from_slice(&ZSTD_SKIPPABLE_MAGIC.to_le_bytes());
        out.extend_from_slice(&skipped.to_le_bytes());
        out.extend_from_slice(ZSTD_SKIPPED);
    }
    out.extend_from_slice(&zstd_raw(second, false));
    out
}

pub fn zstd_raw(data: &[u8], content_size: bool) -> Vec<u8> {
    let mut out = ZSTD_MAGIC.to_le_bytes().to_vec();
    if content_size {
        out.push(0b1010_0000);
        let len = u32::try_from(data.len()).expect("a document fits u32");
        out.extend_from_slice(&len.to_le_bytes());
    } else {
        out.push(0);
        out.push(ZSTD_WINDOW_8_MIB);
    }
    let mut chunks = data.chunks(ZSTD_BLOCK_LEN_MAX).peekable();
    if chunks.peek().is_none() {
        out.extend_from_slice(&[1, 0, 0]);
    }
    // Bound: one pass per raw block of the finite input.
    while let Some(chunk) = chunks.next() {
        let last = u32::from(chunks.peek().is_none());
        let len = u32::try_from(chunk.len()).expect("a block fits u32");
        let header = (len << 3) | last;
        out.extend_from_slice(&header.to_le_bytes()[..3]);
        out.extend_from_slice(chunk);
    }
    out
}

pub fn encode(encoding: Encoding, data: &[u8]) -> Vec<u8> {
    match encoding {
        Encoding::Identity => data.to_vec(),
        Encoding::Deflate if data.len() % 2 == 1 => zlib_members(data),
        Encoding::Deflate => zlib_stored(data),
        Encoding::Zstd {
            content_size: false,
        } if data.len() % 2 == 1 => zstd_frames(data),
        Encoding::Zstd { content_size } => zstd_raw(data, content_size),
    }
}
