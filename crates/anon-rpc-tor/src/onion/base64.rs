use alloc::string::String;
use alloc::vec::Vec;

const ALPHABET: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
const PAD: u8 = b'=';
const BLOCK_CHARS: usize = 4;
const BLOCK_BYTES: usize = 3;
const BITS_PER_CHAR: u32 = 6;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Base64Error;

const INVALID: u8 = 0x80;
const PAD_VALUE: u8 = 0x40;
const VALUES: [u8; 256] = values();

#[expect(
    clippy::indexing_slicing,
    reason = "evaluated at compile time, where an index out of range fails the build"
)]
const fn values() -> [u8; 256] {
    let mut table = [INVALID; 256];
    let mut index: u8 = 0;
    // Bound: the 64 alphabet characters.
    while (index as usize) < ALPHABET.len() {
        table[ALPHABET[index as usize] as usize] = index;
        index += 1;
    }
    table[PAD as usize] = PAD_VALUE;
    table
}

fn value(char: u8) -> u8 {
    VALUES.get(usize::from(char)).copied().unwrap_or(INVALID)
}

pub(crate) fn object_char_ok(char: u8) -> bool {
    value(char) & INVALID == 0
}

fn lookup(block: [u8; BLOCK_CHARS]) -> [u8; BLOCK_CHARS] {
    block.map(value)
}

fn join(values: [u8; BLOCK_CHARS]) -> [u8; BLOCK_BYTES] {
    let bits = values.iter().fold(0u32, |bits, &value| {
        (bits << BITS_PER_CHAR) | u32::from(value)
    });
    let [_, high, middle, low] = bits.to_be_bytes();
    [high, middle, low]
}

struct Decoder<'o> {
    out: &'o mut Vec<u8>,
    padded: bool,
    ended: bool,
}

impl Decoder<'_> {
    fn block(&mut self, block: [u8; BLOCK_CHARS]) -> Result<(), Base64Error> {
        let values = lookup(block);
        let flags = values.iter().fold(0, |flags, value| flags | value);
        if self.ended || flags & INVALID != 0 {
            return Err(Base64Error);
        }
        if flags & PAD_VALUE == 0 {
            self.out.extend_from_slice(&join(values));
            return Ok(());
        }
        if !self.padded {
            return Err(Base64Error);
        }
        self.ended = true;
        let keep = match values {
            [a, b, PAD_VALUE, PAD_VALUE] if (a | b) & PAD_VALUE == 0 => 1,
            [a, b, c, PAD_VALUE] if (a | b | c) & PAD_VALUE == 0 => 2,
            _ => return Err(Base64Error),
        };
        self.tail(values, keep)
    }

    fn tail(&mut self, mut values: [u8; BLOCK_CHARS], keep: usize) -> Result<(), Base64Error> {
        for value in values.iter_mut().skip(keep + 1) {
            *value = 0;
        }
        let bytes = join(values);
        let (decoded, unused) = bytes.split_at(keep);
        if unused.iter().any(|&byte| byte != 0) {
            return Err(Base64Error);
        }
        self.out.extend_from_slice(decoded);
        Ok(())
    }
}

pub(crate) fn decode(text: &[u8], padded: bool, out: &mut Vec<u8>) -> Result<(), Base64Error> {
    let (blocks, tail) = text.as_chunks::<BLOCK_CHARS>();
    let mut decoder = Decoder {
        out,
        padded,
        ended: false,
    };
    for block in blocks {
        decoder.block(*block)?;
    }
    if tail.is_empty() {
        return Ok(());
    }
    let keep = match tail.len() {
        2 if !padded => 1,
        3 if !padded => 2,
        _ => return Err(Base64Error),
    };
    let mut last = [b'A'; BLOCK_CHARS];
    if let Some(head) = last.get_mut(..tail.len()) {
        head.copy_from_slice(tail);
    }
    let values = lookup(last);
    if values
        .iter()
        .any(|value| value & (INVALID | PAD_VALUE) != 0)
    {
        return Err(Base64Error);
    }
    decoder.tail(values, keep)
}

pub(crate) fn decode_arg(text: &str) -> Result<Vec<u8>, Base64Error> {
    let mut out = Vec::new();
    decode(
        text.as_bytes(),
        text.len().is_multiple_of(BLOCK_CHARS),
        &mut out,
    )?;
    Ok(out)
}

pub(crate) fn decode_object(data: &str) -> Result<Vec<u8>, Base64Error> {
    let mut out = Vec::new();
    let mut decoder = Decoder {
        out: &mut out,
        padded: true,
        ended: false,
    };
    let mut carry = [0u8; BLOCK_CHARS];
    let mut filled = 0;
    for line in data.as_bytes().split(|&byte| byte == b'\n') {
        let take = (BLOCK_CHARS - filled).min(line.len());
        let (head, rest) = line.split_at(if filled == 0 { 0 } else { take });
        if let Some(slot) = carry.get_mut(filled..filled + head.len()) {
            slot.copy_from_slice(head);
        }
        filled += head.len();
        if filled == BLOCK_CHARS {
            decoder.block(carry)?;
            filled = 0;
        }
        let (blocks, tail) = rest.as_chunks::<BLOCK_CHARS>();
        for block in blocks {
            decoder.block(*block)?;
        }
        if let Some(slot) = carry.get_mut(filled..filled + tail.len()) {
            slot.copy_from_slice(tail);
        }
        filled += tail.len();
    }
    if filled == 0 {
        Ok(out)
    } else {
        Err(Base64Error)
    }
}

pub(crate) fn encode_unpadded(bytes: &[u8]) -> String {
    let mut text = String::new();
    for chunk in bytes.chunks(BLOCK_BYTES) {
        let mut block = [0u8; 4];
        if let Some(low) = block.get_mut(1..=chunk.len()) {
            low.copy_from_slice(chunk);
        }
        let bits = u32::from_be_bytes(block);
        for position in 0..=chunk.len() {
            let shift = BITS_PER_CHAR * (3 - u32::try_from(position).unwrap_or(3));
            let index = usize::try_from((bits >> shift) & 0x3f).unwrap_or(0);
            text.push(char::from(ALPHABET.get(index).copied().unwrap_or(b'A')));
        }
    }
    text
}
