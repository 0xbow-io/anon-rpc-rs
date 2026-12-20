use core::fmt;

use crate::address::{ADDRESS_BYTES, Address};

pub const WORD_BYTES: usize = 32;
pub const SELECTOR_BYTES: usize = 4;

pub const SET_WORKER: [u8; SELECTOR_BYTES] = [0x0e, 0x03, 0x05, 0x8e];
pub const TRANSFER_OWNERSHIP: [u8; SELECTOR_BYTES] = [0xf2, 0xfd, 0xe3, 0x8b];
pub const RENOUNCE_OWNERSHIP: [u8; SELECTOR_BYTES] = [0x71, 0x50, 0x18, 0xa6];
pub const OWNER: [u8; SELECTOR_BYTES] = [0x8d, 0xa5, 0xcb, 0x5b];
pub const WORKER_HASH: [u8; SELECTOR_BYTES] = [0x38, 0x98, 0x58, 0x7d];
pub const WORKER_RESOLVERS: [u8; SELECTOR_BYTES] = [0x1c, 0x67, 0xff, 0x29];

const LENGTH_IN_WORD_BYTES: usize = 8;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AbiError {
    ShortBytes32,
    OffsetOverflows,
    WordOutOfBounds,
    WordTooLarge,
    WordExceedsData,
    ArrayOutOfBounds,
    StringOutOfBounds,
    Overrun,
}

impl fmt::Display for AbiError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            AbiError::ShortBytes32 => "specifier ABI decode: short bytes32 return",
            AbiError::OffsetOverflows => "specifier ABI decode: offset overflows",
            AbiError::WordOutOfBounds => "specifier ABI decode: word out of bounds",
            AbiError::WordTooLarge => "specifier ABI decode: word too large",
            AbiError::WordExceedsData => "specifier ABI decode: word exceeds the return data",
            AbiError::ArrayOutOfBounds => "specifier ABI decode: array length out of bounds",
            AbiError::StringOutOfBounds => "specifier ABI decode: string out of bounds",
            AbiError::Overrun => "buffer overrun while deserializing",
        })
    }
}

fn padded(len: usize) -> usize {
    len.div_ceil(WORD_BYTES) * WORD_BYTES
}

pub fn worker_len<S: AsRef<str>>(resolvers: &[S]) -> usize {
    let strings: usize = resolvers
        .iter()
        .map(|resolver| WORD_BYTES + padded(resolver.as_ref().len()))
        .sum();
    3 * WORD_BYTES + WORD_BYTES * resolvers.len() + strings
}

fn push_word_usize(out: &mut Vec<u8>, value: usize) {
    let mut word = [0_u8; WORD_BYTES];
    let value = u64::try_from(value).unwrap_or(u64::MAX);
    word[WORD_BYTES - LENGTH_IN_WORD_BYTES..].copy_from_slice(&value.to_be_bytes());
    out.extend_from_slice(&word);
}

fn push_padded(out: &mut Vec<u8>, bytes: &[u8]) {
    out.extend_from_slice(bytes);
    let pad = padded(bytes.len()) - bytes.len();
    out.resize(out.len() + pad, 0);
}

pub fn encode_worker<S: AsRef<str>>(out: &mut Vec<u8>, hash: &[u8; 32], resolvers: &[S]) {
    let start = out.len();
    out.reserve(worker_len(resolvers));
    out.extend_from_slice(hash);
    push_word_usize(out, 2 * WORD_BYTES);
    push_word_usize(out, resolvers.len());
    let mut offset = WORD_BYTES * resolvers.len();
    for resolver in resolvers {
        push_word_usize(out, offset);
        offset += WORD_BYTES + padded(resolver.as_ref().len());
    }
    for resolver in resolvers {
        let bytes = resolver.as_ref().as_bytes();
        push_word_usize(out, bytes.len());
        push_padded(out, bytes);
    }
    assert_eq!(
        out.len() - start,
        worker_len(resolvers),
        "the head names every byte"
    );
}

pub fn deployment<S: AsRef<str>>(bytecode: &[u8], hash: &[u8; 32], resolvers: &[S]) -> Vec<u8> {
    let mut out = Vec::with_capacity(bytecode.len() + worker_len(resolvers));
    out.extend_from_slice(bytecode);
    encode_worker(&mut out, hash, resolvers);
    out
}

pub fn set_worker<S: AsRef<str>>(hash: &[u8; 32], resolvers: &[S]) -> Vec<u8> {
    let mut out = Vec::with_capacity(SELECTOR_BYTES + worker_len(resolvers));
    out.extend_from_slice(&SET_WORKER);
    encode_worker(&mut out, hash, resolvers);
    out
}

pub fn address_call(selector: [u8; SELECTOR_BYTES], address: &Address) -> Vec<u8> {
    let mut out = Vec::with_capacity(SELECTOR_BYTES + WORD_BYTES);
    out.extend_from_slice(&selector);
    out.resize(SELECTOR_BYTES + WORD_BYTES - ADDRESS_BYTES, 0);
    out.extend_from_slice(&address.0);
    assert_eq!(out.len(), SELECTOR_BYTES + WORD_BYTES, "one argument word");
    out
}

pub fn decode_bytes32(data: &[u8]) -> Result<[u8; 32], AbiError> {
    data.get(..WORD_BYTES)
        .and_then(|word| word.try_into().ok())
        .ok_or(AbiError::ShortBytes32)
}

pub fn decode_address(data: &[u8]) -> Result<Address, AbiError> {
    let word = data.get(..WORD_BYTES).ok_or(AbiError::Overrun)?;
    let mut address = [0_u8; ADDRESS_BYTES];
    address.copy_from_slice(word.get(WORD_BYTES - ADDRESS_BYTES..).unwrap_or_default());
    Ok(Address(address))
}

fn word(data: &[u8], at: usize) -> Result<usize, AbiError> {
    let end = at
        .checked_add(WORD_BYTES)
        .ok_or(AbiError::OffsetOverflows)?;
    let word = data.get(at..end).ok_or(AbiError::WordOutOfBounds)?;
    let (high, low) = word.split_at(WORD_BYTES - LENGTH_IN_WORD_BYTES);
    if high.iter().any(|&byte| byte != 0) {
        return Err(AbiError::WordTooLarge);
    }
    let mut bytes = [0_u8; LENGTH_IN_WORD_BYTES];
    bytes.copy_from_slice(low);
    usize::try_from(u64::from_be_bytes(bytes))
        .ok()
        .filter(|&value| value <= data.len())
        .ok_or(AbiError::WordExceedsData)
}

pub fn decode_string_array(data: &[u8]) -> Result<Vec<String>, AbiError> {
    let base = word(data, 0)?;
    let count = word(data, base)?;
    let heads = base + WORD_BYTES;
    let fits = count
        .checked_mul(WORD_BYTES)
        .and_then(|len| len.checked_add(heads))
        .is_some_and(|end| end <= data.len());
    if !fits {
        return Err(AbiError::ArrayOutOfBounds);
    }
    let mut strings = Vec::with_capacity(count);
    for index in 0..count {
        let at = heads
            .checked_add(word(data, heads + index * WORD_BYTES)?)
            .ok_or(AbiError::OffsetOverflows)?;
        let len = word(data, at)?;
        let bytes = (at + WORD_BYTES)
            .checked_add(len)
            .and_then(|end| data.get(at + WORD_BYTES..end))
            .ok_or(AbiError::StringOutOfBounds)?;
        strings.push(String::from_utf8_lossy(bytes).into_owned());
    }
    assert_eq!(strings.len(), count, "one string per head");
    Ok(strings)
}
