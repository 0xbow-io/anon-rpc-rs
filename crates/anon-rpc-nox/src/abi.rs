use alloc::string::String;
use alloc::vec::Vec;

use crate::bincode::all_zero;
use crate::primitives::keccak256;

pub const WORD: usize = 32;
pub const ADDRESS_LEN: usize = 20;
pub const STRING_MAX: usize = 1_024;
pub const PROFILE_WORDS: usize = 9;

pub const RELAYERS: &str = "relayers(address)";
pub const NODE_ROLE: &str = "getNodeRole(address)";
pub const RELAYER_COUNT: &str = "relayerCount()";
pub const FINGERPRINT: &str = "topologyFingerprint()";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AbiError {
    Short,
    Offset,
    Length,
    Utf8,
    NotCanonical,
    TooLarge,
}

pub fn selector(signature: &str) -> [u8; 4] {
    let hash = keccak256(signature.as_bytes());
    [hash[0], hash[1], hash[2], hash[3]]
}

pub fn call_data(signature: &str, address: Option<&[u8; ADDRESS_LEN]>) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&selector(signature));
    if let Some(address) = address {
        out.extend_from_slice(&[0u8; WORD - ADDRESS_LEN]);
        out.extend_from_slice(address);
    }
    out
}

fn word(data: &[u8], at: usize) -> Result<&[u8; WORD], AbiError> {
    let end = at.checked_add(WORD).ok_or(AbiError::Short)?;
    data.get(at..end)
        .ok_or(AbiError::Short)?
        .try_into()
        .map_err(|_| AbiError::Short)
}

pub fn word_u64(word: &[u8; WORD]) -> Result<u64, AbiError> {
    if !all_zero(&word[..WORD - 8]) {
        return Err(AbiError::TooLarge);
    }
    let mut low = [0u8; 8];
    low.copy_from_slice(&word[WORD - 8..]);
    Ok(u64::from_be_bytes(low))
}

fn word_small(word: &[u8; WORD], max: u64) -> Result<u64, AbiError> {
    let value = word_u64(word).map_err(|_| AbiError::NotCanonical)?;
    if value > max {
        return Err(AbiError::NotCanonical);
    }
    Ok(value)
}

fn dynamic_string(data: &[u8], head: &[u8; WORD]) -> Result<String, AbiError> {
    let offset = usize::try_from(word_u64(head).map_err(|_| AbiError::Offset)?)
        .map_err(|_| AbiError::Offset)?;
    if offset % WORD != 0 {
        return Err(AbiError::Offset);
    }
    let len = usize::try_from(word_u64(word(data, offset)?).map_err(|_| AbiError::Length)?)
        .map_err(|_| AbiError::Length)?;
    if len > STRING_MAX {
        return Err(AbiError::Length);
    }
    let start = offset + WORD;
    let bytes = data.get(start..start + len).ok_or(AbiError::Short)?;
    let padded = len.div_ceil(WORD) * WORD;
    let padding = data
        .get(start + len..start + padded)
        .ok_or(AbiError::Short)?;
    if !all_zero(padding) {
        return Err(AbiError::NotCanonical);
    }
    let text = core::str::from_utf8(bytes).map_err(|_| AbiError::Utf8)?;
    Ok(String::from(text))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Profile {
    pub sphinx_key: [u8; WORD],
    pub url: String,
    pub ingress_url: String,
    pub metadata_url: String,
    pub stake: [u8; WORD],
    pub registered: bool,
    pub status: u8,
    pub frozen: bool,
}

pub fn decode_profile(data: &[u8]) -> Result<Profile, AbiError> {
    let key = word(data, 0)?;
    let url = word(data, WORD)?;
    let ingress = word(data, 2 * WORD)?;
    let metadata = word(data, 3 * WORD)?;
    let stake = word(data, 4 * WORD)?;
    let registered = word(data, 6 * WORD)?;
    let status = word(data, 7 * WORD)?;
    let frozen = word(data, 8 * WORD)?;
    Ok(Profile {
        sphinx_key: *key,
        url: dynamic_string(data, url)?,
        ingress_url: dynamic_string(data, ingress)?,
        metadata_url: dynamic_string(data, metadata)?,
        stake: *stake,
        registered: word_small(registered, 1)? == 1,
        status: u8::try_from(word_small(status, 255)?).map_err(|_| AbiError::NotCanonical)?,
        frozen: word_small(frozen, 1)? == 1,
    })
}

pub fn decode_u8(data: &[u8]) -> Result<u8, AbiError> {
    if data.len() != WORD {
        return Err(AbiError::Length);
    }
    u8::try_from(word_small(word(data, 0)?, 255)?).map_err(|_| AbiError::NotCanonical)
}

pub fn decode_u64(data: &[u8]) -> Result<u64, AbiError> {
    if data.len() != WORD {
        return Err(AbiError::Length);
    }
    word_u64(word(data, 0)?)
}

pub fn decode_bytes32(data: &[u8]) -> Result<[u8; WORD], AbiError> {
    if data.len() != WORD {
        return Err(AbiError::Length);
    }
    Ok(*word(data, 0)?)
}

pub fn decimal_u256(word: &[u8; WORD]) -> String {
    let mut limbs = [0u64; 4];
    for (limb, chunk) in limbs.iter_mut().zip(word.as_chunks::<8>().0) {
        *limb = u64::from_be_bytes(*chunk);
    }
    let mut digits = Vec::new();
    // Bound: a 256-bit value has at most 78 decimal digits.
    for _ in 0..78 {
        let mut remainder = 0u128;
        for limb in &mut limbs {
            let current = (remainder << 64) | u128::from(*limb);
            *limb = u64::try_from(current / 10).unwrap_or(u64::MAX);
            remainder = current % 10;
        }
        digits.push(b'0' + u8::try_from(remainder).unwrap_or(0));
        if limbs.iter().all(|limb| *limb == 0) {
            break;
        }
    }
    digits.reverse();
    String::from_utf8(digits).unwrap_or_default()
}

pub fn is_zero(word: &[u8; WORD]) -> bool {
    all_zero(word)
}

pub fn encode_profile(profile: &Profile) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&profile.sphinx_key);
    let mut tail = Vec::new();
    let mut offset = PROFILE_WORDS * WORD;
    offset = push_string(&mut out, &mut tail, offset, &profile.url);
    offset = push_string(&mut out, &mut tail, offset, &profile.ingress_url);
    push_string(&mut out, &mut tail, offset, &profile.metadata_url);
    out.extend_from_slice(&profile.stake);
    push_u64(&mut out, 0);
    push_u64(&mut out, u64::from(profile.registered));
    push_u64(&mut out, u64::from(profile.status));
    push_u64(&mut out, u64::from(profile.frozen));
    out.extend_from_slice(&tail);
    out
}

fn push_string(out: &mut Vec<u8>, tail: &mut Vec<u8>, offset: usize, text: &str) -> usize {
    push_u64(out, offset as u64);
    push_u64(tail, text.len() as u64);
    tail.extend_from_slice(text.as_bytes());
    let padded = text.len().div_ceil(WORD) * WORD;
    tail.resize(tail.len() + padded - text.len(), 0);
    offset + WORD + padded
}

pub fn push_u64(out: &mut Vec<u8>, value: u64) {
    out.extend_from_slice(&[0u8; WORD - 8]);
    out.extend_from_slice(&value.to_be_bytes());
}
