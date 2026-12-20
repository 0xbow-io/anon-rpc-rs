use alloc::string::String;

use keccak_kmac::{LANES, SHA3_256_RATE, keccak_f1600};

pub const IDENTITY_LEN: usize = 32;
pub const ADDRESS_CHARS: usize = 56;
pub const VERSION: u8 = 3;
pub const SUFFIX: &str = ".onion";

const CHECKSUM_LEN: usize = 2;
const DECODED_LEN: usize = IDENTITY_LEN + CHECKSUM_LEN + 1;
const CHECKSUM_PREFIX: &[u8] = b".onion checksum";
const GROUP_CHARS: usize = 8;
const GROUP_BYTES: usize = 5;
const BITS_PER_CHAR: usize = 5;
const ALPHABET: &[u8; 32] = b"abcdefghijklmnopqrstuvwxyz234567";
const LANE_BYTES: usize = 8;
const CHECKSUM_INPUT_LEN: usize = CHECKSUM_PREFIX.len() + IDENTITY_LEN + 1;
const CHECKSUM_INPUT_LANES: usize = CHECKSUM_INPUT_LEN / LANE_BYTES;
const SHA3_PAD_FIRST: u64 = 0x06;
const SHA3_PAD_LAST: u64 = 0x80 << 56;
const SHA3_PAD_LAST_LANE: usize = SHA3_256_RATE / LANE_BYTES - 1;

const _: () = assert!(CHECKSUM_INPUT_LEN.is_multiple_of(LANE_BYTES));
const _: () = assert!(CHECKSUM_INPUT_LANES < SHA3_PAD_LAST_LANE);
const _: () = assert!(SHA3_PAD_LAST_LANE < LANES);

const _: () = assert!(ADDRESS_CHARS.is_multiple_of(GROUP_CHARS));
const _: () = assert!(ADDRESS_CHARS / GROUP_CHARS * GROUP_BYTES == DECODED_LEN);
const _: () = assert!(GROUP_CHARS * BITS_PER_CHAR == GROUP_BYTES * 8);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AddressError {
    NotOnion,
    Subdomain,
    Base32,
    Length,
    Version(u8),
    Checksum,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OnionAddress {
    pub identity: [u8; IDENTITY_LEN],
}

impl OnionAddress {
    pub fn parse(name: &str) -> Result<Self, AddressError> {
        let bytes = name.as_bytes();
        let split = bytes
            .len()
            .checked_sub(SUFFIX.len())
            .ok_or(AddressError::NotOnion)?;
        let (label, suffix) = bytes.split_at(split);
        if !suffix.eq_ignore_ascii_case(SUFFIX.as_bytes()) {
            return Err(AddressError::NotOnion);
        }
        if label.contains(&b'.') {
            return Err(AddressError::Subdomain);
        }
        let decoded = decode_base32(label)?;
        let (identity, rest) = decoded
            .split_first_chunk::<IDENTITY_LEN>()
            .ok_or(AddressError::Length)?;
        let (checksum, version) = rest
            .split_first_chunk::<CHECKSUM_LEN>()
            .ok_or(AddressError::Length)?;
        let [version] = *version else {
            return Err(AddressError::Length);
        };
        if version != VERSION {
            return Err(AddressError::Version(version));
        }
        if *checksum != Self::checksum(identity) {
            return Err(AddressError::Checksum);
        }
        Ok(Self {
            identity: *identity,
        })
    }

    pub fn from_host(host: &str) -> Result<Self, AddressError> {
        let start = host
            .bytes()
            .enumerate()
            .rev()
            .filter(|&(_, byte)| byte == b'.')
            .nth(1)
            .map_or(0, |(index, _)| index + 1);
        Self::parse(host.get(start..).ok_or(AddressError::NotOnion)?)
    }

    pub fn checksum(identity: &[u8; IDENTITY_LEN]) -> [u8; CHECKSUM_LEN] {
        let mut input = [0u8; CHECKSUM_INPUT_LEN];
        let (prefix, rest) = input.split_at_mut(CHECKSUM_PREFIX.len());
        prefix.copy_from_slice(CHECKSUM_PREFIX);
        let (key, version) = rest.split_at_mut(IDENTITY_LEN);
        key.copy_from_slice(identity);
        version.fill(VERSION);
        let mut state = [0u64; LANES];
        for (lane, bytes) in state.iter_mut().zip(input.as_chunks::<LANE_BYTES>().0) {
            *lane = u64::from_le_bytes(*bytes);
        }
        if let Some(lane) = state.get_mut(CHECKSUM_INPUT_LANES) {
            *lane ^= SHA3_PAD_FIRST;
        }
        if let Some(lane) = state.get_mut(SHA3_PAD_LAST_LANE) {
            *lane ^= SHA3_PAD_LAST;
        }
        keccak_f1600(&mut state);
        let [first, second, ..] = state.first().copied().unwrap_or(0).to_le_bytes();
        [first, second]
    }

    pub fn to_name(&self) -> String {
        let mut decoded = [0u8; DECODED_LEN];
        let (identity, rest) = decoded.split_at_mut(IDENTITY_LEN);
        identity.copy_from_slice(&self.identity);
        let (checksum, version) = rest.split_at_mut(CHECKSUM_LEN);
        checksum.copy_from_slice(&Self::checksum(&self.identity));
        version.fill(VERSION);
        let mut name = String::new();
        for group in decoded.as_chunks::<GROUP_BYTES>().0 {
            let mut bits = [0u8; 8];
            if let Some(low) = bits.get_mut(8 - GROUP_BYTES..) {
                low.copy_from_slice(group);
            }
            let value = u64::from_be_bytes(bits);
            for position in (0..GROUP_CHARS).rev() {
                let index =
                    usize::try_from((value >> (position * BITS_PER_CHAR)) & 0x1f).unwrap_or(0);
                name.push(char::from(ALPHABET.get(index).copied().unwrap_or(b'a')));
            }
        }
        name.push_str(SUFFIX);
        name
    }
}

const BASE32_INVALID: u8 = 0x80;
const BASE32_VALUES: [u8; 256] = base32_values();

#[expect(
    clippy::indexing_slicing,
    reason = "evaluated at compile time, where an index out of range fails the build"
)]
const fn base32_values() -> [u8; 256] {
    let mut table = [BASE32_INVALID; 256];
    let mut index: u8 = 0;
    // Bound: the 32 alphabet characters.
    while (index as usize) < ALPHABET.len() {
        let char = ALPHABET[index as usize];
        table[char as usize] = index;
        table[char.to_ascii_uppercase() as usize] = index;
        index += 1;
    }
    table
}

fn base32_value(char: u8) -> u8 {
    BASE32_VALUES
        .get(usize::from(char))
        .copied()
        .unwrap_or(BASE32_INVALID)
}

fn decode_base32(label: &[u8]) -> Result<[u8; DECODED_LEN], AddressError> {
    let flags = label
        .iter()
        .fold(0, |flags, &char| flags | base32_value(char));
    if flags & BASE32_INVALID != 0 {
        return Err(AddressError::Base32);
    }
    if label.len() != ADDRESS_CHARS {
        return Err(AddressError::Length);
    }
    let mut decoded = [0u8; DECODED_LEN];
    for (out, chars) in decoded
        .as_chunks_mut::<GROUP_BYTES>()
        .0
        .iter_mut()
        .zip(label.as_chunks::<GROUP_CHARS>().0)
    {
        let value = chars.iter().fold(0u64, |value, &char| {
            (value << BITS_PER_CHAR) | u64::from(base32_value(char))
        });
        if let Some(low) = value.to_be_bytes().get(8 - GROUP_BYTES..) {
            out.copy_from_slice(low);
        }
    }
    Ok(decoded)
}
