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
const GROUPS: usize = ADDRESS_CHARS / GROUP_CHARS;
const NAME_LEN: usize = ADDRESS_CHARS + SUFFIX.len();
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
        let Some((&version, extra)) = version.split_first() else {
            return Err(AddressError::Length);
        };
        if !extra.is_empty() {
            return Err(AddressError::Length);
        }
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
        let bytes = host.as_bytes();
        let before = bytes
            .get(..last_dot(bytes).unwrap_or(0))
            .unwrap_or_default();
        let start = match last_dot(before) {
            Some(dot) => dot + 1,
            None => 0,
        };
        Self::parse(host.get(start..).ok_or(AddressError::NotOnion)?)
    }

    pub fn checksum(identity: &[u8; IDENTITY_LEN]) -> [u8; CHECKSUM_LEN] {
        let input = checksum_input(identity);
        let mut state = [0u64; LANES];
        let mut lane = 0;
        // Bound: the `CHECKSUM_INPUT_LANES` lanes of `input`.
        while lane < CHECKSUM_INPUT_LANES {
            if let Some(slot) = state.get_mut(lane) {
                *slot = lane_value(&input, lane);
            }
            lane += 1;
        }
        if let Some(lane) = state.get_mut(CHECKSUM_INPUT_LANES) {
            *lane ^= SHA3_PAD_FIRST;
        }
        if let Some(lane) = state.get_mut(SHA3_PAD_LAST_LANE) {
            *lane ^= SHA3_PAD_LAST;
        }
        keccak_f1600(&mut state);
        let [first, second, _, _, _, _, _, _] = state.first().copied().unwrap_or(0).to_le_bytes();
        [first, second]
    }

    pub fn to_name(&self) -> String {
        let decoded = name_bytes(&self.identity);
        let mut name = String::with_capacity(NAME_LEN);
        let mut group = 0;
        // Bound: the `ADDRESS_CHARS / GROUP_CHARS` groups of `decoded`.
        while group < GROUPS {
            push_group(&mut name, group_bytes(&decoded, group));
            group += 1;
        }
        name.push_str(SUFFIX);
        name
    }
}

fn name_bytes(identity: &[u8; IDENTITY_LEN]) -> [u8; DECODED_LEN] {
    let mut decoded = [0u8; DECODED_LEN];
    let (key, rest) = decoded.split_at_mut(IDENTITY_LEN);
    key.copy_from_slice(identity);
    let (checksum, version) = rest.split_at_mut(CHECKSUM_LEN);
    checksum.copy_from_slice(&OnionAddress::checksum(identity));
    version.fill(VERSION);
    decoded
}

fn checksum_input(identity: &[u8; IDENTITY_LEN]) -> [u8; CHECKSUM_INPUT_LEN] {
    let mut input = [0u8; CHECKSUM_INPUT_LEN];
    let (prefix, rest) = input.split_at_mut(CHECKSUM_PREFIX.len());
    prefix.copy_from_slice(CHECKSUM_PREFIX);
    let (key, version) = rest.split_at_mut(IDENTITY_LEN);
    key.copy_from_slice(identity);
    version.fill(VERSION);
    input
}

fn lane_value(input: &[u8], lane: usize) -> u64 {
    let rest = input.get(lane * LANE_BYTES..).unwrap_or_default();
    match rest.split_first_chunk::<LANE_BYTES>() {
        Some((bytes, _)) => u64::from_le_bytes(*bytes),
        None => 0,
    }
}

fn group_bytes(decoded: &[u8], group: usize) -> [u8; GROUP_BYTES] {
    let rest = decoded.get(group * GROUP_BYTES..).unwrap_or_default();
    match rest.split_first_chunk::<GROUP_BYTES>() {
        Some((bytes, _)) => *bytes,
        None => [0; GROUP_BYTES],
    }
}

fn alphabet_char(value: u64) -> char {
    let index = usize::try_from(value & 0x1f).unwrap_or(0);
    char::from(ALPHABET.get(index).copied().unwrap_or(b'a'))
}

fn push_group(name: &mut String, group: [u8; GROUP_BYTES]) {
    let [b0, b1, b2, b3, b4] = group;
    let value = u64::from_be_bytes([0, 0, 0, b0, b1, b2, b3, b4]);
    let mut position = GROUP_CHARS;
    // Bound: the `GROUP_CHARS` characters of the group.
    while position > 0 {
        position -= 1;
        name.push(alphabet_char(value >> (position * BITS_PER_CHAR)));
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

fn base32_flags(label: &[u8]) -> u8 {
    let mut flags = 0;
    let mut at = 0;
    // Bound: each pass reads one byte of `label`.
    while at < label.len() {
        flags |= base32_value(label.get(at).copied().unwrap_or(0));
        at += 1;
    }
    flags
}

fn last_dot(bytes: &[u8]) -> Option<usize> {
    bytes.iter().rposition(|&byte| byte == b'.')
}

fn group_at(label: &[u8], group: usize) -> (u64, u8) {
    let rest = label.get(group * GROUP_CHARS..).unwrap_or_default();
    match rest.split_first_chunk::<GROUP_CHARS>() {
        Some((chars, _)) => group_value(chars),
        None => (0, BASE32_INVALID),
    }
}

#[expect(
    clippy::trivially_copy_pass_by_ref,
    reason = "the reference measures fewer wasm32 instructions than the copy"
)]
fn group_value(chars: &[u8; GROUP_CHARS]) -> (u64, u8) {
    let mut value = 0u64;
    let mut flags = 0;
    let mut at = 0;
    // Bound: each pass reads one of the group's `GROUP_CHARS` characters.
    while at < GROUP_CHARS {
        let char = base32_value(chars.get(at).copied().unwrap_or(0));
        flags |= char;
        value = (value << BITS_PER_CHAR) | u64::from(char);
        at += 1;
    }
    (value, flags)
}

fn decode_base32(label: &[u8]) -> Result<[u8; DECODED_LEN], AddressError> {
    if label.len() != ADDRESS_CHARS {
        return Err(if base32_flags(label) & BASE32_INVALID != 0 {
            AddressError::Base32
        } else {
            AddressError::Length
        });
    }
    let mut decoded = [0u8; DECODED_LEN];
    let mut flags = 0;
    let mut group = 0;
    // Bound: the `ADDRESS_CHARS / GROUP_CHARS` groups of `label`.
    while group < GROUPS {
        let (value, group_flags) = group_at(label, group);
        flags |= group_flags;
        put_group(&mut decoded, group * GROUP_BYTES, value);
        group += 1;
    }
    if flags & BASE32_INVALID != 0 {
        return Err(AddressError::Base32);
    }
    Ok(decoded)
}

fn put_group(decoded: &mut [u8], at: usize, value: u64) {
    let bytes = value.to_be_bytes();
    if let (Some(out), Some((_, low))) = (
        decoded.get_mut(at..at + GROUP_BYTES),
        bytes.split_last_chunk::<GROUP_BYTES>(),
    ) {
        out.copy_from_slice(low);
    }
}
