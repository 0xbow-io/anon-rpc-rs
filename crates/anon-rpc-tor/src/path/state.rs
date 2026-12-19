use alloc::string::String;
use alloc::vec::Vec;

use crate::path::cbt::{Cbt, TIME_HISTORY_LEN};
use crate::path::guard::{Guard, GuardSet, GuardSetError, OrAddrs};
use crate::path::params::SAMPLE_MAX;
use crate::path::relay::RelayIds;

pub(crate) const GUARD_HEADER: &str = "anon-rpc-tor-guards 1";
pub(crate) const CBT_HEADER: &str = "anon-rpc-tor-cbt 1";
pub(crate) const STATE_BYTES_MAX: usize = 131_072;
const GUARD_LINES_MAX: usize = 2 * SAMPLE_MAX as usize;
const FIELDS_MAX: usize = 8;
const U32_DIGITS_MAX: usize = 10;
const ED25519_HEX_LEN: usize = 64;
const RSA_HEX_LEN: usize = 40;
const IPV4_TEXT_LEN_MAX: usize = "255.255.255.255:65535".len();
const IPV6_TEXT_LEN_MAX: usize = 32 + ":65535".len();
const SAMPLED_LINE_BYTES_MAX: usize = "g".len()
    + 1
    + ED25519_HEX_LEN
    + 1
    + RSA_HEX_LEN
    + 3 * (1 + DECIMAL_DIGITS_MAX)
    + 1
    + IPV4_TEXT_LEN_MAX
    + 1
    + IPV6_TEXT_LEN_MAX
    + "\n".len();
const CONFIRMED_LINE_BYTES_MAX: usize =
    "c".len() + 1 + ED25519_HEX_LEN + 1 + RSA_HEX_LEN + "\n".len();
const _: () = assert!(
    GUARD_HEADER.len()
        + "\n".len()
        + SAMPLE_MAX as usize * (SAMPLED_LINE_BYTES_MAX + CONFIRMED_LINE_BYTES_MAX)
        <= STATE_BYTES_MAX
);
const CBT_LINE_BYTES_MAX: usize = "t ".len() + U32_DIGITS_MAX + "\n".len();

const _: () = assert!(
    CBT_HEADER.len() + "\n".len() + TIME_HISTORY_LEN * CBT_LINE_BYTES_MAX <= STATE_BYTES_MAX
);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StateError {
    TooLong,
    MissingFinalNewline,
    BadHeader,
    TooManyLines,
    BadLine { line: u32 },
    UnknownConfirmed { line: u32 },
    DuplicateConfirmed { line: u32 },
    Guards(GuardSetError),
}

const HEX_DIGITS: &[u8; 16] = b"0123456789abcdef";
const DECIMAL_DIGITS_MAX: usize = 20;
const RADIX: u64 = 10;

fn hex_digit(nibble: u8) -> char {
    char::from(HEX_DIGITS.get(usize::from(nibble)).copied().unwrap_or(b'0'))
}

fn hex_into(out: &mut String, bytes: &[u8]) {
    for byte in bytes {
        out.push(hex_digit(byte >> 4));
        out.push(hex_digit(byte & 0x0f));
    }
}

fn decimal_into(out: &mut String, value: u64) {
    let mut digits = [b'0'; DECIMAL_DIGITS_MAX];
    let mut start = DECIMAL_DIGITS_MAX;
    let mut rest = value;
    for slot in digits.iter_mut().rev() {
        *slot = b'0' + u8::try_from(rest % RADIX).unwrap_or(0);
        start -= 1;
        rest /= RADIX;
        if rest == 0 {
            break;
        }
    }
    for digit in digits.get(start..).unwrap_or(&[]) {
        out.push(char::from(*digit));
    }
}

fn write_opt(out: &mut String, value: Option<u64>) {
    match value {
        Some(value) => {
            out.push(' ');
            decimal_into(out, value);
        }
        None => out.push_str(" -"),
    }
}

fn write_ids(out: &mut String, ids: &RelayIds) {
    out.push(' ');
    hex_into(out, &ids.ed25519);
    out.push(' ');
    hex_into(out, &ids.rsa);
}

pub fn encode_guards(set: &GuardSet) -> String {
    assert!(set.sample().len() <= SAMPLE_MAX as usize);
    assert!(set.sample().len() + set.confirmed().len() <= GUARD_LINES_MAX);
    let mut out = String::new();
    out.push_str(GUARD_HEADER);
    out.push('\n');
    for guard in set.sample() {
        out.push('g');
        write_ids(&mut out, &guard.ids);
        out.push(' ');
        decimal_into(&mut out, guard.added_at_s);
        write_opt(&mut out, guard.confirmed_at_s);
        write_opt(&mut out, guard.unlisted_since_s);
        let (octets, port) = guard.addrs.ipv4;
        for (separator, octet) in [' ', '.', '.', '.'].into_iter().zip(octets) {
            out.push(separator);
            decimal_into(&mut out, u64::from(octet));
        }
        out.push(':');
        decimal_into(&mut out, u64::from(port));
        match guard.addrs.ipv6 {
            Some((ip, port)) => {
                out.push(' ');
                hex_into(&mut out, &ip);
                out.push(':');
                decimal_into(&mut out, u64::from(port));
            }
            None => out.push_str(" -"),
        }
        out.push('\n');
    }
    for ids in set.confirmed() {
        out.push('c');
        write_ids(&mut out, ids);
        out.push('\n');
    }
    assert!(out.len() <= STATE_BYTES_MAX);
    out
}

pub fn encode_cbt(cbt: &Cbt) -> String {
    let mut out = String::new();
    out.push_str(CBT_HEADER);
    out.push('\n');
    for time_ms in cbt.times() {
        out.push_str("t ");
        decimal_into(&mut out, u64::from(time_ms));
        out.push('\n');
    }
    assert!(out.len() <= STATE_BYTES_MAX);
    out
}

fn lines<'a>(
    input: &'a [u8],
    header: &str,
    lines_max: usize,
) -> Result<impl Iterator<Item = (u32, &'a [u8])>, StateError> {
    if input.len() > STATE_BYTES_MAX {
        return Err(StateError::TooLong);
    }
    let Some(body) = input.strip_suffix(b"\n") else {
        return Err(StateError::MissingFinalNewline);
    };
    let mut lines = body.split(|byte| *byte == b'\n');
    if lines.next() != Some(header.as_bytes()) {
        return Err(StateError::BadHeader);
    }
    if lines.clone().count() > lines_max {
        return Err(StateError::TooManyLines);
    }
    Ok((2u32..).zip(lines))
}

fn decimal(field: &[u8]) -> Option<u64> {
    let (first, _) = field.split_first()?;
    if field.len() > 1 && *first == b'0' {
        return None;
    }
    let mut value = 0u64;
    for digit in field {
        if !digit.is_ascii_digit() {
            return None;
        }
        value = value
            .checked_mul(10)?
            .checked_add(u64::from(digit - b'0'))?;
    }
    Some(value)
}

struct Malformed;

fn optional(field: &[u8]) -> Result<Option<u64>, Malformed> {
    if field == b"-" {
        return Ok(None);
    }
    decimal(field).map(Some).ok_or(Malformed)
}

fn hex<const N: usize>(field: &[u8]) -> Option<[u8; N]> {
    if field.len() != 2 * N {
        return None;
    }
    let nibble = |c: u8| match c {
        b'0'..=b'9' => Some(c - b'0'),
        b'a'..=b'f' => Some(c - b'a' + 10),
        _ => None,
    };
    let mut out = [0u8; N];
    let (pairs, _) = field.as_chunks::<2>();
    for (byte, [high, low]) in out.iter_mut().zip(pairs) {
        *byte = (nibble(*high)? << 4) | nibble(*low)?;
    }
    Some(out)
}

fn port(field: &[u8]) -> Option<u16> {
    u16::try_from(decimal(field)?).ok()
}

fn ipv4(field: &[u8]) -> Option<([u8; 4], u16)> {
    let colon = field.iter().position(|b| *b == b':')?;
    let (host, rest) = field.split_at(colon);
    let mut octets = [0u8; 4];
    let mut parts = host.split(|b| *b == b'.');
    for octet in &mut octets {
        *octet = u8::try_from(decimal(parts.next()?)?).ok()?;
    }
    if parts.next().is_some() {
        return None;
    }
    Some((octets, port(rest.get(1..)?)?))
}

fn ipv6(field: &[u8]) -> Result<Option<([u8; 16], u16)>, Malformed> {
    if field == b"-" {
        return Ok(None);
    }
    ipv6_present(field).map(Some).ok_or(Malformed)
}

fn ipv6_present(field: &[u8]) -> Option<([u8; 16], u16)> {
    let (host, rest) = field.split_at_checked(32)?;
    let rest = rest.strip_prefix(b":")?;
    Some((hex::<16>(host)?, port(rest)?))
}

fn fields(line: &[u8]) -> Option<([&[u8]; FIELDS_MAX], usize)> {
    let mut out: [&[u8]; FIELDS_MAX] = [&[]; FIELDS_MAX];
    let mut count = 0;
    for field in line.split(|b| *b == b' ') {
        *out.get_mut(count)? = field;
        count += 1;
    }
    Some((out, count))
}

fn ids(ed: &[u8], rsa: &[u8]) -> Option<RelayIds> {
    Some(RelayIds {
        ed25519: hex::<32>(ed)?,
        rsa: hex::<20>(rsa)?,
    })
}

fn guard_line(f: &[&[u8]; FIELDS_MAX]) -> Option<Guard> {
    let [_, ed, rsa, added, confirmed, unlisted, v4, v6] = *f;
    let addrs = OrAddrs {
        ipv4: ipv4(v4)?,
        ipv6: ipv6(v6).ok()?,
    };
    let mut guard = Guard::new(ids(ed, rsa)?, addrs, decimal(added)?);
    guard.confirmed_at_s = optional(confirmed).ok()?;
    guard.unlisted_since_s = optional(unlisted).ok()?;
    Some(guard)
}

pub fn decode_guards(input: &[u8]) -> Result<GuardSet, StateError> {
    let mut sample: Vec<Guard> = Vec::new();
    let mut confirmed: Vec<RelayIds> = Vec::new();
    for (number, line) in lines(input, GUARD_HEADER, GUARD_LINES_MAX)? {
        let bad = StateError::BadLine { line: number };
        let (f, count) = fields(line).ok_or(bad)?;
        match (f.first().copied(), count) {
            (Some(b"g"), FIELDS_MAX) if confirmed.is_empty() => {
                sample.push(guard_line(&f).ok_or(bad)?);
                if sample.len() > SAMPLE_MAX as usize {
                    return Err(StateError::Guards(GuardSetError::TooManyGuards));
                }
            }
            (Some(b"c"), 3) => {
                let [_, ed, rsa, ..] = f;
                let entry = ids(ed, rsa).ok_or(bad)?;
                if !sample.iter().any(|g| g.ids == entry) {
                    return Err(StateError::UnknownConfirmed { line: number });
                }
                if confirmed.contains(&entry) {
                    return Err(StateError::DuplicateConfirmed { line: number });
                }
                confirmed.push(entry);
            }
            _ => return Err(bad),
        }
    }
    GuardSet::from_parts(sample, confirmed).map_err(StateError::Guards)
}

pub fn decode_cbt(input: &[u8]) -> Result<Cbt, StateError> {
    let mut times: Vec<u32> = Vec::new();
    for (number, line) in lines(input, CBT_HEADER, TIME_HISTORY_LEN)? {
        let bad = StateError::BadLine { line: number };
        let value = line.strip_prefix(b"t ").and_then(decimal).ok_or(bad)?;
        times.push(u32::try_from(value).map_err(|_| bad)?);
        if times.len() > TIME_HISTORY_LEN {
            return Err(StateError::TooManyLines);
        }
    }
    Cbt::from_times(&times).map_err(|_| StateError::TooManyLines)
}
