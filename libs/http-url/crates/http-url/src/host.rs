use alloc::string::String;
use core::net::{Ipv4Addr, Ipv6Addr};

use crate::{HostKind, ParseError};

const IPV4_PARTS: usize = 4;
const IPV6_PIECES: usize = 8;
const IPV6_PIECE_DIGITS: usize = 4;
const IPV6_IPV4_NUMBERS: u8 = 4;
const PUNYCODE_PREFIX: &str = "xn--";

enum Number {
    Valid(u32),
    Overflow,
    Invalid,
}

const ALL_BYTES: usize = 256;
const FORBIDDEN: u8 = 1;
const NEEDS_IDNA: u8 = 2;
const CLASSES: [u8; ALL_BYTES] = classes();

const fn class_of(byte: u8) -> u8 {
    if byte >= 0x80 || byte == b'%' {
        return NEEDS_IDNA;
    }
    let forbidden = byte <= b' '
        || byte == 0x7F
        || matches!(
            byte,
            b'#' | b'/' | b':' | b'<' | b'>' | b'?' | b'@' | b'[' | b'\\' | b']' | b'^' | b'|'
        );
    if forbidden { FORBIDDEN } else { 0 }
}

#[expect(
    clippy::indexing_slicing,
    reason = "a byte indexes a 256-entry table in a const fn, where `get_mut` is unavailable"
)]
const fn classes() -> [u8; ALL_BYTES] {
    let mut table = [0_u8; ALL_BYTES];
    let mut byte: u8 = 0;
    // Bound: `byte` counts up through the 256 byte values once.
    loop {
        table[byte as usize] = class_of(byte);
        if byte == u8::MAX {
            return table;
        }
        byte += 1;
    }
}

fn classes_in(host: &str) -> u8 {
    host.bytes().fold(0, |found, byte| {
        found
            | CLASSES
                .get(usize::from(byte))
                .copied()
                .unwrap_or(NEEDS_IDNA)
    })
}

pub(crate) fn parse(host: &str, serialization: &mut String) -> Result<HostKind, ParseError> {
    if let Some(bracketed) = host.strip_prefix('[') {
        let inner = bracketed.strip_suffix(']').ok_or(ParseError::Ipv6)?;
        let address = parse_ipv6(inner.as_bytes())?;
        serialization.push('[');
        push_ipv6(serialization, address);
        serialization.push(']');
        return Ok(HostKind::Ipv6(address));
    }
    if host.is_empty() {
        return Err(ParseError::Host);
    }
    let found = classes_in(host);
    if found & NEEDS_IDNA != 0 {
        return Err(ParseError::Unsupported);
    }
    if found & FORBIDDEN != 0 {
        return Err(ParseError::Host);
    }
    let start = serialization.len();
    serialization.push_str(host);
    let domain = serialization.get_mut(start..).unwrap_or_default();
    domain.make_ascii_lowercase();
    let domain: &str = domain;
    if domain
        .split('.')
        .any(|label| label.starts_with(PUNYCODE_PREFIX))
    {
        return Err(ParseError::Unsupported);
    }
    if ends_in_a_number(domain) {
        let address = parse_ipv4(domain)?;
        serialization.truncate(start);
        push_ipv4(serialization, address);
        return Ok(HostKind::Ipv4(address));
    }
    Ok(HostKind::Domain)
}

fn push_ipv4(serialization: &mut String, address: Ipv4Addr) {
    for (index, octet) in address.octets().into_iter().enumerate() {
        if index > 0 {
            serialization.push('.');
        }
        crate::parser::push_decimal(serialization, u16::from(octet));
    }
}

fn ends_in_a_number(domain: &str) -> bool {
    let mut labels = domain.rsplit('.');
    let last = labels.next().unwrap_or_default();
    let last = if last.is_empty() {
        match labels.next() {
            Some(label) => label,
            None => return false,
        }
    } else {
        last
    };
    if !last.is_empty() && last.bytes().all(|byte| byte.is_ascii_digit()) {
        return true;
    }
    !matches!(parse_ipv4_number(last), Number::Invalid)
}

fn parse_ipv4_number(part: &str) -> Number {
    if part.is_empty() {
        return Number::Invalid;
    }
    let (digits, radix) =
        if let Some(hex) = part.strip_prefix("0x").or_else(|| part.strip_prefix("0X")) {
            (hex, 16)
        } else if part.len() >= 2
            && let Some(octal) = part.strip_prefix('0')
        {
            (octal, 8)
        } else {
            (part, 10)
        };
    if !digits.chars().all(|digit| digit.is_digit(radix)) {
        return Number::Invalid;
    }
    let mut value: u32 = 0;
    for digit in digits.chars() {
        let digit = digit.to_digit(radix).unwrap_or_default();
        match value
            .checked_mul(radix)
            .and_then(|value| value.checked_add(digit))
        {
            Some(next) => value = next,
            None => return Number::Overflow,
        }
    }
    Number::Valid(value)
}

fn parse_ipv4(domain: &str) -> Result<Ipv4Addr, ParseError> {
    let trimmed = domain.strip_suffix('.').unwrap_or(domain);
    let mut numbers = [0_u32; IPV4_PARTS];
    let mut count: usize = 0;
    for part in trimmed.split('.') {
        let Some(slot) = numbers.get_mut(count) else {
            return Err(ParseError::Ipv4);
        };
        match parse_ipv4_number(part) {
            Number::Valid(number) => *slot = number,
            Number::Overflow | Number::Invalid => return Err(ParseError::Ipv4),
        }
        count += 1;
    }
    assert!((1..=IPV4_PARTS).contains(&count));
    let (leading, last) = numbers.split_at(count - 1);
    let last = last.first().copied().unwrap_or_default();
    let leading_bits = 8 * u32::try_from(leading.len()).unwrap_or(u32::MAX);
    if u64::from(last) >= 1_u64 << (32 - leading_bits) {
        return Err(ParseError::Ipv4);
    }
    let mut address = last;
    for (index, &number) in leading.iter().enumerate() {
        let octet = u8::try_from(number).map_err(|_| ParseError::Ipv4)?;
        let shift = 8 * (3 - u32::try_from(index).unwrap_or(3));
        address |= u32::from(octet) << shift;
    }
    Ok(Ipv4Addr::from(address))
}

fn hex_value(byte: Option<&u8>) -> Option<u16> {
    byte.and_then(|&byte| char::from(byte).to_digit(16))
        .and_then(|digit| u16::try_from(digit).ok())
}

fn decimal_value(byte: Option<&u8>) -> Option<u16> {
    byte.filter(|byte| byte.is_ascii_digit())
        .map(|&byte| u16::from(byte - b'0'))
}

struct Ipv6Reader<'a> {
    bytes: &'a [u8],
    index: usize,
    pieces: [u16; IPV6_PIECES],
    piece: usize,
    compress: Option<usize>,
}

impl Ipv6Reader<'_> {
    fn byte(&self) -> Option<u8> {
        self.bytes.get(self.index).copied()
    }

    fn at_end(&self) -> bool {
        self.index >= self.bytes.len()
    }

    fn set_piece(&mut self, value: u16) -> Result<(), ParseError> {
        let slot = self.pieces.get_mut(self.piece).ok_or(ParseError::Ipv6)?;
        *slot = value;
        Ok(())
    }

    fn read_pieces(&mut self) -> Result<bool, ParseError> {
        // Bound: each pass consumes at least one byte or returns, and `piece` reaches 8 at most.
        while !self.at_end() {
            if self.piece == IPV6_PIECES {
                return Err(ParseError::Ipv6);
            }
            if self.byte() == Some(b':') {
                if self.compress.is_some() {
                    return Err(ParseError::Ipv6);
                }
                self.index += 1;
                self.piece += 1;
                self.compress = Some(self.piece);
                continue;
            }
            let start = self.index;
            let mut value: u16 = 0;
            for _ in 0..IPV6_PIECE_DIGITS {
                let Some(digit) = hex_value(self.bytes.get(self.index)) else {
                    break;
                };
                value = (value << 4) | digit;
                self.index += 1;
            }
            match self.byte() {
                None => {}
                Some(b'.') => {
                    if self.index == start || self.piece > IPV6_PIECES - 2 {
                        return Err(ParseError::Ipv6);
                    }
                    self.index = start;
                    return Ok(true);
                }
                Some(b':') => {
                    self.index += 1;
                    if self.at_end() {
                        return Err(ParseError::Ipv6);
                    }
                }
                Some(_) => return Err(ParseError::Ipv6),
            }
            self.set_piece(value)?;
            self.piece += 1;
        }
        Ok(false)
    }

    fn read_ipv4(&mut self) -> Result<(), ParseError> {
        let mut numbers_seen: u8 = 0;
        // Bound: each pass consumes at least one digit or returns, and at most four numbers fit.
        while !self.at_end() {
            if numbers_seen > 0 {
                if numbers_seen < IPV6_IPV4_NUMBERS && self.byte() == Some(b'.') {
                    self.index += 1;
                } else {
                    return Err(ParseError::Ipv6);
                }
            }
            let number = self.read_ipv4_number()?;
            let current = self
                .pieces
                .get(self.piece)
                .copied()
                .ok_or(ParseError::Ipv6)?;
            self.set_piece((current << 8) | number)?;
            numbers_seen += 1;
            if numbers_seen == 2 || numbers_seen == 4 {
                self.piece += 1;
            }
        }
        if numbers_seen == IPV6_IPV4_NUMBERS {
            Ok(())
        } else {
            Err(ParseError::Ipv6)
        }
    }

    fn read_ipv4_number(&mut self) -> Result<u16, ParseError> {
        let mut number: Option<u16> = None;
        // Bound: each pass consumes one digit, and the value passes 255 within four digits.
        while let Some(digit) = decimal_value(self.bytes.get(self.index)) {
            number = match number {
                None => Some(digit),
                Some(0) => return Err(ParseError::Ipv6),
                Some(value) => {
                    let value = value * 10 + digit;
                    if value > 255 {
                        return Err(ParseError::Ipv6);
                    }
                    Some(value)
                }
            };
            self.index += 1;
        }
        number.ok_or(ParseError::Ipv6)
    }

    fn finish(mut self) -> Result<Ipv6Addr, ParseError> {
        if !self.at_end() {
            return Err(ParseError::Ipv6);
        }
        match self.compress {
            Some(compress) => {
                assert!(compress <= self.piece && self.piece <= IPV6_PIECES);
                let moved = self.piece - compress;
                for offset in 0..moved {
                    self.pieces
                        .swap(IPV6_PIECES - 1 - offset, self.piece - 1 - offset);
                }
            }
            None if self.piece != IPV6_PIECES => return Err(ParseError::Ipv6),
            None => {}
        }
        Ok(Ipv6Addr::from(self.pieces))
    }
}

fn parse_ipv6(bytes: &[u8]) -> Result<Ipv6Addr, ParseError> {
    let mut reader = Ipv6Reader {
        bytes,
        index: 0,
        pieces: [0; IPV6_PIECES],
        piece: 0,
        compress: None,
    };
    if bytes.len() < 2 {
        return Err(ParseError::Ipv6);
    }
    if bytes.first() == Some(&b':') {
        if bytes.get(1) != Some(&b':') {
            return Err(ParseError::Ipv6);
        }
        reader.index = 2;
        reader.piece = 1;
        reader.compress = Some(1);
    }
    if reader.read_pieces()? {
        if reader.piece > IPV6_PIECES - 2 {
            return Err(ParseError::Ipv6);
        }
        reader.read_ipv4()?;
    }
    reader.finish()
}

fn longest_zero_run(pieces: &[u16; IPV6_PIECES]) -> Option<(usize, usize)> {
    let mut longest: Option<(usize, usize)> = None;
    let mut start: Option<usize> = None;
    for index in 0..=IPV6_PIECES {
        let zero = pieces.get(index) == Some(&0);
        match (zero, start) {
            (true, None) => start = Some(index),
            (false, Some(run_start)) => {
                let length = index - run_start;
                if length >= 2 && longest.is_none_or(|(s, e)| length > e - s) {
                    longest = Some((run_start, index));
                }
                start = None;
            }
            _ => {}
        }
    }
    longest
}

fn push_ipv6(serialization: &mut String, address: Ipv6Addr) {
    let pieces = address.segments();
    let run = longest_zero_run(&pieces);
    for (index, piece) in pieces.iter().enumerate() {
        if let Some((start, end)) = run {
            if index == start {
                serialization.push_str(if index == 0 { "::" } else { ":" });
                continue;
            }
            if index > start && index < end {
                continue;
            }
        }
        push_hex(serialization, *piece);
        if index < IPV6_PIECES - 1 {
            serialization.push(':');
        }
    }
}

fn push_hex(serialization: &mut String, value: u16) {
    let mut started = false;
    for shift in [12_u16, 8, 4, 0] {
        let nibble = (value >> shift) & 0x0F;
        if nibble != 0 || started || shift == 0 {
            started = true;
            let digit = char::from_digit(u32::from(nibble), 16).unwrap_or('0');
            serialization.push(digit);
        }
    }
}
