use crate::error::Syntax;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Refusal {
    pub code: Syntax,
    pub at: usize,
    pub peeked: bool,
}

const fn stopped(code: Syntax, at: usize) -> Refusal {
    Refusal {
        code,
        at,
        peeked: false,
    }
}

const fn peeked(code: Syntax, at: usize) -> Refusal {
    Refusal {
        code,
        at,
        peeked: true,
    }
}

#[inline]
pub(crate) fn blank_end(src: &[u8], mut at: usize) -> usize {
    // Bound: each pass moves one byte through `src`.
    while let Some(&byte) = src.get(at) {
        if !matches!(byte, b' ' | b'\n' | b'\t' | b'\r') {
            break;
        }
        at += 1;
    }
    at
}

#[inline]
pub(crate) fn digits_end(src: &[u8], mut at: usize) -> usize {
    // Bound: each pass moves one byte through `src`.
    while let Some(&byte) = src.get(at) {
        if !byte.is_ascii_digit() {
            break;
        }
        at += 1;
    }
    at
}

#[inline]
pub(crate) fn digits(src: &[u8], mut at: usize, mut value: u64) -> (u64, usize, bool) {
    // Bound: each pass moves one byte through `src`.
    while let Some(&digit @ b'0'..=b'9') = src.get(at) {
        let digit = u64::from(digit - b'0');
        if value >= u64::MAX / 10 && (value > u64::MAX / 10 || digit > u64::MAX % 10) {
            return (value, at, true);
        }
        value = value * 10 + digit;
        at += 1;
    }
    (value, at, false)
}

pub(crate) const DECIMAL_MAX: usize = 20;

#[inline]
#[expect(
    clippy::indexing_slicing,
    clippy::cast_possible_truncation,
    reason = "Lean: `decimal_spec` proves every index in range and that each cast keeps its value"
)]
pub(crate) fn decimal(mut value: u64) -> ([u8; DECIMAL_MAX], usize) {
    let mut text = [b'0'; DECIMAL_MAX];
    let mut start = DECIMAL_MAX;
    // Bound: each pass takes two of the at most `DECIMAL_MAX` digits.
    while value >= 100 {
        let pair = (value % 100) as u8;
        value /= 100;
        start -= 2;
        text[start] = b'0' + pair / 10;
        text[start + 1] = b'0' + pair % 10;
    }
    let pair = value as u8;
    start -= 1;
    text[start] = b'0' + pair % 10;
    if pair >= 10 {
        start -= 1;
        text[start] = b'0' + pair / 10;
    }
    (text, start)
}

pub(crate) fn number_end(src: &[u8], at: usize) -> Result<usize, Refusal> {
    let at = integer_end(src, at)?;
    let at = fraction_end(src, at)?;
    exponent_end(src, at)
}

#[inline]
fn integer_end(src: &[u8], at: usize) -> Result<usize, Refusal> {
    let Some(&first) = src.get(at) else {
        return Err(stopped(Syntax::InvalidNumber, at));
    };
    match first {
        b'0' => match src.get(at + 1) {
            Some(b'0'..=b'9') => Err(peeked(Syntax::InvalidNumber, at + 1)),
            _ => Ok(at + 1),
        },
        b'1'..=b'9' => Ok(digits_end(src, at + 1)),
        _ => Err(stopped(Syntax::InvalidNumber, at + 1)),
    }
}

#[inline]
fn fraction_end(src: &[u8], at: usize) -> Result<usize, Refusal> {
    let Some(b'.') = src.get(at) else {
        return Ok(at);
    };
    let end = digits_end(src, at + 1);
    if end == at + 1 {
        return Err(peeked(Syntax::InvalidNumber, end));
    }
    Ok(end)
}

#[inline]
fn exponent_end(src: &[u8], at: usize) -> Result<usize, Refusal> {
    let Some(b'e' | b'E') = src.get(at) else {
        return Ok(at);
    };
    let mut at = at + 1;
    if let Some(b'+' | b'-') = src.get(at) {
        at += 1;
    }
    match src.get(at) {
        Some(b'0'..=b'9') => Ok(digits_end(src, at + 1)),
        Some(_) => Err(stopped(Syntax::InvalidNumber, at + 1)),
        None => Err(stopped(Syntax::InvalidNumber, at)),
    }
}

#[inline]
pub(crate) fn first_escape(word: [u8; 8]) -> Option<usize> {
    const ONES: u64 = u64::MAX / 255;
    const HIGH: u64 = ONES << 7;
    let chars = u64::from_le_bytes(word);
    let control = chars.wrapping_sub(ONES * 0x20) & !chars;
    let quote = chars ^ (ONES * 0x22);
    let quote = quote.wrapping_sub(ONES) & !quote;
    let backslash = chars ^ (ONES * 0x5C);
    let backslash = backslash.wrapping_sub(ONES) & !backslash;
    let found = (control | quote | backslash) & HIGH;
    if found == 0 {
        return None;
    }
    Some(found.trailing_zeros() as usize / 8)
}

#[inline]
fn escape_in_words(src: &[u8], mut at: usize) -> (usize, bool) {
    // Bound: each pass moves 8 bytes through `src` or returns.
    while let Some(chunk) = src.get(at..at + 8) {
        let mut word = [0_u8; 8];
        word.copy_from_slice(chunk);
        if let Some(first) = first_escape(word) {
            return (at + first, true);
        }
        at += 8;
    }
    (at, false)
}

#[inline]
const fn is_escaped(byte: u8) -> bool {
    matches!(byte, 0..=0x1F | b'"' | b'\\')
}

#[inline]
pub(crate) fn escape_at(src: &[u8], at: usize) -> usize {
    let (mut at, found) = escape_in_words(src, at);
    if found {
        return at;
    }
    // Bound: each pass moves one byte through `src` or returns.
    while let Some(&byte) = src.get(at) {
        if is_escaped(byte) {
            return at;
        }
        at += 1;
    }
    at
}

#[inline]
fn hex_escape(src: &[u8], at: usize) -> Result<u32, Refusal> {
    let (Some(&a), Some(&b), Some(&c), Some(&d)) = (
        src.get(at),
        src.get(at + 1),
        src.get(at + 2),
        src.get(at + 3),
    ) else {
        return Err(stopped(Syntax::EofWhileParsingString, src.len()));
    };
    let digits = (
        ct_hex::nibble(a),
        ct_hex::nibble(b),
        ct_hex::nibble(c),
        ct_hex::nibble(d),
    );
    match digits {
        (Some(a), Some(b), Some(c), Some(d)) => {
            Ok(u32::from(a) * 0x1000 + u32::from(b) * 0x100 + u32::from(c) * 0x10 + u32::from(d))
        }
        _ => Err(stopped(Syntax::InvalidEscape, at + 4)),
    }
}

#[inline]
pub(crate) fn escape(src: &[u8], at: usize) -> Result<(u32, usize), Refusal> {
    let Some(&kind) = src.get(at) else {
        return Err(stopped(Syntax::EofWhileParsingString, at));
    };
    let point = match kind {
        b'"' | b'\\' | b'/' => u32::from(kind),
        b'b' => 0x8,
        b'f' => 0xC,
        b'n' => 0xA,
        b'r' => 0xD,
        b't' => 0x9,
        b'u' => return unicode_escape(src, at + 1),
        _ => return Err(stopped(Syntax::InvalidEscape, at + 1)),
    };
    Ok((point, at + 1))
}

#[inline]
fn unicode_escape(src: &[u8], at: usize) -> Result<(u32, usize), Refusal> {
    let high = hex_escape(src, at)?;
    let at = at + 4;
    match high {
        0xD800..=0xDBFF => {}
        0xDC00..=0xDFFF => return Err(stopped(Syntax::LoneLeadingSurrogateInHexEscape, at)),
        _ => return Ok((high, at)),
    }
    match src.get(at) {
        Some(b'\\') => {}
        Some(_) => return Err(stopped(Syntax::UnexpectedEndOfHexEscape, at + 1)),
        None => return Err(stopped(Syntax::EofWhileParsingString, at)),
    }
    match src.get(at + 1) {
        Some(b'u') => {}
        Some(_) => return Err(stopped(Syntax::UnexpectedEndOfHexEscape, at + 2)),
        None => return Err(stopped(Syntax::EofWhileParsingString, at + 1)),
    }
    let low = hex_escape(src, at + 2)?;
    match low {
        0xDC00..=0xDFFF => {
            let point = (high - 0xD800) * 0x400 + (low - 0xDC00) + 0x1_0000;
            Ok((point, at + 6))
        }
        _ => Err(stopped(Syntax::LoneLeadingSurrogateInHexEscape, at + 6)),
    }
}

pub(crate) fn string_end(src: &[u8], mut at: usize) -> Result<usize, Refusal> {
    // Bound: each pass moves at least one byte through `src` or returns.
    loop {
        at = escape_at(src, at);
        match src.get(at) {
            None => return Err(stopped(Syntax::EofWhileParsingString, at)),
            Some(b'"') => return Ok(at + 1),
            Some(b'\\') => at = skip_escape(src, at + 1)?,
            Some(_) => return Err(stopped(Syntax::ControlCharacterWhileParsingString, at)),
        }
    }
}

fn skip_escape(src: &[u8], at: usize) -> Result<usize, Refusal> {
    match src.get(at) {
        None => Err(stopped(Syntax::EofWhileParsingString, at)),
        Some(b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't') => Ok(at + 1),
        Some(b'u') => {
            hex_escape(src, at + 1)?;
            Ok(at + 5)
        }
        Some(_) => Err(stopped(Syntax::InvalidEscape, at + 1)),
    }
}

#[inline]
pub(crate) fn literal_end(src: &[u8], mut at: usize, rest: &[u8]) -> Result<usize, Refusal> {
    let mut read = 0;
    // Bound: each pass reads one byte of `rest`.
    while let Some(&expected) = rest.get(read) {
        let Some(&byte) = src.get(at) else {
            return Err(stopped(Syntax::EofWhileParsingValue, at));
        };
        at += 1;
        if byte != expected {
            return Err(stopped(Syntax::ExpectedSomeIdent, at));
        }
        read += 1;
    }
    Ok(at)
}

fn scalar_end(src: &[u8], at: usize, first: u8) -> Result<usize, Refusal> {
    match first {
        b'"' => string_end(src, at + 1),
        b'-' => number_end(src, at + 1),
        b'0'..=b'9' => number_end(src, at),
        b'n' => literal_end(src, at + 1, b"ull"),
        b't' => literal_end(src, at + 1, b"rue"),
        b'f' => literal_end(src, at + 1, b"alse"),
        _ => Err(peeked(Syntax::ExpectedSomeValue, at)),
    }
}

fn name_end(src: &[u8], at: usize) -> Result<usize, Refusal> {
    let at = blank_end(src, at);
    let at = match src.get(at) {
        Some(b'"') => string_end(src, at + 1)?,
        Some(_) => return Err(peeked(Syntax::KeyMustBeAString, at)),
        None => return Err(peeked(Syntax::EofWhileParsingObject, at)),
    };
    let at = blank_end(src, at);
    match src.get(at) {
        Some(b':') => Ok(at + 1),
        Some(_) => Err(peeked(Syntax::ExpectedColon, at)),
        None => Err(peeked(Syntax::EofWhileParsingObject, at)),
    }
}

const TOP: u8 = 0;

fn next_value(
    src: &[u8],
    mut at: usize,
    mut open: u8,
    mut first: bool,
    outer: &mut Vec<u8>,
) -> Result<(u8, usize), Refusal> {
    // Bound: each pass moves at least one byte through `src` or returns.
    while open != TOP {
        at = blank_end(src, at);
        let Some(&byte) = src.get(at) else {
            return Err(peeked(
                if open == b'[' {
                    Syntax::EofWhileParsingList
                } else {
                    Syntax::EofWhileParsingObject
                },
                at,
            ));
        };
        let closes = if open == b'[' { b']' } else { b'}' };
        if byte == closes {
            at += 1;
            open = outer.pop().unwrap_or(TOP);
            first = false;
        } else if first {
            return Ok((open, at));
        } else if byte == b',' {
            return Ok((open, at + 1));
        } else {
            return Err(peeked(
                if open == b'[' {
                    Syntax::ExpectedListCommaOrEnd
                } else {
                    Syntax::ExpectedObjectCommaOrEnd
                },
                at,
            ));
        }
    }
    Ok((TOP, at))
}

pub(crate) fn value_end(src: &[u8], mut at: usize) -> Result<usize, Refusal> {
    let mut open = TOP;
    let mut outer: Vec<u8> = Vec::new();
    // Bound: each pass moves at least one byte through `src` or returns.
    loop {
        at = blank_end(src, at);
        let Some(&byte) = src.get(at) else {
            return Err(peeked(Syntax::EofWhileParsingValue, at));
        };
        let opens = matches!(byte, b'[' | b'{');
        if opens {
            if open != TOP {
                assert!(outer.len() < at, "a skipped container opened no text");
                outer.push(open);
            }
            open = byte;
            at += 1;
        } else {
            at = scalar_end(src, at, byte)?;
        }
        (open, at) = next_value(src, at, open, opens, &mut outer)?;
        if open == TOP {
            return Ok(at);
        }
        if open == b'{' {
            at = name_end(src, at)?;
        }
    }
}

#[cfg(kani)]
mod proofs;
