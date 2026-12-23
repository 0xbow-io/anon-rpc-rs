use alloc::vec::Vec;

pub const JSON_BYTES_MAX: usize = 1 << 20;
pub const TOKENS_MAX: usize = 1 << 16;
pub const DEPTH_MAX: usize = 16;
pub const FIELDS_MAX: usize = 64;
const ESCAPE_HEX_DIGITS: usize = 4;
const SURROGATES: core::ops::RangeInclusive<u32> = 0xd800..=0xdfff;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JsonError {
    TooLarge,
    NotUtf8,
    TooManyTokens,
    TooDeep,
    BadToken { at: u32 },
    BadShape,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tok<'a> {
    Open(u8),
    Close(u8),
    Colon,
    Comma,
    Str(&'a [u8]),
    Scalar(&'a [u8]),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Expect {
    Value,
    FirstKey,
    Key,
    Colon,
    FirstValue,
    CommaOrClose,
    End,
}

fn at_u32(at: usize) -> u32 {
    u32::try_from(at).unwrap_or(u32::MAX)
}

fn escape_len(input: &[u8], at: usize) -> Option<usize> {
    match input.get(at)? {
        b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't' => Some(1),
        b'u' => {
            let digits = input.get(at + 1..at + 1 + ESCAPE_HEX_DIGITS)?;
            let unit = digits.iter().try_fold(0u32, |unit, digit| {
                char::from(*digit)
                    .to_digit(16)
                    .map(|value| (unit << 4) | value)
            })?;
            (!SURROGATES.contains(&unit)).then_some(1 + ESCAPE_HEX_DIGITS)
        }
        _ => None,
    }
}

fn string_end(input: &[u8], start: usize) -> Option<usize> {
    let mut at = start;
    // Bound: each turn moves past at least one byte of the bounded input.
    while let Some(byte) = input.get(at) {
        match byte {
            b'"' => return Some(at),
            b'\\' => at += 1 + escape_len(input, at + 1)?,
            0..=0x1f => return None,
            _ => at += 1,
        }
    }
    None
}

fn digits(input: &[u8], at: usize) -> usize {
    input
        .get(at..)
        .unwrap_or(&[])
        .iter()
        .take_while(|byte| byte.is_ascii_digit())
        .count()
}

fn number_end(input: &[u8], start: usize) -> Option<usize> {
    let mut at = start + usize::from(input.get(start) == Some(&b'-'));
    match (input.get(at), digits(input, at)) {
        (Some(b'0'), _) => at += 1,
        (_, 0) => return None,
        (_, count) => at += count,
    }
    if input.get(at) == Some(&b'.') {
        let count = digits(input, at + 1);
        if count == 0 {
            return None;
        }
        at += 1 + count;
    }
    if matches!(input.get(at), Some(b'e' | b'E')) {
        at += 1;
        if matches!(input.get(at), Some(b'+' | b'-')) {
            at += 1;
        }
        let count = digits(input, at);
        if count == 0 {
            return None;
        }
        at += count;
    }
    Some(at)
}

fn scalar_end(input: &[u8], start: usize) -> Option<usize> {
    for word in [b"true".as_slice(), b"false", b"null"] {
        if input
            .get(start..)
            .is_some_and(|rest| rest.starts_with(word))
        {
            return Some(start + word.len());
        }
    }
    number_end(input, start)
}

fn next_token(input: &[u8], at: usize) -> Result<(Tok<'_>, usize), JsonError> {
    let bad = JsonError::BadToken { at: at_u32(at) };
    let byte = *input.get(at).ok_or(bad)?;
    Ok(match byte {
        b'{' | b'[' => (Tok::Open(byte), at + 1),
        b'}' | b']' => (Tok::Close(byte), at + 1),
        b':' => (Tok::Colon, at + 1),
        b',' => (Tok::Comma, at + 1),
        b'"' => {
            let end = string_end(input, at + 1).ok_or(bad)?;
            (Tok::Str(input.get(at + 1..end).ok_or(bad)?), end + 1)
        }
        _ => {
            let end = scalar_end(input, at).ok_or(bad)?;
            (Tok::Scalar(input.get(at..end).ok_or(bad)?), end)
        }
    })
}

fn after_value(open: &[u8]) -> Expect {
    if open.is_empty() {
        Expect::End
    } else {
        Expect::CommaOrClose
    }
}

fn step(expect: Expect, tok: Tok<'_>, open: &mut Vec<u8>) -> Result<Expect, JsonError> {
    let in_object = open.last() == Some(&b'}');
    Ok(match (expect, tok) {
        (Expect::Value | Expect::FirstValue, Tok::Open(_)) if open.len() >= DEPTH_MAX => {
            return Err(JsonError::TooDeep);
        }
        (Expect::Value | Expect::FirstValue, Tok::Open(b'{')) => {
            open.push(b'}');
            Expect::FirstKey
        }
        (Expect::Value | Expect::FirstValue, Tok::Open(_)) => {
            open.push(b']');
            Expect::FirstValue
        }
        (Expect::Value | Expect::FirstValue, Tok::Str(_) | Tok::Scalar(_)) => after_value(open),
        (Expect::FirstKey | Expect::Key, Tok::Str(_)) => Expect::Colon,
        (Expect::CommaOrClose, Tok::Comma) if in_object => Expect::Key,
        (Expect::Colon, Tok::Colon) | (Expect::CommaOrClose, Tok::Comma) => Expect::Value,
        (Expect::FirstKey | Expect::FirstValue | Expect::CommaOrClose, Tok::Close(byte))
            if open.last() == Some(&byte) =>
        {
            open.pop();
            after_value(open)
        }
        _ => return Err(JsonError::BadShape),
    })
}

pub fn tokens(input: &[u8]) -> Result<Vec<Tok<'_>>, JsonError> {
    if input.len() > JSON_BYTES_MAX {
        return Err(JsonError::TooLarge);
    }
    core::str::from_utf8(input).map_err(|_| JsonError::NotUtf8)?;
    let mut out = Vec::new();
    let mut open: Vec<u8> = Vec::new();
    let mut expect = Expect::Value;
    let mut at = 0;
    // Bound: each turn consumes at least one byte of the bounded input.
    while at < input.len() {
        if matches!(input.get(at), Some(b' ' | b'\t' | b'\n' | b'\r')) {
            at += 1;
            continue;
        }
        let (tok, next) = next_token(input, at)?;
        expect = step(expect, tok, &mut open)?;
        if out.len() >= TOKENS_MAX {
            return Err(JsonError::TooManyTokens);
        }
        out.push(tok);
        at = next;
    }
    if expect != Expect::End {
        return Err(JsonError::BadShape);
    }
    Ok(out)
}

pub fn skip(tokens: &[Tok<'_>], start: usize) -> Result<usize, JsonError> {
    let mut depth = 0usize;
    for (index, tok) in tokens.iter().enumerate().skip(start) {
        match tok {
            Tok::Open(_) => depth += 1,
            Tok::Close(_) => depth = depth.checked_sub(1).ok_or(JsonError::BadShape)?,
            Tok::Colon | Tok::Comma if depth == 0 => return Err(JsonError::BadShape),
            Tok::Colon | Tok::Comma | Tok::Str(_) | Tok::Scalar(_) => {}
        }
        if depth == 0 {
            return Ok(index + 1);
        }
    }
    Err(JsonError::BadShape)
}

pub fn fields<'a>(tokens: &[Tok<'a>], start: usize) -> Result<Vec<(&'a [u8], usize)>, JsonError> {
    if tokens.get(start) != Some(&Tok::Open(b'{')) {
        return Err(JsonError::BadShape);
    }
    let mut out: Vec<(&'a [u8], usize)> = Vec::new();
    let mut at = start + 1;
    if tokens.get(at) == Some(&Tok::Close(b'}')) {
        return Ok(out);
    }
    for _ in 0..FIELDS_MAX {
        let (Some(Tok::Str(key)), Some(Tok::Colon)) = (tokens.get(at), tokens.get(at + 1)) else {
            return Err(JsonError::BadShape);
        };
        if out.iter().any(|(seen, _)| seen == key) {
            return Err(JsonError::BadShape);
        }
        out.push((key, at + 2));
        at = skip(tokens, at + 2)?;
        match tokens.get(at) {
            Some(Tok::Comma) => at += 1,
            Some(Tok::Close(b'}')) => return Ok(out),
            _ => return Err(JsonError::BadShape),
        }
    }
    Err(JsonError::BadShape)
}

pub fn elements(tokens: &[Tok<'_>], start: usize) -> Result<Vec<usize>, JsonError> {
    if tokens.get(start) != Some(&Tok::Open(b'[')) {
        return Err(JsonError::BadShape);
    }
    let mut out = Vec::new();
    let mut at = start + 1;
    if tokens.get(at) == Some(&Tok::Close(b']')) {
        return Ok(out);
    }
    // Bound: each turn moves past one element of the bounded token list.
    loop {
        out.push(at);
        at = skip(tokens, at)?;
        match tokens.get(at) {
            Some(Tok::Comma) => at += 1,
            Some(Tok::Close(b']')) => return Ok(out),
            _ => return Err(JsonError::BadShape),
        }
    }
}

pub fn field(fields: &[(&[u8], usize)], name: &str) -> Option<usize> {
    fields
        .iter()
        .find(|(key, _)| *key == name.as_bytes())
        .map(|(_, at)| *at)
}
