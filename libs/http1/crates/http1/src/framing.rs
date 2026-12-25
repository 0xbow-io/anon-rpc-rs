use crate::head::{HeadError, ResponseHead};

pub const CONTENT_LENGTH_MAX: u64 = u64::MAX - 2;

const _: () = assert!(CONTENT_LENGTH_MAX < u64::MAX);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BodyFraming {
    Empty,
    Length(u64),
    Chunked,
    UntilClose,
}

pub fn framing(
    parsed: &ResponseHead,
    request_is_head: bool,
) -> Result<(BodyFraming, bool), HeadError> {
    let body = match parsed.status {
        101 => return Ok((BodyFraming::Empty, false)),
        100..=199 | 204 | 304 => BodyFraming::Empty,
        _ if request_is_head => BodyFraming::Empty,
        _ => body_framing(parsed)?,
    };
    Ok((body, body != BodyFraming::UntilClose && keeps_alive(parsed)))
}

fn body_framing(parsed: &ResponseHead) -> Result<BodyFraming, HeadError> {
    if let Some(last) = last_index(parsed, b"transfer-encoding") {
        if parsed.minor_version == 0 {
            return Err(HeadError::TransferEncoding);
        }
        return Ok(if ends_chunked(parsed.value_at(last)) {
            BodyFraming::Chunked
        } else {
            BodyFraming::UntilClose
        });
    }
    match content_length(parsed)? {
        Some(length) if length > CONTENT_LENGTH_MAX => Err(HeadError::TooLarge),
        Some(length) => Ok(BodyFraming::Length(length)),
        None => Ok(BodyFraming::UntilClose),
    }
}

fn last_index(parsed: &ResponseHead, name: &[u8]) -> Option<usize> {
    let mut last = None;
    let mut at = 0;
    // Bound: each turn reads one of the head's fields.
    while at < parsed.header_count() {
        if parsed.name_is(at, name) {
            last = Some(at);
        }
        at += 1;
    }
    last
}

fn content_length(parsed: &ResponseHead) -> Result<Option<u64>, HeadError> {
    let mut length = None;
    let mut at = 0;
    // Bound: each turn reads one of the head's fields.
    while at < parsed.header_count() {
        if parsed.name_is(at, b"content-length") {
            length = value_length(parsed.value_at(at), length)?;
        }
        at += 1;
    }
    Ok(length)
}

fn value_length(value: &[u8], seen: Option<u64>) -> Result<Option<u64>, HeadError> {
    if !is_text(value) {
        return Err(HeadError::ContentLength);
    }
    let mut length = seen;
    let mut start = 0;
    // Bound: each turn reads one comma-separated item, and `start` passes the item's end.
    loop {
        let end = item_end(value, start);
        let item = decimal(trim_ows(value, start, end)).ok_or(HeadError::ContentLength)?;
        if let Some(seen) = length
            && seen != item
        {
            return Err(HeadError::ContentLength);
        }
        length = Some(item);
        if end >= value.len() {
            return Ok(length);
        }
        start = end + 1;
    }
}

fn keeps_alive(parsed: &ResponseHead) -> bool {
    let mut keep_alive = parsed.minor_version == 1;
    let mut close = false;
    let mut at = 0;
    // Bound: each turn reads one of the head's fields.
    while at < parsed.header_count() {
        if parsed.name_is(at, b"connection") {
            if close || lists(parsed.value_at(at), b"close") {
                close = true;
                keep_alive = false;
            } else if !keep_alive {
                keep_alive = lists(parsed.value_at(at), b"keep-alive");
            }
        }
        at += 1;
    }
    keep_alive
}

fn is_text(value: &[u8]) -> bool {
    let mut at = 0;
    // Bound: each turn reads one byte of `value`.
    while let Some(&byte) = value.get(at) {
        if !matches!(byte, b'\t' | b' '..=b'~') {
            return false;
        }
        at += 1;
    }
    true
}

fn item_end(value: &[u8], start: usize) -> usize {
    let mut at = start;
    // Bound: each turn reads one byte of `value`.
    while let Some(&byte) = value.get(at) {
        if byte == b',' {
            break;
        }
        at += 1;
    }
    at
}

const fn is_ows(byte: u8) -> bool {
    byte == b' ' || byte == b'\t'
}

fn ows_at(value: &[u8], at: usize) -> bool {
    match value.get(at) {
        Some(&byte) => is_ows(byte),
        None => false,
    }
}

fn trim_ows(value: &[u8], start: usize, end: usize) -> &[u8] {
    let mut first = start;
    // Bound: each turn moves `first` one byte on, up to `end`.
    while first < end && ows_at(value, first) {
        first += 1;
    }
    let mut last = end;
    // Bound: each turn moves `last` one byte back, down to `first`.
    while last > first && ows_at(value, last - 1) {
        last -= 1;
    }
    value.get(first..last).unwrap_or_default()
}

fn decimal(digits: &[u8]) -> Option<u64> {
    if digits.is_empty() {
        return None;
    }
    let mut value: u64 = 0;
    let mut at = 0;
    // Bound: each turn reads one byte of `digits`.
    while let Some(&byte) = digits.get(at) {
        let digit = byte.wrapping_sub(b'0');
        if digit > 9 {
            return None;
        }
        value = value.checked_mul(10)?.checked_add(u64::from(digit))?;
        at += 1;
    }
    Some(value)
}

fn eq_ignore_case(item: &[u8], lowercase: &[u8]) -> bool {
    if item.len() != lowercase.len() {
        return false;
    }
    let mut at = 0;
    // Bound: each turn reads one byte of `item`.
    while let Some(&byte) = item.get(at) {
        match lowercase.get(at) {
            Some(&wanted) if wanted == byte.to_ascii_lowercase() => {}
            _ => return false,
        }
        at += 1;
    }
    true
}

fn lists(value: &[u8], token: &[u8]) -> bool {
    if !is_text(value) {
        return false;
    }
    let mut start = 0;
    // Bound: each turn reads one comma-separated item, and `start` passes the item's end.
    loop {
        let end = item_end(value, start);
        if eq_ignore_case(trim_ows(value, start, end), token) {
            return true;
        }
        if end >= value.len() {
            return false;
        }
        start = end + 1;
    }
}

fn ends_chunked(value: &[u8]) -> bool {
    if !is_text(value) {
        return false;
    }
    let mut start = 0;
    let mut at = 0;
    // Bound: each turn reads one byte of `value`.
    while let Some(&byte) = value.get(at) {
        at += 1;
        if byte == b',' {
            start = at;
        }
    }
    eq_ignore_case(trim_ows(value, start, value.len()), b"chunked")
}
