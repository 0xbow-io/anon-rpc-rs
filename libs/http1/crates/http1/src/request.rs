use crate::chunked::CHUNK_SIZE_DIGITS_MAX;

use crate::head::is_token_byte;

pub const REQUEST_HEADERS_MAX: usize = 100;

pub const SET_BY_CLIENT: [&str; 10] = [
    "host",
    "connection",
    "content-length",
    "transfer-encoding",
    "keep-alive",
    "te",
    "trailer",
    "upgrade",
    "proxy-connection",
    "expect",
];

const HEX_DIGITS: [u8; 16] = *b"0123456789ABCDEF";

const HEX_PLACES: usize = (usize::BITS / 4) as usize;

const _: () = assert!(usize::BITS / 4 <= CHUNK_SIZE_DIGITS_MAX as u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RequestError {
    Method,
    Target,
    HeaderName,
    HeaderValue,
    TooManyHeaders,
}

pub fn write_request_head(
    out: &mut Vec<u8>,
    method: &str,
    target: &str,
    headers: &[(&str, &[u8])],
) -> Result<(), RequestError> {
    if method.is_empty() || !all_token(method.as_bytes()) {
        return Err(RequestError::Method);
    }
    if target.is_empty() || !all_graphic(target.as_bytes()) {
        return Err(RequestError::Target);
    }
    if headers.len() > REQUEST_HEADERS_MAX {
        return Err(RequestError::TooManyHeaders);
    }
    check_fields(headers)?;
    out.extend_from_slice(method.as_bytes());
    out.push(b' ');
    out.extend_from_slice(target.as_bytes());
    out.extend_from_slice(b" HTTP/1.1\r\n");
    write_fields(out, headers);
    out.extend_from_slice(b"\r\n");
    Ok(())
}

trait FieldLine {
    fn name(&self) -> &str;
    fn value(&self) -> &[u8];
}

impl FieldLine for (&str, &[u8]) {
    fn name(&self) -> &str {
        self.0
    }

    fn value(&self) -> &[u8] {
        self.1
    }
}

fn check_fields<F: FieldLine>(headers: &[F]) -> Result<(), RequestError> {
    let mut at = 0;
    // Bound: each turn checks one of the at most `REQUEST_HEADERS_MAX` header lines.
    while let Some(field) = headers.get(at) {
        check_field(field.name(), field.value())?;
        at += 1;
    }
    Ok(())
}

fn write_fields<F: FieldLine>(out: &mut Vec<u8>, headers: &[F]) {
    let mut at = 0;
    // Bound: each turn writes one of the at most `REQUEST_HEADERS_MAX` header lines.
    while let Some(field) = headers.get(at) {
        out.extend_from_slice(field.name().as_bytes());
        out.extend_from_slice(b": ");
        out.extend_from_slice(field.value());
        out.extend_from_slice(b"\r\n");
        at += 1;
    }
}

fn check_field(name: &str, value: &[u8]) -> Result<(), RequestError> {
    if name.is_empty() || !all_token(name.as_bytes()) {
        return Err(RequestError::HeaderName);
    }
    if !all_field_value(value) {
        return Err(RequestError::HeaderValue);
    }
    Ok(())
}

fn all_token(bytes: &[u8]) -> bool {
    let mut at = 0;
    // Bound: each turn reads one byte of `bytes`.
    while let Some(&byte) = bytes.get(at) {
        if !is_token_byte(byte) {
            return false;
        }
        at += 1;
    }
    true
}

fn all_graphic(bytes: &[u8]) -> bool {
    let mut at = 0;
    // Bound: each turn reads one byte of `bytes`.
    while let Some(&byte) = bytes.get(at) {
        if !byte.is_ascii_graphic() {
            return false;
        }
        at += 1;
    }
    true
}

fn all_field_value(bytes: &[u8]) -> bool {
    let mut at = 0;
    // Bound: each turn reads one byte of `bytes`.
    while let Some(&byte) = bytes.get(at) {
        if !is_field_value_byte(byte) {
            return false;
        }
        at += 1;
    }
    true
}

pub fn set_by_client(name: &str) -> bool {
    SET_BY_CLIENT
        .iter()
        .any(|field| name.eq_ignore_ascii_case(field))
}

pub fn write_chunk(out: &mut Vec<u8>, data: &[u8]) {
    if data.is_empty() {
        return;
    }
    let mut line = [b'\r'; HEX_PLACES + 2];
    let mut start = HEX_PLACES;
    let mut rest = data.len();
    // Bound: each turn writes one of the at most `HEX_PLACES` nibbles of the length.
    while rest > 0 && start > 0 {
        start -= 1;
        if let Some(slot) = line.get_mut(start)
            && let Some(&digit) = HEX_DIGITS.get(rest & 0xf)
        {
            *slot = digit;
        }
        rest >>= 4;
    }
    let digits = HEX_PLACES - start;
    assert!(digits > 0, "a chunk of data has a size digit");
    assert!(
        digits <= usize::from(CHUNK_SIZE_DIGITS_MAX),
        "the decoder reads every size this writes"
    );
    if let Some(slot) = line.get_mut(HEX_PLACES + 1) {
        *slot = b'\n';
    }
    out.extend_from_slice(line.get(start..).unwrap_or_default());
    out.extend_from_slice(data);
    out.extend_from_slice(b"\r\n");
}

pub fn write_last_chunk(out: &mut Vec<u8>) {
    out.extend_from_slice(b"0\r\n\r\n");
}

const fn is_field_value_byte(byte: u8) -> bool {
    byte == b'\t' || (byte >= b' ' && byte != 0x7f)
}
