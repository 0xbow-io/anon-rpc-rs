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

const HEX_DIGITS: &[u8; 16] = b"0123456789ABCDEF";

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
    if method.is_empty() || !method.bytes().all(is_token_byte) {
        return Err(RequestError::Method);
    }
    if target.is_empty() || !target.bytes().all(|byte| byte.is_ascii_graphic()) {
        return Err(RequestError::Target);
    }
    if headers.len() > REQUEST_HEADERS_MAX {
        return Err(RequestError::TooManyHeaders);
    }
    for (name, value) in headers {
        if name.is_empty() || !name.bytes().all(is_token_byte) {
            return Err(RequestError::HeaderName);
        }
        if !value.iter().copied().all(is_field_value_byte) {
            return Err(RequestError::HeaderValue);
        }
    }
    out.extend_from_slice(method.as_bytes());
    out.push(b' ');
    out.extend_from_slice(target.as_bytes());
    out.extend_from_slice(b" HTTP/1.1\r\n");
    for (name, value) in headers {
        out.extend_from_slice(name.as_bytes());
        out.extend_from_slice(b": ");
        out.extend_from_slice(value);
        out.extend_from_slice(b"\r\n");
    }
    out.extend_from_slice(b"\r\n");
    Ok(())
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
    let length = data.len();
    let mut digits: u8 = 0;
    for place in (0..usize::BITS / 4).rev() {
        let nibble = (length >> (place * 4)) & 0xf;
        if digits > 0 || nibble != 0 {
            out.extend(HEX_DIGITS.get(nibble));
            digits += 1;
        }
    }
    assert!(digits > 0, "a chunk of data has a size digit");
    assert!(
        digits <= CHUNK_SIZE_DIGITS_MAX,
        "the decoder reads every size this writes"
    );
    out.extend_from_slice(b"\r\n");
    out.extend_from_slice(data);
    out.extend_from_slice(b"\r\n");
}

pub fn write_last_chunk(out: &mut Vec<u8>) {
    out.extend_from_slice(b"0\r\n\r\n");
}

const fn is_field_value_byte(byte: u8) -> bool {
    byte == b'\t' || (byte >= b' ' && byte != 0x7f)
}
