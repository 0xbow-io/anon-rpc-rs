use crate::chunked::CHUNK_SIZE_DIGITS_MAX;

use crate::head::is_token_byte;

/// The most header lines `write_request_head` writes.
pub const REQUEST_HEADERS_MAX: usize = 100;

const HEX_DIGITS: &[u8; 16] = b"0123456789ABCDEF";

const _: () = assert!(usize::BITS / 4 <= CHUNK_SIZE_DIGITS_MAX as u32);

/// Why a request head can't be written.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RequestError {
    /// The method is empty or holds a byte that is not a token byte.
    Method,
    /// The target is empty or holds a byte that is not visible ASCII.
    Target,
    /// A header name is empty or holds a byte that is not a token byte.
    HeaderName,
    /// A header value holds a control byte other than a tab, or DEL.
    HeaderValue,
    /// There are more than `REQUEST_HEADERS_MAX` headers.
    TooManyHeaders,
}

/// Appends an HTTP/1.1 request line and header lines, then the empty line that ends the head,
/// to `out`. On an error `out` is as it was.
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

/// Appends `data` as one chunk of a chunked request body; nothing when `data` is empty, since
/// an empty chunk ends the body.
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

/// Appends the last chunk and the empty trailer section that end a chunked request body.
pub fn write_last_chunk(out: &mut Vec<u8>) {
    out.extend_from_slice(b"0\r\n\r\n");
}

const fn is_field_value_byte(byte: u8) -> bool {
    byte == b'\t' || (byte >= b' ' && byte != 0x7f)
}
