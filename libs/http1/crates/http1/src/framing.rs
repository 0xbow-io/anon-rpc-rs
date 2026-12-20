use crate::head::{HeadError, ResponseHead};

/// The largest `Content-Length` hyper takes: it keeps the two values above for its own use.
pub const CONTENT_LENGTH_MAX: u64 = u64::MAX - 2;

const _: () = assert!(CONTENT_LENGTH_MAX < u64::MAX);

/// How a response's body ends.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BodyFraming {
    /// The response has no body.
    Empty,
    /// The body is this many bytes.
    Length(u64),
    /// The body is in the chunked coding, which `ChunkedDecoder` reads.
    Chunked,
    /// The body is every byte until the server closes the connection.
    UntilClose,
}

/// The body framing of a response to a request whose method is HEAD when `request_is_head`,
/// and whether the connection can carry another request after the body.
pub fn framing(
    head: &ResponseHead,
    request_is_head: bool,
) -> Result<(BodyFraming, bool), HeadError> {
    let body = match head.status {
        101 => return Ok((BodyFraming::Empty, false)),
        100..=199 | 204 | 304 => BodyFraming::Empty,
        _ if request_is_head => BodyFraming::Empty,
        _ => body_framing(head)?,
    };
    Ok((body, body != BodyFraming::UntilClose && keeps_alive(head)))
}

fn body_framing(head: &ResponseHead) -> Result<BodyFraming, HeadError> {
    if let Some(last) = head.values("transfer-encoding").last() {
        if head.minor_version == 0 {
            return Err(HeadError::TransferEncoding);
        }
        return Ok(if ends_chunked(last) {
            BodyFraming::Chunked
        } else {
            BodyFraming::UntilClose
        });
    }
    let mut length = None;
    for value in head.values("content-length") {
        let text = text(value).ok_or(HeadError::ContentLength)?;
        for item in text.split(',') {
            let item = decimal(trim_ows(item)).ok_or(HeadError::ContentLength)?;
            if length.is_some_and(|seen| seen != item) {
                return Err(HeadError::ContentLength);
            }
            length = Some(item);
        }
    }
    match length {
        Some(length) if length > CONTENT_LENGTH_MAX => Err(HeadError::TooLarge),
        Some(length) => Ok(BodyFraming::Length(length)),
        None => Ok(BodyFraming::UntilClose),
    }
}

fn keeps_alive(head: &ResponseHead) -> bool {
    let mut keep_alive = head.minor_version == 1;
    let mut close = false;
    for value in head.values("connection") {
        if close || lists(value, "close") {
            close = true;
            keep_alive = false;
        } else if !keep_alive {
            keep_alive = lists(value, "keep-alive");
        }
    }
    keep_alive
}

fn text(value: &[u8]) -> Option<&str> {
    if value
        .iter()
        .all(|byte| *byte == b'\t' || (b' '..=b'~').contains(byte))
    {
        std::str::from_utf8(value).ok()
    } else {
        None
    }
}

fn trim_ows(item: &str) -> &str {
    item.trim_matches([' ', '\t'])
}

fn decimal(digits: &str) -> Option<u64> {
    if digits.is_empty() {
        return None;
    }
    digits.bytes().try_fold(0_u64, |value, byte| {
        let digit = byte.checked_sub(b'0').filter(|digit| *digit < 10)?;
        value.checked_mul(10)?.checked_add(u64::from(digit))
    })
}

fn lists(value: &[u8], token: &str) -> bool {
    text(value).is_some_and(|text| {
        text.split(',')
            .any(|item| trim_ows(item).eq_ignore_ascii_case(token))
    })
}

fn ends_chunked(value: &[u8]) -> bool {
    text(value).is_some_and(|text| {
        text.rsplit(',')
            .next()
            .is_some_and(|coding| trim_ows(coding).eq_ignore_ascii_case("chunked"))
    })
}
