pub const HEAD_LEN_MAX: usize = 16_384;
pub const HEADERS_MAX: u16 = 64;
pub const INTERIM_MAX: u8 = 4;
pub const LENGTH_DIGITS_MAX: u32 = 19;

const VERSION: &[u8] = b"HTTP/1.1 ";
const CRLF: &[u8] = b"\r\n";
const STATUS_SWITCHING: u16 = 101;

const _: () = assert!(HEAD_LEN_MAX <= u16::MAX as usize);
const _: () = assert!(10_u64.pow(LENGTH_DIGITS_MAX - 1) <= (u64::MAX - 9) / 10);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HeadError {
    TooLarge,
    Version,
    Status,
    Reason,
    HeaderName,
    HeaderValue,
    ObsFold,
    TooManyHeaders,
    TooManyInterim,
    TransferEncoding,
    Upgrade,
    ContentLength,
    DuplicateLength,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Head {
    pub status: u16,
    pub content_len: Option<u64>,
    pub decompressed_len: Option<u64>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Parsed {
    Partial,
    Complete { head: Head, head_len: u16 },
}

const fn token(byte: u8) -> bool {
    matches!(byte,
        b'!' | b'#' | b'$' | b'%' | b'&' | b'\'' | b'*' | b'+' | b'-' | b'.' | b'^' | b'_'
        | b'`' | b'|' | b'~' | b'0'..=b'9' | b'a'..=b'z' | b'A'..=b'Z')
}

const fn field_byte(byte: u8) -> bool {
    byte == b'\t' || (byte >= b' ' && byte != 0x7f)
}

enum Line<'a> {
    Whole(&'a [u8]),
    Partial(&'a [u8]),
    BeforeLf(&'a [u8]),
}

fn line_at(bytes: &[u8], at: usize) -> Line<'_> {
    let rest = bytes.get(at..).unwrap_or_default();
    match rest.windows(CRLF.len()).position(|pair| pair == CRLF) {
        Some(end) => Line::Whole(rest.get(..end).unwrap_or_default()),
        None => match rest.strip_suffix(b"\r") {
            Some(line) => Line::BeforeLf(line),
            None => Line::Partial(rest),
        },
    }
}

fn status_prefix(partial: &[u8]) -> Result<(), HeadError> {
    let version_len = partial.len().min(VERSION.len());
    if partial.get(..version_len) != VERSION.get(..version_len) {
        return Err(HeadError::Version);
    }
    let digits = partial.get(VERSION.len()..).unwrap_or_default();
    let digits = digits.get(..digits.len().min(3)).unwrap_or_default();
    if !digits.iter().all(u8::is_ascii_digit) {
        return Err(HeadError::Status);
    }
    match partial.get(VERSION.len() + 3..) {
        None | Some([]) => Ok(()),
        Some([b' ', reason @ ..]) if reason.iter().all(|&byte| field_byte(byte)) => Ok(()),
        Some(_) => Err(HeadError::Reason),
    }
}

fn header_prefix(partial: &[u8]) -> Result<(), HeadError> {
    if matches!(partial.first(), Some(b' ' | b'\t')) {
        return Err(HeadError::ObsFold);
    }
    let colon = partial.iter().position(|&byte| byte == b':');
    let name = partial
        .get(..colon.unwrap_or(partial.len()))
        .unwrap_or_default();
    if colon == Some(0) || !name.iter().all(|&byte| token(byte)) {
        return Err(HeadError::HeaderName);
    }
    let value = colon
        .and_then(|colon| partial.get(colon + 1..))
        .unwrap_or_default();
    if !value.iter().all(|&byte| field_byte(byte)) {
        return Err(HeadError::HeaderValue);
    }
    Ok(())
}

fn parse_status(line: &[u8]) -> Result<u16, HeadError> {
    let rest = line.strip_prefix(VERSION).ok_or(HeadError::Version)?;
    let digits = rest.get(..3).ok_or(HeadError::Status)?;
    let mut status: u16 = 0;
    for &digit in digits {
        if !digit.is_ascii_digit() {
            return Err(HeadError::Status);
        }
        status = status * 10 + u16::from(digit - b'0');
    }
    if !(100..=999).contains(&status) {
        return Err(HeadError::Status);
    }
    match rest.get(3..) {
        Some([]) => Ok(status),
        Some([b' ', reason @ ..]) if reason.iter().all(|&byte| field_byte(byte)) => Ok(status),
        _ => Err(HeadError::Reason),
    }
}

fn parse_length(value: &[u8]) -> Result<u64, HeadError> {
    if value.is_empty() || value.len() > LENGTH_DIGITS_MAX as usize {
        return Err(HeadError::ContentLength);
    }
    let mut len: u64 = 0;
    for &digit in value {
        if !digit.is_ascii_digit() {
            return Err(HeadError::ContentLength);
        }
        len = len * 10 + u64::from(digit - b'0');
    }
    Ok(len)
}

fn set_once(slot: &mut Option<u64>, value: &[u8]) -> Result<(), HeadError> {
    if slot.is_some() {
        return Err(HeadError::DuplicateLength);
    }
    *slot = Some(parse_length(value)?);
    Ok(())
}

fn trim(value: &[u8]) -> &[u8] {
    let start = value
        .iter()
        .position(|&byte| byte != b' ' && byte != b'\t')
        .unwrap_or(value.len());
    let end = value
        .iter()
        .rposition(|&byte| byte != b' ' && byte != b'\t')
        .map_or(start, |last| last + 1);
    value.get(start..end).unwrap_or_default()
}

fn header(line: &[u8], head: &mut Head) -> Result<(), HeadError> {
    if matches!(line.first(), Some(b' ' | b'\t')) {
        return Err(HeadError::ObsFold);
    }
    let colon = line
        .iter()
        .position(|&byte| byte == b':')
        .ok_or(HeadError::HeaderName)?;
    let (name, value) = line.split_at(colon);
    if name.is_empty() || !name.iter().all(|&byte| token(byte)) {
        return Err(HeadError::HeaderName);
    }
    let value = trim(value.get(1..).unwrap_or_default());
    if !value.iter().all(|&byte| field_byte(byte)) {
        return Err(HeadError::HeaderValue);
    }
    if name.eq_ignore_ascii_case(b"transfer-encoding") {
        return Err(HeadError::TransferEncoding);
    }
    if name.eq_ignore_ascii_case(b"upgrade") {
        return Err(HeadError::Upgrade);
    }
    if name.eq_ignore_ascii_case(b"content-length") {
        set_once(&mut head.content_len, value)?;
    } else if name.eq_ignore_ascii_case(b"x-decompressed-content-length") {
        set_once(&mut head.decompressed_len, value)?;
    }
    Ok(())
}

fn parse_block(bytes: &[u8], at: usize) -> Result<Option<(Head, usize)>, HeadError> {
    let status_line = match line_at(bytes, at) {
        Line::Whole(line) => line,
        Line::Partial(partial) => return status_prefix(partial).map(|()| None),
        Line::BeforeLf(line) => return parse_status(line).map(|_| None),
    };
    let mut head = Head {
        status: parse_status(status_line)?,
        content_len: None,
        decompressed_len: None,
    };
    let mut line_start = at + status_line.len() + CRLF.len();
    for _ in 0..=HEADERS_MAX {
        let line = match line_at(bytes, line_start) {
            Line::Whole(line) => line,
            Line::Partial(partial) => return header_prefix(partial).map(|()| None),
            Line::BeforeLf([]) => return Ok(None),
            Line::BeforeLf(line) => return header(line, &mut head.clone()).map(|()| None),
        };
        line_start += line.len() + CRLF.len();
        if line.is_empty() {
            return Ok(Some((head, line_start)));
        }
        header(line, &mut head)?;
    }
    Err(HeadError::TooManyHeaders)
}

pub fn parse(bytes: &[u8]) -> Result<Parsed, HeadError> {
    let window = bytes.get(..HEAD_LEN_MAX).unwrap_or(bytes);
    let mut at = 0;
    for _ in 0..=INTERIM_MAX {
        let Some((head, end)) = parse_block(window, at)? else {
            return if bytes.len() > HEAD_LEN_MAX {
                Err(HeadError::TooLarge)
            } else {
                Ok(Parsed::Partial)
            };
        };
        if head.status == STATUS_SWITCHING {
            return Err(HeadError::Upgrade);
        }
        if head.status >= 200 {
            let head_len = u16::try_from(end).map_err(|_| HeadError::TooLarge)?;
            return Ok(Parsed::Complete { head, head_len });
        }
        at = end;
    }
    Err(HeadError::TooManyInterim)
}
