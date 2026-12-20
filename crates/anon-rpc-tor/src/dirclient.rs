use alloc::string::String;
use alloc::vec::Vec;

pub const HEADERS_LEN_MAX: usize = 16_384;
pub const HEADERS_MAX: usize = 32;
pub(crate) const ACCEPT_ENCODING: &str = "deflate, identity, x-zstd";
pub(crate) const ACCEPT_ENCODING_ANONYMIZED: &str = "deflate, identity";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HeadError {
    Version,
    Status,
    Reason,
    HeaderName,
    HeaderValue,
    NewLine,
    TooManyHeaders,
    TooLong,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Encoding {
    Identity,
    Deflate,
    Zstd,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Head<'a> {
    pub status: u16,
    pub reason: &'a [u8],
    pub content_encoding: Option<&'a [u8]>,
}

impl Head<'_> {
    pub fn encoding(&self, anonymized: bool) -> Option<Encoding> {
        match self.content_encoding {
            None | Some(b"identity") => Some(Encoding::Identity),
            Some(b"deflate") => Some(Encoding::Deflate),
            Some(b"x-zstd") if !anonymized => Some(Encoding::Zstd),
            Some(_) => None,
        }
    }
}

pub fn request(path: &str, anonymized: bool, if_modified_since: Option<&str>) -> Vec<u8> {
    let mut out = String::new();
    out.push_str("GET ");
    out.push_str(path);
    out.push_str(" HTTP/1.0\r\naccept-encoding: ");
    out.push_str(if anonymized {
        ACCEPT_ENCODING_ANONYMIZED
    } else {
        ACCEPT_ENCODING
    });
    out.push_str("\r\n");
    if let Some(date) = if_modified_since {
        out.push_str("if-modified-since: ");
        out.push_str(date);
        out.push_str("\r\n");
    }
    out.push_str("\r\n");
    out.into_bytes()
}

struct Cursor<'a> {
    bytes: &'a [u8],
    at: usize,
}

enum Step<T> {
    Done(T),
    Partial,
}

impl<'a> Cursor<'a> {
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.at).copied()
    }

    fn take_text(&mut self) -> &'a [u8] {
        let start = self.at;
        let rest = self.bytes.get(start..).unwrap_or_default();
        let len = text_len(rest);
        self.at = start + len;
        rest.get(..len).unwrap_or_default()
    }

    fn take_while(&mut self, accept: impl Fn(u8) -> bool) -> &'a [u8] {
        let start = self.at;
        let rest = self.bytes.get(start..).unwrap_or_default();
        let len = rest
            .iter()
            .position(|&byte| !accept(byte))
            .unwrap_or(rest.len());
        self.at = start + len;
        rest.get(..len).unwrap_or_default()
    }

    fn newline(&mut self) -> Result<Step<()>, HeadError> {
        match self.peek() {
            None => Ok(Step::Partial),
            Some(b'\n') => {
                self.at += 1;
                Ok(Step::Done(()))
            }
            Some(b'\r') => match self.bytes.get(self.at + 1) {
                None => Ok(Step::Partial),
                Some(b'\n') => {
                    self.at += 2;
                    Ok(Step::Done(()))
                }
                Some(_) => Err(HeadError::NewLine),
            },
            Some(_) => Err(HeadError::NewLine),
        }
    }
}

const fn token(byte: u8) -> bool {
    matches!(
        byte,
        b'0'..=b'9'
            | b'A'..=b'Z'
            | b'a'..=b'z'
            | b'!'
            | b'#'..=b'\''
            | b'*'
            | b'+'
            | b'-'
            | b'.'
            | b'^'
            | b'_'
            | b'`'
            | b'|'
            | b'~'
    )
}

#[expect(
    clippy::indexing_slicing,
    reason = "const evaluation stops the build on an index past the table"
)]
const TOKEN: [bool; 256] = {
    let mut table = [false; 256];
    let mut byte = 0u8;
    // Bound: the 256 byte values.
    loop {
        table[byte as usize] = token(byte);
        if byte == u8::MAX {
            break table;
        }
        byte += 1;
    }
};

fn is_token(byte: u8) -> bool {
    TOKEN.get(usize::from(byte)).copied().unwrap_or(false)
}

fn is_text(byte: u8) -> bool {
    byte == b'\t' || (byte >= b' ' && byte != 0x7f)
}

const LANES: usize = 8;
const ONES: u64 = u64::from_ne_bytes([0x01; LANES]);
const HIGHS: u64 = u64::from_ne_bytes([0x80; LANES]);
const SPACES: u64 = u64::from_ne_bytes([b' '; LANES]);
const DELETES: u64 = u64::from_ne_bytes([0x7f; LANES]);

fn controls(lanes: u64) -> u64 {
    let below_space = lanes.wrapping_sub(SPACES) & !lanes & HIGHS;
    let delete = lanes ^ DELETES;
    let is_delete = delete.wrapping_sub(ONES) & !delete & HIGHS;
    below_space | is_delete
}

fn text_len(bytes: &[u8]) -> usize {
    let mut len = 0;
    for chunk in bytes.as_chunks::<LANES>().0 {
        let found = controls(u64::from_le_bytes(*chunk));
        if found != 0 {
            len += found.trailing_zeros() as usize / LANES;
            break;
        }
        len += LANES;
    }
    let rest = bytes.get(len..).unwrap_or_default();
    len + rest
        .iter()
        .position(|&byte| !is_text(byte))
        .unwrap_or(rest.len())
}

macro_rules! step {
    ($expr:expr) => {
        match $expr? {
            Step::Done(value) => value,
            Step::Partial => return Ok(None),
        }
    };
}

fn skip_empty_lines(cursor: &mut Cursor<'_>) -> Result<Step<()>, HeadError> {
    // Bound: each turn consumes a line ending from `bytes`.
    loop {
        match cursor.peek() {
            None => return Ok(Step::Partial),
            Some(b'\r' | b'\n') => {
                if let Step::Partial = cursor.newline()? {
                    return Ok(Step::Partial);
                }
            }
            Some(_) => return Ok(Step::Done(())),
        }
    }
}

fn status_line(cursor: &mut Cursor<'_>) -> Result<Step<(u16, usize, usize)>, HeadError> {
    let version = cursor.take_while(|byte| byte != b' ' && byte != b'\r' && byte != b'\n');
    if cursor.peek().is_none() {
        let prefix = b"HTTP/1.";
        let ok = version.len() <= prefix.len() + 1
            && version.iter().zip(prefix.iter()).all(|(a, b)| a == b)
            && version
                .get(prefix.len())
                .is_none_or(|digit| matches!(digit, b'0' | b'1'));
        return if ok {
            Ok(Step::Partial)
        } else {
            Err(HeadError::Version)
        };
    }
    if version != b"HTTP/1.0" && version != b"HTTP/1.1" {
        return Err(HeadError::Version);
    }
    if cursor.peek() != Some(b' ') {
        return Err(HeadError::Version);
    }
    cursor.at += 1;
    let digits = cursor.take_while(|byte| byte.is_ascii_digit());
    if cursor.peek().is_none() && digits.len() < 3 {
        return Ok(Step::Partial);
    }
    let [a, b, c] = <[u8; 3]>::try_from(digits).map_err(|_| HeadError::Status)?;
    let status = u16::from(a - b'0') * 100 + u16::from(b - b'0') * 10 + u16::from(c - b'0');
    let reason_start = match cursor.peek() {
        Some(b' ') => {
            cursor.at += 1;
            let start = cursor.at;
            cursor.take_text();
            start
        }
        Some(b'\r' | b'\n') | None => cursor.at,
        Some(_) => return Err(HeadError::Status),
    };
    let reason_end = cursor.at;
    match cursor.newline() {
        Ok(Step::Done(())) => Ok(Step::Done((status, reason_start, reason_end))),
        Ok(Step::Partial) => Ok(Step::Partial),
        Err(_) => Err(HeadError::Reason),
    }
}

pub fn parse_head(bytes: &[u8]) -> Result<Option<(Head<'_>, usize)>, HeadError> {
    let mut cursor = Cursor { bytes, at: 0 };
    step!(skip_empty_lines(&mut cursor));
    let (status, reason_start, reason_end) = step!(status_line(&mut cursor));
    let reason = bytes.get(reason_start..reason_end).unwrap_or_default();
    let mut content_encoding = None;
    for _ in 0..=HEADERS_MAX {
        match cursor.peek() {
            None => return Ok(None),
            Some(b'\r' | b'\n') => {
                step!(cursor.newline());
                let head = Head {
                    status,
                    reason,
                    content_encoding,
                };
                return Ok(Some((head, cursor.at)));
            }
            Some(_) => {}
        }
        let (name, value) = step!(header(&mut cursor));
        if name == b"Content-Encoding" && content_encoding.is_none() {
            content_encoding = Some(value);
        }
    }
    Err(HeadError::TooManyHeaders)
}

type Field<'a> = (&'a [u8], &'a [u8]);

fn header<'a>(cursor: &mut Cursor<'a>) -> Result<Step<Field<'a>>, HeadError> {
    let name = cursor.take_while(is_token);
    match cursor.peek() {
        None => return Ok(Step::Partial),
        Some(b':') if !name.is_empty() => cursor.at += 1,
        Some(_) => return Err(HeadError::HeaderName),
    }
    cursor.take_while(|byte| byte == b' ' || byte == b'\t');
    let value = cursor.take_text();
    let trimmed_len = value
        .iter()
        .rposition(|&byte| byte != b' ' && byte != b'\t')
        .map_or(0, |last| last + 1);
    let value = value.get(..trimmed_len).unwrap_or_default();
    match cursor.newline() {
        Ok(Step::Done(())) => Ok(Step::Done((name, value))),
        Ok(Step::Partial) => Ok(Step::Partial),
        Err(_) => Err(HeadError::HeaderValue),
    }
}

pub fn read_head(buffer: &[u8]) -> Result<Option<(Head<'_>, usize)>, HeadError> {
    match parse_head(buffer)? {
        Some(done) => Ok(Some(done)),
        None if buffer.len() >= HEADERS_LEN_MAX => Err(HeadError::TooLong),
        None => Ok(None),
    }
}
