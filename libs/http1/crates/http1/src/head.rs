#[cfg(kani)]
mod proofs;

pub const HEAD_BYTES_MAX: usize = 64 * 1024;

pub const HEADERS_MAX: usize = 100;

const _: () = assert!(HEADERS_MAX * b"a:\n".len() < HEAD_BYTES_MAX);

const _: () = assert!(HEAD_BYTES_MAX <= u32::MAX as usize);

#[derive(Clone)]
pub struct ResponseHead {
    pub minor_version: u8,
    pub status: u16,
    bytes: Vec<u8>,
    fields: Vec<Field>,
}

#[derive(Debug, Clone, Copy, Default)]
struct Field {
    name_start: u32,
    name_end: u32,
    value_start: u32,
    value_end: u32,
}

impl Field {
    fn new(name: &Span, value: &Span) -> Self {
        Self {
            name_start: offset(name.start),
            name_end: offset(name.end),
            value_start: offset(value.start),
            value_end: offset(value.end),
        }
    }

    fn name(self) -> Span {
        index(self.name_start)..index(self.name_end)
    }

    fn value(self) -> Span {
        index(self.value_start)..index(self.value_end)
    }
}

type Span = core::ops::Range<usize>;

fn offset(at: usize) -> u32 {
    assert!(at <= HEAD_BYTES_MAX, "an offset lies in the head window");
    u32::try_from(at).unwrap_or(u32::MAX)
}

fn index(offset: u32) -> usize {
    usize::try_from(offset).unwrap_or(usize::MAX)
}

impl std::fmt::Debug for ResponseHead {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("ResponseHead")
            .field("status", &self.status)
            .finish_non_exhaustive()
    }
}

impl PartialEq for ResponseHead {
    fn eq(&self, other: &Self) -> bool {
        self.minor_version == other.minor_version
            && self.status == other.status
            && self.headers().eq(other.headers())
    }
}

impl Eq for ResponseHead {}

impl ResponseHead {
    pub const fn is_interim(&self) -> bool {
        self.status >= 100 && self.status <= 199 && self.status != 101
    }

    pub fn headers(
        &self,
    ) -> impl DoubleEndedIterator<Item = (&str, &[u8])> + ExactSizeIterator + '_ {
        self.fields.iter().map(|field| {
            let name = self.bytes.get(field.name()).unwrap_or_default();
            let value = self.bytes.get(field.value()).unwrap_or_default();
            (std::str::from_utf8(name).unwrap_or_default(), value)
        })
    }

    pub fn header_count(&self) -> usize {
        self.fields.len()
    }

    pub fn header(&self, at: usize) -> Option<(&str, &[u8])> {
        let field = self.fields.get(at)?;
        let name = self.bytes.get(field.name())?;
        let value = self.bytes.get(field.value())?;
        Some((std::str::from_utf8(name).ok()?, value))
    }

    pub(crate) fn name_is(&self, at: usize, name: &[u8]) -> bool {
        match self.fields.get(at) {
            Some(field) => match self.bytes.get(field.name()) {
                Some(bytes) => bytes == name,
                None => false,
            },
            None => false,
        }
    }

    pub(crate) fn value_at(&self, at: usize) -> &[u8] {
        match self.fields.get(at) {
            Some(field) => self.bytes.get(field.value()).unwrap_or_default(),
            None => &[],
        }
    }

    pub fn values<'h>(&'h self, name: &'h str) -> impl DoubleEndedIterator<Item = &'h [u8]> {
        self.headers()
            .filter(move |(field, _)| *field == name)
            .map(|(_, value)| value)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HeadError {
    Version,
    Status,
    Header,
    TooLarge,
    ContentLength,
    TransferEncoding,
}

pub fn parse_head(buf: &[u8]) -> Result<Option<(ResponseHead, usize)>, HeadError> {
    let window = buf.get(..buf.len().min(HEAD_BYTES_MAX)).unwrap_or_default();
    match response(window) {
        Ok((parsed, taken)) => {
            assert!(taken <= window.len(), "a head ends inside its window");
            Ok(Some((parsed, taken)))
        }
        Err(Stop::Partial) if buf.len() >= HEAD_BYTES_MAX => Err(HeadError::TooLarge),
        Err(Stop::Partial) => Ok(None),
        Err(Stop::Invalid(error)) => Err(error),
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Stop {
    Partial,
    Invalid(HeadError),
}

fn response(bytes: &[u8]) -> Result<(ResponseHead, usize), Stop> {
    let mut slots = [Field::default(); HEADERS_MAX];
    let (minor_version, status, taken, count) = read(bytes, &mut slots)?;
    let fields = slots.get(..count).unwrap_or_default().to_vec();
    let mut bytes = bytes.get(..taken).unwrap_or_default().to_vec();
    let mut at = 0;
    // Bound: each turn lowers one field's name, and the turns end at `fields.len()`.
    while at < fields.len() {
        if let Some(field) = fields.get(at)
            && let Some(name) = bytes.get_mut(field.name())
        {
            name.make_ascii_lowercase();
        }
        at += 1;
    }
    let parsed = ResponseHead {
        minor_version,
        status,
        bytes,
        fields,
    };
    Ok((parsed, taken))
}

fn read(bytes: &[u8], fields: &mut [Field; HEADERS_MAX]) -> Result<(u8, u16, usize, usize), Stop> {
    let mut cursor = Cursor { bytes, at: 0 };
    let (minor_version, status) = cursor.status_line()?;
    let count = cursor.headers(fields)?;
    if status < 100 {
        return Err(Stop::Invalid(HeadError::Status));
    }
    Ok((minor_version, status, cursor.at, count))
}

const VERSION_PREFIX: [u8; 7] = *b"HTTP/1.";

struct Cursor<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Cursor<'_> {
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.at).copied()
    }

    fn next(&mut self) -> Result<u8, Stop> {
        let byte = self.peek().ok_or(Stop::Partial)?;
        self.at += 1;
        Ok(byte)
    }

    fn expect(&mut self, wanted: u8, otherwise: HeadError) -> Result<(), Stop> {
        if self.next()? == wanted {
            Ok(())
        } else {
            Err(Stop::Invalid(otherwise))
        }
    }

    fn skip_token(&mut self) {
        // Bound: each turn moves `at` one byte on, and the turns end at the end of `bytes`.
        while let Some(byte) = self.peek() {
            if !is_token_byte(byte) {
                break;
            }
            self.at += 1;
        }
    }

    fn skip_ows(&mut self) {
        // Bound: each turn moves `at` one byte on, and the turns end at the end of `bytes`.
        while let Some(byte) = self.peek() {
            if byte != b' ' && byte != b'\t' {
                break;
            }
            self.at += 1;
        }
    }

    fn span(&self, start: usize, end: usize) -> Span {
        assert!(start <= end, "a span starts before it ends");
        assert!(end <= self.at, "a span lies in the bytes read");
        start..end
    }

    fn skip_empty_lines(&mut self) -> Result<(), Stop> {
        // Bound: each turn takes a byte or returns, and `next` stops at the end of `bytes`.
        loop {
            match self.peek().ok_or(Stop::Partial)? {
                b'\r' => {
                    self.at += 1;
                    self.expect(b'\n', HeadError::Header)?;
                }
                b'\n' => self.at += 1,
                _ => return Ok(()),
            }
        }
    }

    fn status_line(&mut self) -> Result<(u8, u16), Stop> {
        self.skip_empty_lines()?;
        let minor_version = self.version()?;
        self.expect(b' ', HeadError::Version)?;
        let status = self.code()?;
        match self.next()? {
            b' ' => self.reason()?,
            b'\r' => self.expect(b'\n', HeadError::Status)?,
            b'\n' => {}
            _ => return Err(Stop::Invalid(HeadError::Status)),
        }
        Ok((minor_version, status))
    }

    fn version(&mut self) -> Result<u8, Stop> {
        let rest = self.bytes.get(self.at..).unwrap_or_default();
        if let Some(eight) = rest.get(..8) {
            self.at += 8;
            return if eight == b"HTTP/1.0".as_slice() {
                Ok(0)
            } else if eight == b"HTTP/1.1".as_slice() {
                Ok(1)
            } else {
                Err(Stop::Invalid(HeadError::Version))
            };
        }
        let mut at = 0;
        // Bound: each turn takes a byte of the 7-byte prefix.
        while let Some(&expected) = VERSION_PREFIX.get(at) {
            self.expect(expected, HeadError::Version)?;
            at += 1;
        }
        Err(Stop::Partial)
    }

    fn code(&mut self) -> Result<u16, Stop> {
        let mut code = 0;
        let mut digits = 0;
        // Bound: each turn takes one of the code's 3 digits.
        while digits < 3 {
            let digit = self.next()?.wrapping_sub(b'0');
            if digit > 9 {
                return Err(Stop::Invalid(HeadError::Status));
            }
            code = code * 10 + u16::from(digit);
            digits += 1;
        }
        Ok(code)
    }

    fn reason(&mut self) -> Result<(), Stop> {
        // Bound: each turn takes a byte, and `next` stops at the end of `bytes`.
        loop {
            match self.next()? {
                b'\r' => return self.expect(b'\n', HeadError::Status),
                b'\n' => return Ok(()),
                b'\t' | b' '..=0x7e | 0x80..=0xff => {}
                _ => return Err(Stop::Invalid(HeadError::Status)),
            }
        }
    }

    fn newline(&mut self, otherwise: HeadError) -> Result<(), Stop> {
        match self.next()? {
            b'\r' => self.expect(b'\n', otherwise),
            b'\n' => Ok(()),
            _ => Err(Stop::Invalid(otherwise)),
        }
    }

    fn headers(&mut self, fields: &mut [Field; HEADERS_MAX]) -> Result<usize, Stop> {
        let mut count = 0;
        // Bound: each turn takes a header line, and the turn after `HEADERS_MAX` lines returns.
        loop {
            match self.next()? {
                b'\r' => {
                    self.expect(b'\n', HeadError::Header)?;
                    return Ok(count);
                }
                b'\n' => return Ok(count),
                byte if is_token_byte(byte) => {}
                _ => return Err(Stop::Invalid(HeadError::Header)),
            }
            let (name, value) = self.header(self.at - 1)?;
            if count == HEADERS_MAX {
                return Err(Stop::Invalid(HeadError::TooLarge));
            }
            assert!(
                count < HEADERS_MAX,
                "a head holds at most `HEADERS_MAX` fields"
            );
            if let Some(slot) = fields.get_mut(count) {
                *slot = Field::new(&name, &value);
            }
            count += 1;
        }
    }

    fn header(&mut self, start: usize) -> Result<(Span, Span), Stop> {
        self.skip_token();
        let name = self.span(start, self.at);
        if self.next()? != b':' {
            return Err(Stop::Invalid(HeadError::Header));
        }
        self.skip_ows();
        match self.peek().ok_or(Stop::Partial)? {
            byte if is_value_byte(byte) => {}
            b'\r' | b'\n' => {
                let value = self.span(self.at, self.at);
                self.newline(HeadError::Header)?;
                return Ok((name, value));
            }
            _ => return Err(Stop::Invalid(HeadError::Header)),
        }
        let value_start = self.at;
        self.at += 1;
        let mut value_end = self.at;
        // Bound: each turn moves `at` one byte on, and the turns end at the end of `bytes`.
        while let Some(byte) = self.peek() {
            if !is_value_byte(byte) {
                break;
            }
            self.at += 1;
            if byte != b' ' && byte != b'\t' {
                value_end = self.at;
            }
        }
        let value = self.span(value_start, value_end);
        self.newline(HeadError::Header)?;
        Ok((name, value))
    }
}

const fn is_value_byte(byte: u8) -> bool {
    matches!(byte, b'\t' | b' '..=0x7e | 0x80..=0xff)
}

pub(crate) const fn is_token_byte(byte: u8) -> bool {
    byte.is_ascii_alphanumeric()
        || matches!(
            byte,
            b'!' | b'#'
                | b'$'
                | b'%'
                | b'&'
                | b'\''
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
