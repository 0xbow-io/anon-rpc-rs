#[cfg(kani)]
mod proofs;

/// The most bytes a response head may take, its empty line included.
pub const HEAD_BYTES_MAX: usize = 64 * 1024;

/// The most header lines a response head may hold.
pub const HEADERS_MAX: usize = 100;

const _: () = assert!(HEADERS_MAX * b"a:\n".len() < HEAD_BYTES_MAX);

const _: () = assert!(HEAD_BYTES_MAX <= u32::MAX as usize);

/// A response's status line and header lines.
#[derive(Clone)]
pub struct ResponseHead {
    /// 0 for HTTP/1.0, 1 for HTTP/1.1.
    pub minor_version: u8,
    /// The status code, from 100 to 999.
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
    /// Whether this is an interim response that hyper skips: a 1xx status other than 101. The
    /// final response's head starts at the byte after this one's.
    pub const fn is_interim(&self) -> bool {
        self.status >= 100 && self.status <= 199 && self.status != 101
    }

    /// Each header line in order: its name in lowercase, and its value's bytes without the
    /// spaces and tabs around them.
    pub fn headers(
        &self,
    ) -> impl DoubleEndedIterator<Item = (&str, &[u8])> + ExactSizeIterator + '_ {
        self.fields.iter().map(|field| {
            let name = self.bytes.get(field.name()).unwrap_or_default();
            let value = self.bytes.get(field.value()).unwrap_or_default();
            (std::str::from_utf8(name).unwrap_or_default(), value)
        })
    }

    /// The values of the header lines named `name`, which is in lowercase, in order.
    pub fn values<'h>(&'h self, name: &'h str) -> impl DoubleEndedIterator<Item = &'h [u8]> {
        self.headers()
            .filter(move |(field, _)| *field == name)
            .map(|(_, value)| value)
    }
}

/// Why bytes are no response head, or no head this codec takes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HeadError {
    /// The version is not `HTTP/1.0` or `HTTP/1.1`.
    Version,
    /// The status code is not three digits from 100, or the reason phrase holds a control byte.
    Status,
    /// A header line, or a line ending, holds a byte its grammar refuses.
    Header,
    /// The head is longer than `HEAD_BYTES_MAX`, holds more than `HEADERS_MAX` header lines, or
    /// gives a `Content-Length` above `u64::MAX - 2`.
    TooLarge,
    /// The `Content-Length` values are not all one decimal number.
    ContentLength,
    /// An HTTP/1.0 response has a `Transfer-Encoding`.
    TransferEncoding,
}

/// The response head `buf` begins with, and the bytes it takes; `None` while more bytes can
/// complete it.
pub fn parse_head(buf: &[u8]) -> Result<Option<(ResponseHead, usize)>, HeadError> {
    let window = buf.get(..buf.len().min(HEAD_BYTES_MAX)).unwrap_or_default();
    match response(window) {
        Ok((head, taken)) => {
            assert!(taken <= window.len(), "a head ends inside its window");
            Ok(Some((head, taken)))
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
    let mut fields = [Field::default(); HEADERS_MAX];
    let mut count = 0;
    let (minor_version, status, taken) = read(bytes, |name, value| {
        assert!(
            count < HEADERS_MAX,
            "a head holds at most `HEADERS_MAX` fields"
        );
        if let Some(slot) = fields.get_mut(count) {
            *slot = Field::new(&name, &value);
        }
        count += 1;
    })?;
    let fields = fields.get(..count).unwrap_or_default().to_vec();
    let mut bytes = bytes.get(..taken).unwrap_or_default().to_vec();
    for field in &fields {
        if let Some(name) = bytes.get_mut(field.name()) {
            name.make_ascii_lowercase();
        }
    }
    let head = ResponseHead {
        minor_version,
        status,
        bytes,
        fields,
    };
    Ok((head, taken))
}

fn read(bytes: &[u8], keep: impl FnMut(Span, Span)) -> Result<(u8, u16, usize), Stop> {
    let mut cursor = Cursor { bytes, at: 0 };
    let (minor_version, status) = cursor.status_line()?;
    cursor.headers(keep)?;
    if status < 100 {
        return Err(Stop::Invalid(HeadError::Status));
    }
    Ok((minor_version, status, cursor.at))
}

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

    fn skip_while(&mut self, keep: fn(u8) -> bool) {
        // Bound: each turn moves `at` one byte on, and the turns end at the end of `bytes`.
        while self.peek().is_some_and(keep) {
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
            return match eight {
                b"HTTP/1.0" => Ok(0),
                b"HTTP/1.1" => Ok(1),
                _ => Err(Stop::Invalid(HeadError::Version)),
            };
        }
        for expected in b"HTTP/1.".iter().copied() {
            self.expect(expected, HeadError::Version)?;
        }
        Err(Stop::Partial)
    }

    fn code(&mut self) -> Result<u16, Stop> {
        let mut code = 0;
        for _ in 0..3 {
            let digit = self.next()?.wrapping_sub(b'0');
            if digit > 9 {
                return Err(Stop::Invalid(HeadError::Status));
            }
            code = code * 10 + u16::from(digit);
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

    fn headers(&mut self, mut keep: impl FnMut(Span, Span)) -> Result<(), Stop> {
        let mut count = 0;
        // Bound: each turn takes a header line, and the turn after `HEADERS_MAX` lines returns.
        loop {
            match self.next()? {
                b'\r' => return self.expect(b'\n', HeadError::Header),
                b'\n' => return Ok(()),
                byte if is_token_byte(byte) => {}
                _ => return Err(Stop::Invalid(HeadError::Header)),
            }
            let (name, value) = self.header(self.at - 1)?;
            if count == HEADERS_MAX {
                return Err(Stop::Invalid(HeadError::TooLarge));
            }
            count += 1;
            keep(name, value);
        }
    }

    fn header(&mut self, start: usize) -> Result<(Span, Span), Stop> {
        self.skip_while(is_token_byte);
        let name = self.span(start, self.at);
        if self.next()? != b':' {
            return Err(Stop::Invalid(HeadError::Header));
        }
        // Bound: each turn takes a byte or leaves, and `next` stops at the end of `bytes`.
        let value_start = loop {
            match self.next()? {
                b' ' | b'\t' => {}
                byte if is_value_byte(byte) => break self.at - 1,
                b'\r' | b'\n' => {
                    self.at -= 1;
                    let value = self.span(self.at, self.at);
                    self.newline(HeadError::Header)?;
                    return Ok((name, value));
                }
                _ => return Err(Stop::Invalid(HeadError::Header)),
            }
        };
        let mut value_end = self.at;
        // Bound: each turn moves `at` one byte on, and the turns end at the end of `bytes`.
        while let Some(byte) = self.peek().filter(|byte| is_value_byte(*byte)) {
            self.at += 1;
            if !matches!(byte, b' ' | b'\t') {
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
