pub const CHUNK_LINE_BYTES_MAX: u32 = 4 * 1024;

pub const TRAILER_BYTES_MAX: u32 = 16 * 1024 - 1;

pub const EXTENSION_BYTES_MAX: u32 = 16 * 1024 - 1;

pub const TRAILER_FIELDS_MAX: u32 = 100;

pub(crate) const CHUNK_SIZE_DIGITS_MAX: u8 = 16;

const _: () = assert!(CHUNK_SIZE_DIGITS_MAX as u32 * 4 == u64::BITS);
const _: () = assert!(CHUNK_SIZE_DIGITS_MAX as u32 + 2 <= CHUNK_LINE_BYTES_MAX);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChunkedError;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Line {
    Digits,
    Space,
    NameStart,
    Name,
    NameEnd,
    ValueStart,
    Token,
    Quoted,
    Escape,
    Closed,
    ValueEnd,
    Lf,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Field {
    Start,
    Name,
    Value,
    Lf,
    EndLf,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum State {
    Size { size: u64, digits: u8, line: Line },
    Data(u64),
    DataEnd { seen_cr: bool },
    Trailer(Field),
    Done,
}

#[derive(Debug, Clone)]
pub struct ChunkedDecoder {
    state: State,
    line_bytes: u32,
    trailer_bytes: u32,
    extension_bytes: u32,
    trailer_fields: u32,
}

impl Default for ChunkedDecoder {
    fn default() -> Self {
        Self::new()
    }
}

const SIZE_START: State = State::Size {
    size: 0,
    digits: 0,
    line: Line::Digits,
};

const fn is_space(byte: u8) -> bool {
    byte == b' ' || byte == b'\t'
}

const TCHAR: u8 = 2;

const QDTEXT: u8 = 4;

const FIELD: u8 = 8;

const CLASS: [u8; 256] = [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 13, 14, 8, 14, 14, 14, 14, 14, 12, 12, 14, 14, 12, 14, 14, 12, 14, 14, 14, 14, 14, 14, 14,
    14, 14, 14, 12, 12, 12, 12, 12, 12, 12, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14,
    14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 12, 8, 12, 14, 14, 14, 14, 14, 14, 14, 14, 14,
    14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 12, 14, 12, 14,
    0, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12,
    12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12,
    12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12,
    12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12,
    12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12,
    12, 12, 12, 12, 12, 12, 12, 12, 12,
];

fn in_class(byte: u8, class: u8) -> bool {
    match CLASS.get(usize::from(byte)) {
        Some(&bits) => bits & class != 0,
        None => false,
    }
}

fn is_tchar(byte: u8) -> bool {
    in_class(byte, TCHAR)
}

fn is_qdtext(byte: u8) -> bool {
    in_class(byte, QDTEXT)
}

fn is_field_byte(byte: u8) -> bool {
    in_class(byte, FIELD)
}

const fn in_extension(line: Line) -> bool {
    !matches!(line, Line::Digits | Line::Space | Line::Lf)
}

fn after_value(byte: u8) -> Option<Line> {
    if is_space(byte) {
        Some(Line::ValueEnd)
    } else if byte == b';' {
        Some(Line::NameStart)
    } else if byte == b'\r' {
        Some(Line::Lf)
    } else {
        None
    }
}

fn line_next(line: Line, byte: u8) -> Option<Line> {
    match line {
        Line::Digits | Line::Space if is_space(byte) => Some(Line::Space),
        Line::NameEnd | Line::ValueEnd if is_space(byte) => Some(line),
        Line::Digits | Line::Space | Line::NameEnd | Line::ValueEnd if byte == b';' => {
            Some(Line::NameStart)
        }
        Line::Digits | Line::Space | Line::Name | Line::NameEnd | Line::ValueEnd
            if byte == b'\r' =>
        {
            Some(Line::Lf)
        }
        Line::NameStart if is_space(byte) => Some(Line::NameStart),
        Line::NameStart | Line::Name if is_tchar(byte) => Some(Line::Name),
        Line::Name if is_space(byte) => Some(Line::NameEnd),
        Line::Name | Line::NameEnd if byte == b'=' => Some(Line::ValueStart),
        Line::Name if byte == b';' => Some(Line::NameStart),
        Line::ValueStart if is_space(byte) => Some(Line::ValueStart),
        Line::ValueStart if byte == b'"' => Some(Line::Quoted),
        Line::ValueStart | Line::Token if is_tchar(byte) => Some(Line::Token),
        Line::Token | Line::Closed => after_value(byte),
        Line::Quoted if byte == b'"' => Some(Line::Closed),
        Line::Quoted if byte == b'\\' => Some(Line::Escape),
        Line::Quoted if is_qdtext(byte) => Some(Line::Quoted),
        Line::Escape if is_field_byte(byte) => Some(Line::Quoted),
        _ => None,
    }
}

fn field_next(field: Field, byte: u8) -> Option<Field> {
    match field {
        Field::Start if byte == b'\r' => Some(Field::EndLf),
        Field::Start | Field::Name if is_tchar(byte) => Some(Field::Name),
        Field::Name if byte == b':' => Some(Field::Value),
        Field::Value if byte == b'\r' => Some(Field::Lf),
        Field::Value if is_field_byte(byte) => Some(Field::Value),
        _ => None,
    }
}

impl ChunkedDecoder {
    pub const fn new() -> Self {
        Self {
            state: SIZE_START,
            line_bytes: 0,
            trailer_bytes: 0,
            extension_bytes: 0,
            trailer_fields: 0,
        }
    }

    pub const fn is_done(&self) -> bool {
        matches!(self.state, State::Done)
    }

    pub fn decode(&mut self, input: &[u8], out: &mut Vec<u8>) -> Result<usize, ChunkedError> {
        let mut index = 0;
        // Bound: each turn takes at least one byte of `input`, so at most `input.len()` turns.
        while index < input.len() && !self.is_done() {
            let rest = input.get(index..).ok_or(ChunkedError)?;
            let taken = self.advance(rest, out)?;
            assert!(taken > 0, "every step takes a byte");
            index += taken;
        }
        assert!(
            index <= input.len(),
            "the decoder takes no more than it was given"
        );
        Ok(index)
    }

    fn advance(&mut self, rest: &[u8], out: &mut Vec<u8>) -> Result<usize, ChunkedError> {
        match self.state {
            State::Data(left) => self.data(rest, left, out),
            State::Size { size, digits, line } => self.size_run(rest, size, digits, line),
            _ => {
                self.step(*rest.first().ok_or(ChunkedError)?)?;
                Ok(1)
            }
        }
    }

    fn data(&mut self, rest: &[u8], left: u64, out: &mut Vec<u8>) -> Result<usize, ChunkedError> {
        let take = usize::try_from(left).unwrap_or(usize::MAX).min(rest.len());
        out.extend_from_slice(rest.get(..take).ok_or(ChunkedError)?);
        let left = left - u64::try_from(take).map_err(|_| ChunkedError)?;
        self.state = if left == 0 {
            State::DataEnd { seen_cr: false }
        } else {
            State::Data(left)
        };
        Ok(take)
    }

    fn size_run(
        &mut self,
        rest: &[u8],
        size: u64,
        digits: u8,
        line: Line,
    ) -> Result<usize, ChunkedError> {
        let mut state = State::Size { size, digits, line };
        let mut taken = 0;
        // Bound: each turn takes one byte of `rest`.
        while taken < rest.len() {
            let State::Size { size, digits, line } = state else {
                break;
            };
            state = self.size_byte(*rest.get(taken).ok_or(ChunkedError)?, size, digits, line)?;
            taken += 1;
        }
        self.state = state;
        Ok(taken)
    }

    fn step(&mut self, byte: u8) -> Result<(), ChunkedError> {
        self.state = match self.state {
            State::Size { size, digits, line } => self.size_byte(byte, size, digits, line)?,
            State::DataEnd { seen_cr: false } if byte == b'\r' => State::DataEnd { seen_cr: true },
            State::DataEnd { seen_cr: true } if byte == b'\n' => SIZE_START,
            State::Trailer(field) => self.trailer_byte(byte, field)?,
            State::DataEnd { .. } | State::Data(_) | State::Done => return Err(ChunkedError),
        };
        Ok(())
    }

    fn size_byte(
        &mut self,
        byte: u8,
        size: u64,
        digits: u8,
        line: Line,
    ) -> Result<State, ChunkedError> {
        self.line_bytes += 1;
        if self.line_bytes > CHUNK_LINE_BYTES_MAX {
            return Err(ChunkedError);
        }
        match line {
            Line::Lf => self.line_end(byte, size),
            Line::Digits => match ct_hex::nibble(byte) {
                Some(_) if digits >= CHUNK_SIZE_DIGITS_MAX => Err(ChunkedError),
                Some(digit) => Ok(State::Size {
                    size: size << 4 | u64::from(digit),
                    digits: digits + 1,
                    line,
                }),
                None if digits == 0 => Err(ChunkedError),
                None => self.extension_byte(byte, size, digits, line),
            },
            _ => self.extension_byte(byte, size, digits, line),
        }
    }

    fn line_end(&mut self, byte: u8, size: u64) -> Result<State, ChunkedError> {
        if byte != b'\n' {
            return Err(ChunkedError);
        }
        self.line_bytes = 0;
        Ok(if size == 0 {
            State::Trailer(Field::Start)
        } else {
            State::Data(size)
        })
    }

    fn extension_byte(
        &mut self,
        byte: u8,
        size: u64,
        digits: u8,
        line: Line,
    ) -> Result<State, ChunkedError> {
        let counted = in_extension(line) && byte != b'\r';
        self.extension_bytes += u32::from(counted);
        if self.extension_bytes > EXTENSION_BYTES_MAX {
            return Err(ChunkedError);
        }
        match line_next(line, byte) {
            Some(line) => Ok(State::Size { size, digits, line }),
            None => Err(ChunkedError),
        }
    }

    fn trailer_byte(&mut self, byte: u8, field: Field) -> Result<State, ChunkedError> {
        self.trailer_bytes += 1;
        if self.trailer_bytes > TRAILER_BYTES_MAX {
            return Err(ChunkedError);
        }
        match field {
            Field::Lf => self.field_end(byte),
            Field::EndLf if byte == b'\n' => Ok(State::Done),
            _ => match field_next(field, byte) {
                Some(next) => Ok(State::Trailer(next)),
                None => Err(ChunkedError),
            },
        }
    }

    fn field_end(&mut self, byte: u8) -> Result<State, ChunkedError> {
        if byte != b'\n' || self.trailer_fields >= TRAILER_FIELDS_MAX {
            return Err(ChunkedError);
        }
        self.trailer_fields += 1;
        Ok(State::Trailer(Field::Start))
    }
}
