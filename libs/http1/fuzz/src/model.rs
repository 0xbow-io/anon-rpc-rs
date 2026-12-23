use http1::ChunkedError;

const LINE_MAX: u32 = 4096;
const TRAILER_MAX: u32 = 16383;
const EXTENSION_MAX: u32 = 16383;
const FIELDS_MAX: u32 = 100;
const DIGITS_MAX: u32 = 16;

#[derive(Clone, Copy, PartialEq, Eq)]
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum Field {
    Start,
    Name,
    Value,
    Lf,
    EndLf,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Phase {
    Size { value: u64, digits: u32, line: Line },
    Data(u64),
    DataEnd { cr: bool },
    Trailer(Field),
    Done,
}

#[derive(Clone, Copy)]
struct Counters {
    line: u32,
    trailer: u32,
    extension: u32,
    fields: u32,
}

fn hex(byte: u8) -> Option<u64> {
    char::from(byte).to_digit(16).map(u64::from)
}

fn space(byte: u8) -> bool {
    byte == b' ' || byte == b'\t'
}

fn tchar(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || b"!#$%&'*+-.^_`|~".contains(&byte)
}

fn qdtext(byte: u8) -> bool {
    matches!(byte, b'\t' | b' ' | b'!' | b'#'..=b'[' | b']'..=b'~' | 0x80..)
}

fn field_byte(byte: u8) -> bool {
    matches!(byte, b'\t' | b' '..=b'~' | 0x80..)
}

fn after_value(byte: u8) -> Option<Line> {
    match byte {
        _ if space(byte) => Some(Line::ValueEnd),
        b';' => Some(Line::NameStart),
        b'\r' => Some(Line::Lf),
        _ => None,
    }
}

fn line_next(line: Line, byte: u8) -> Option<Line> {
    let next = match (line, byte) {
        (Line::Digits | Line::Space, _) if space(byte) => Line::Space,
        (Line::Digits | Line::Space | Line::NameEnd | Line::ValueEnd, b';') => Line::NameStart,
        (Line::Digits | Line::Space | Line::Name | Line::NameEnd | Line::ValueEnd, b'\r') => {
            Line::Lf
        }
        (Line::NameStart, _) if space(byte) => Line::NameStart,
        (Line::NameStart | Line::Name, _) if tchar(byte) => Line::Name,
        (Line::Name | Line::NameEnd, _) if space(byte) => Line::NameEnd,
        (Line::Name | Line::NameEnd, b'=') => Line::ValueStart,
        (Line::Name, b';') => Line::NameStart,
        (Line::ValueStart, _) if space(byte) => Line::ValueStart,
        (Line::ValueStart, b'"') => Line::Quoted,
        (Line::ValueStart | Line::Token, _) if tchar(byte) => Line::Token,
        (Line::Token | Line::Closed, _) => return after_value(byte),
        (Line::Quoted, b'"') => Line::Closed,
        (Line::Quoted, b'\\') => Line::Escape,
        (Line::Quoted, _) if qdtext(byte) => Line::Quoted,
        (Line::Escape, _) if field_byte(byte) => Line::Quoted,
        (Line::ValueEnd, _) if space(byte) => Line::ValueEnd,
        _ => return None,
    };
    Some(next)
}

fn size_byte(value: u64, digits: u32, line: Line, at: &mut Counters, byte: u8) -> Option<Phase> {
    at.line += 1;
    if at.line > LINE_MAX {
        return None;
    }
    if line == Line::Lf {
        at.line = 0;
        return match (byte, value) {
            (b'\n', 0) => Some(Phase::Trailer(Field::Start)),
            (b'\n', _) => Some(Phase::Data(value)),
            _ => None,
        };
    }
    if line == Line::Digits {
        match hex(byte) {
            Some(_) if digits >= DIGITS_MAX => return None,
            Some(digit) => {
                return Some(Phase::Size {
                    value: value * 16 + digit,
                    digits: digits + 1,
                    line,
                });
            }
            None if digits == 0 => return None,
            None => {}
        }
    }
    let inside = !matches!(line, Line::Digits | Line::Space);
    if inside && byte != b'\r' {
        at.extension += 1;
        if at.extension > EXTENSION_MAX {
            return None;
        }
    }
    line_next(line, byte).map(|line| Phase::Size {
        value,
        digits,
        line,
    })
}

fn trailer_byte(field: Field, at: &mut Counters, byte: u8) -> Option<Phase> {
    at.trailer += 1;
    if at.trailer > TRAILER_MAX {
        return None;
    }
    let next = match (field, byte) {
        (Field::Start, b'\r') => Field::EndLf,
        (Field::Start | Field::Name, _) if tchar(byte) => Field::Name,
        (Field::Name, b':') => Field::Value,
        (Field::Value, b'\r') => Field::Lf,
        (Field::Value, _) if field_byte(byte) => Field::Value,
        (Field::Lf, b'\n') if at.fields < FIELDS_MAX => {
            at.fields += 1;
            Field::Start
        }
        (Field::EndLf, b'\n') => return Some(Phase::Done),
        _ => return None,
    };
    Some(Phase::Trailer(next))
}

pub fn decode(body: &[u8]) -> Result<(Vec<u8>, usize, bool), ChunkedError> {
    let mut phase = Phase::Size {
        value: 0,
        digits: 0,
        line: Line::Digits,
    };
    let mut at = Counters {
        line: 0,
        trailer: 0,
        extension: 0,
        fields: 0,
    };
    let mut data = Vec::new();
    for (index, &byte) in body.iter().enumerate() {
        phase = match phase {
            Phase::Done => return Ok((data, index, true)),
            Phase::Size {
                value,
                digits,
                line,
            } => size_byte(value, digits, line, &mut at, byte).ok_or(ChunkedError)?,
            Phase::Data(left) => {
                data.push(byte);
                if left == 1 {
                    Phase::DataEnd { cr: false }
                } else {
                    Phase::Data(left - 1)
                }
            }
            Phase::DataEnd { cr } => match (cr, byte) {
                (false, b'\r') => Phase::DataEnd { cr: true },
                (true, b'\n') => Phase::Size {
                    value: 0,
                    digits: 0,
                    line: Line::Digits,
                },
                _ => return Err(ChunkedError),
            },
            Phase::Trailer(field) => trailer_byte(field, &mut at, byte).ok_or(ChunkedError)?,
        };
    }
    Ok((data, body.len(), phase == Phase::Done))
}
