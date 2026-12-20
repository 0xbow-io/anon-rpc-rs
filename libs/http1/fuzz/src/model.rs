//! The chunked grammar of `lean/Http1/Spec/Chunked.lean`, one byte at a time: a chunk-size
//! line of 1 to 16 hex digits, then a tail that starts with `;`, a space, a tab or a CR and
//! holds no LF, then an LF, at most 4096 bytes in all; that many data bytes and a line end (CRLF
//! or LF); and after the size-0 chunk, trailer lines up to one that holds only CRs, at most
//! 16384 bytes in all.

use http1::ChunkedError;

const LINE_MAX: u32 = 4096;
const TRAILER_MAX: u32 = 16384;
const DIGITS_MAX: u32 = 16;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Phase {
    Size { value: u64, digits: u32, tail: bool },
    Data(u64),
    DataEnd { cr: bool },
    Trailer { blank: bool },
    Done,
}

fn hex(byte: u8) -> Option<u64> {
    char::from(byte).to_digit(16).map(u64::from)
}

fn size_byte(value: u64, digits: u32, tail: bool, line: u32, byte: u8) -> Option<(Phase, u32)> {
    if line + 1 > LINE_MAX {
        return None;
    }
    if byte == b'\n' {
        if digits == 0 {
            return None;
        }
        let next = if value == 0 {
            Phase::Trailer { blank: true }
        } else {
            Phase::Data(value)
        };
        return Some((next, 0));
    }
    if tail || byte == b'\r' || (matches!(byte, b';' | b' ' | b'\t') && digits > 0) {
        return Some((
            Phase::Size {
                value,
                digits,
                tail: true,
            },
            line + 1,
        ));
    }
    let digit = hex(byte)?;
    if digits >= DIGITS_MAX {
        return None;
    }
    let value = value * 16 + digit;
    Some((
        Phase::Size {
            value,
            digits: digits + 1,
            tail: false,
        },
        line + 1,
    ))
}

/// Reads `body` up to its end: the data, the bytes read and whether the body ended.
pub fn decode(body: &[u8]) -> Result<(Vec<u8>, usize, bool), ChunkedError> {
    let mut phase = Phase::Size {
        value: 0,
        digits: 0,
        tail: false,
    };
    let (mut line, mut trailer) = (0, 0);
    let mut data = Vec::new();
    for (index, &byte) in body.iter().enumerate() {
        phase = match phase {
            Phase::Done => return Ok((data, index, true)),
            Phase::Size {
                value,
                digits,
                tail,
            } => {
                let (next, length) =
                    size_byte(value, digits, tail, line, byte).ok_or(ChunkedError)?;
                line = length;
                next
            }
            Phase::Data(left) => {
                data.push(byte);
                if left == 1 {
                    Phase::DataEnd { cr: false }
                } else {
                    Phase::Data(left - 1)
                }
            }
            Phase::DataEnd { cr } => match byte {
                b'\r' if !cr => Phase::DataEnd { cr: true },
                b'\n' => Phase::Size {
                    value: 0,
                    digits: 0,
                    tail: false,
                },
                _ => return Err(ChunkedError),
            },
            Phase::Trailer { blank } => {
                if trailer + 1 > TRAILER_MAX {
                    return Err(ChunkedError);
                }
                trailer += 1;
                match byte {
                    b'\n' if blank => Phase::Done,
                    b'\n' => Phase::Trailer { blank: true },
                    _ => Phase::Trailer {
                        blank: blank && byte == b'\r',
                    },
                }
            }
        };
    }
    Ok((data, body.len(), phase == Phase::Done))
}
