/// The most bytes of one chunk-size line, extensions and line end included.
pub const CHUNK_LINE_BYTES_MAX: u32 = 4 * 1024;

/// The most bytes of the trailer section after the last chunk, its empty line included.
pub const TRAILER_BYTES_MAX: u32 = 16 * 1024;

/// The most hex digits of a chunk size: as many as a `u64` holds, so a size never overflows.
pub(crate) const CHUNK_SIZE_DIGITS_MAX: u8 = 16;

const _: () = assert!(CHUNK_SIZE_DIGITS_MAX as u32 * 4 == u64::BITS);
const _: () = assert!(CHUNK_SIZE_DIGITS_MAX as u32 + 2 <= CHUNK_LINE_BYTES_MAX);

/// The bytes are no chunked body, or pass `CHUNK_LINE_BYTES_MAX` or `TRAILER_BYTES_MAX`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChunkedError;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum State {
    Size {
        size: u64,
        digits: u8,
        extension: bool,
    },
    Data(u64),
    DataEnd {
        seen_cr: bool,
    },
    Trailer {
        line_empty: bool,
    },
    Done,
}

/// A chunked body's decoder, fed the body's bytes in pieces of any size.
#[derive(Debug, Clone)]
pub struct ChunkedDecoder {
    state: State,
    line_bytes: u32,
    trailer_bytes: u32,
}

impl Default for ChunkedDecoder {
    fn default() -> Self {
        Self::new()
    }
}

const SIZE_START: State = State::Size {
    size: 0,
    digits: 0,
    extension: false,
};

const fn is_separator(byte: u8) -> bool {
    byte == b';' || byte == b' ' || byte == b'\t'
}

impl ChunkedDecoder {
    /// A decoder before the first chunk.
    pub const fn new() -> Self {
        Self {
            state: SIZE_START,
            line_bytes: 0,
            trailer_bytes: 0,
        }
    }

    /// Whether the decoder has read the body's last byte.
    pub const fn is_done(&self) -> bool {
        matches!(self.state, State::Done)
    }

    /// Reads `input` up to the body's end, appends the chunks' data to `out`, and returns the
    /// bytes it took: all of `input` until the body ends, and then none past its last byte.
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
        let State::Data(left) = self.state else {
            self.step(*rest.first().ok_or(ChunkedError)?)?;
            return Ok(1);
        };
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

    fn step(&mut self, byte: u8) -> Result<(), ChunkedError> {
        self.state = match self.state {
            State::Size {
                size,
                digits,
                extension,
            } => self.size_byte(byte, size, digits, extension)?,
            State::DataEnd { seen_cr: false } if byte == b'\r' => State::DataEnd { seen_cr: true },
            State::DataEnd { .. } if byte == b'\n' => SIZE_START,
            State::Trailer { line_empty } => self.trailer_byte(byte, line_empty)?,
            State::DataEnd { .. } | State::Data(_) | State::Done => return Err(ChunkedError),
        };
        Ok(())
    }

    fn size_byte(
        &mut self,
        byte: u8,
        size: u64,
        digits: u8,
        extension: bool,
    ) -> Result<State, ChunkedError> {
        self.line_bytes += 1;
        if self.line_bytes > CHUNK_LINE_BYTES_MAX {
            return Err(ChunkedError);
        }
        if byte == b'\n' {
            if digits == 0 {
                return Err(ChunkedError);
            }
            self.line_bytes = 0;
            return Ok(if size == 0 {
                State::Trailer { line_empty: true }
            } else {
                State::Data(size)
            });
        }
        if extension || byte == b'\r' {
            return Ok(State::Size {
                size,
                digits,
                extension: true,
            });
        }
        if is_separator(byte) && digits > 0 {
            return Ok(State::Size {
                size,
                digits,
                extension: true,
            });
        }
        let digit = ct_hex::nibble(byte).ok_or(ChunkedError)?;
        if digits >= CHUNK_SIZE_DIGITS_MAX {
            return Err(ChunkedError);
        }
        Ok(State::Size {
            size: size << 4 | u64::from(digit),
            digits: digits + 1,
            extension: false,
        })
    }

    fn trailer_byte(&mut self, byte: u8, line_empty: bool) -> Result<State, ChunkedError> {
        self.trailer_bytes += 1;
        if self.trailer_bytes > TRAILER_BYTES_MAX {
            return Err(ChunkedError);
        }
        Ok(if byte != b'\n' {
            State::Trailer {
                line_empty: line_empty && byte == b'\r',
            }
        } else if line_empty {
            State::Done
        } else {
            State::Trailer { line_empty: true }
        })
    }
}
