use crate::chunked::{ChunkedDecoder, ChunkedError};
use crate::framing::{BodyFraming, framing};
use crate::head::{HeadError, ResponseHead, parse_head};

const _: () = assert!(usize::BITS <= u64::BITS);

/// A response whose head comes next. A reader exists only in this state or as a `BodyReader`,
/// so a body is never read before its head, and no byte is read after the body's end.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[must_use]
pub struct AwaitingHead {
    request_is_head: bool,
}

/// What `AwaitingHead::read` found at the start of its bytes.
#[derive(Debug)]
#[must_use]
pub enum HeadRead {
    /// The head is not complete: read it again from the same start once more bytes arrive.
    More(AwaitingHead),
    /// A 1xx response other than 101 took `used_bytes`; the final response follows it.
    Interim {
        /// The reader for the response after the interim one.
        next: AwaitingHead,
        /// The bytes the interim head took.
        used_bytes: usize,
    },
    /// The final head took `used_bytes`, and its body follows.
    Final {
        /// The final response's head.
        head: ResponseHead,
        /// The body, or its end when the response has none.
        body: Body,
        /// The bytes the head took.
        used_bytes: usize,
    },
}

/// A body still to read, or the end of one.
#[derive(Debug)]
#[must_use]
pub enum Body {
    /// More body bytes follow.
    More(BodyReader),
    /// The body has ended.
    Done(BodyEnd),
}

/// How a body ended.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[must_use]
pub struct BodyEnd {
    /// Whether the connection can carry another request.
    pub keep_alive: bool,
}

/// A body ended before its framing allowed, or its chunked coding is broken.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BodyError {
    /// The chunked coding is broken, or passes a bound of `ChunkedDecoder`.
    Chunked(ChunkedError),
    /// The connection closed before the body's last byte.
    Truncated,
}

/// The reader of a body whose framing the head set.
#[derive(Debug, Clone)]
#[must_use]
pub struct BodyReader {
    rest: Rest,
    keep_alive: bool,
}

#[derive(Debug, Clone)]
enum Rest {
    Length { left_bytes: u64 },
    Chunked(ChunkedDecoder),
    UntilClose,
}

impl AwaitingHead {
    /// The reader of the response to a request with this method.
    pub fn for_method(method: &str) -> Self {
        Self {
            request_is_head: method == "HEAD",
        }
    }

    /// Reads the head `input` begins with.
    pub fn read(self, input: &[u8]) -> Result<HeadRead, HeadError> {
        let Some((head, used_bytes)) = parse_head(input)? else {
            return Ok(HeadRead::More(self));
        };
        assert!(used_bytes > 0, "a head takes bytes");
        assert!(used_bytes <= input.len(), "a head lies in its input");
        if head.is_interim() {
            return Ok(HeadRead::Interim {
                next: self,
                used_bytes,
            });
        }
        let (framing, keep_alive) = framing(&head, self.request_is_head)?;
        let rest = match framing {
            BodyFraming::Empty | BodyFraming::Length(0) => {
                return Ok(HeadRead::Final {
                    head,
                    body: Body::Done(BodyEnd { keep_alive }),
                    used_bytes,
                });
            }
            BodyFraming::Length(left_bytes) => Rest::Length { left_bytes },
            BodyFraming::Chunked => Rest::Chunked(ChunkedDecoder::new()),
            BodyFraming::UntilClose => Rest::UntilClose,
        };
        let body = Body::More(BodyReader { rest, keep_alive });
        Ok(HeadRead::Final {
            head,
            body,
            used_bytes,
        })
    }
}

impl BodyReader {
    /// Appends the body bytes `input` begins with to `out`, and returns what follows them and the
    /// bytes it took: all of `input` while the body goes on, none past its last byte.
    pub fn read(mut self, input: &[u8], out: &mut Vec<u8>) -> Result<(Body, usize), BodyError> {
        let out_before_bytes = out.len();
        let (done, used_bytes) = match &mut self.rest {
            Rest::Length { left_bytes } => {
                let input_bytes = u64::try_from(input.len()).unwrap_or(u64::MAX);
                let take_bytes = input_bytes.min(*left_bytes);
                let take = usize::try_from(take_bytes).unwrap_or(input.len());
                out.extend_from_slice(input.get(..take).unwrap_or_default());
                *left_bytes -= take_bytes;
                (*left_bytes == 0, take)
            }
            Rest::Chunked(decoder) => {
                let used = decoder.decode(input, out).map_err(BodyError::Chunked)?;
                (decoder.is_done(), used)
            }
            Rest::UntilClose => {
                out.extend_from_slice(input);
                (false, input.len())
            }
        };
        assert!(
            used_bytes <= input.len(),
            "a body takes no more than its input"
        );
        assert!(
            out.len() - out_before_bytes <= used_bytes,
            "a body's data comes from its bytes"
        );
        if !done {
            assert!(
                used_bytes == input.len(),
                "a body that goes on takes all its input"
            );
            return Ok((Body::More(self), used_bytes));
        }
        let end = BodyEnd {
            keep_alive: self.keep_alive,
        };
        Ok((Body::Done(end), used_bytes))
    }

    /// The end of a body whose connection closed: only a body read until the close ends there.
    pub fn close(self) -> Result<BodyEnd, BodyError> {
        match self.rest {
            Rest::UntilClose => {
                assert!(
                    !self.keep_alive,
                    "a body read until the close ends the connection"
                );
                Ok(BodyEnd { keep_alive: false })
            }
            Rest::Length { .. } | Rest::Chunked(_) => Err(BodyError::Truncated),
        }
    }
}
