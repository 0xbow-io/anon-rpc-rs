use crate::chunked::{ChunkedDecoder, ChunkedError};
use crate::framing::{BodyFraming, framing};
use crate::head::{HeadError, ResponseHead, parse_head};

const _: () = assert!(usize::BITS <= u64::BITS);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[must_use]
pub struct AwaitingHead {
    request_is_head: bool,
}

#[derive(Debug)]
#[must_use]
pub enum HeadRead {
    More(AwaitingHead),
    Interim {
        next: AwaitingHead,
        used_bytes: usize,
    },
    Final {
        head: ResponseHead,
        body: Body,
        used_bytes: usize,
    },
}

#[derive(Debug)]
#[must_use]
pub enum Body {
    More(BodyReader),
    Done(BodyEnd),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[must_use]
pub struct BodyEnd {
    pub keep_alive: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BodyError {
    Chunked(ChunkedError),
    Truncated,
}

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
    pub fn for_method(method: &str) -> Self {
        Self {
            request_is_head: method == "HEAD",
        }
    }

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

impl Body {
    pub fn keep_alive(&self) -> bool {
        match self {
            Body::More(reader) => reader.keep_alive,
            Body::Done(end) => end.keep_alive,
        }
    }
}

impl BodyReader {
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

    pub fn unframed_bytes(&self) -> Option<u64> {
        match self.rest {
            Rest::Length { left_bytes } => Some(left_bytes),
            Rest::UntilClose => Some(u64::MAX),
            Rest::Chunked(_) => None,
        }
    }

    pub fn took(mut self, bytes: usize) -> Body {
        let taken_bytes = u64::try_from(bytes).unwrap_or(u64::MAX);
        let limit_bytes = self.unframed_bytes();
        assert!(
            limit_bytes.is_some_and(|limit| taken_bytes <= limit),
            "a caller takes unframed body bytes, at most those left"
        );
        if let Rest::Length { left_bytes } = &mut self.rest {
            *left_bytes -= taken_bytes;
            if *left_bytes == 0 {
                return Body::Done(BodyEnd {
                    keep_alive: self.keep_alive,
                });
            }
        }
        Body::More(self)
    }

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
