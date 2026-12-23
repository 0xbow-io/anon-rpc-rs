use std::{
    pin::Pin,
    task::{Context, Poll, ready},
};

use http1::{ACCEPT_ENCODING, CodingError, DECODED_PER_WIRE_MAX, GZIP, Gunzip};

use crate::{Body, Error, ErrorCode, Headers, body::Stream};

pub(crate) const GUNZIP_TURNS_MAX: u32 = 64;

pub(crate) fn ask(headers: &mut Headers) -> bool {
    let open = http1::offers_gzip(headers.iter().map(|(name, _)| name));
    (open || sim_canary!("gzip-asked-over-caller-coding"))
        && headers.append(ACCEPT_ENCODING, GZIP).is_ok()
}

pub(crate) fn decodes(asked: bool, headers: &mut Headers, body: &http1::Body) -> bool {
    let decodes = asked
        && matches!(body, http1::Body::More(_))
        && http1::is_gzip(headers.get_all("content-encoding"));
    if decodes && !sim_canary!("gzip-keeps-length") {
        headers.remove("content-encoding");
        headers.remove("content-length");
    }
    decodes
}

pub(crate) fn gunzipped(body: Body) -> Body {
    let decoded_per_wire_max = if sim_canary!("gzip-bomb-unbounded") {
        u64::MAX
    } else {
        DECODED_PER_WIRE_MAX
    };
    Body::from_stream(Gunzipped {
        encoded: body,
        gunzip: Gunzip::new(decoded_per_wire_max),
        held: Vec::new(),
        held_at: 0,
        ended: false,
    })
}

struct Gunzipped {
    encoded: Body,
    gunzip: Gunzip,
    held: Vec<u8>,
    held_at: usize,
    ended: bool,
}

impl Gunzipped {
    fn decode_held(&mut self) -> Option<Result<Vec<u8>, Error>> {
        let mut input = self.held.get(self.held_at..).unwrap_or_default();
        let input_before_bytes = input.len();
        let mut out = Vec::new();
        let decoded = self.gunzip.decode(&mut input, &mut out);
        self.held_at += input_before_bytes - input.len();
        if let Err(error) = decoded {
            self.ended = true;
            return Some(Err(coding_error(error)));
        }
        assert!(
            self.held_at <= self.held.len(),
            "a decode takes held bytes only"
        );
        (!out.is_empty()).then_some(Ok(out))
    }

    fn end(&mut self) -> Option<Result<Vec<u8>, Error>> {
        self.ended = true;
        match self.gunzip.finish() {
            Ok(()) => None,
            Err(CodingError::Truncated) if sim_canary!("gzip-truncated-ends-clean") => None,
            Err(error) => Some(Err(coding_error(error))),
        }
    }
}

impl Stream for Gunzipped {
    type Item = Result<Vec<u8>, Error>;

    fn poll_next(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Option<Self::Item>> {
        let this = self.get_mut();
        for _ in 0..GUNZIP_TURNS_MAX {
            if this.ended {
                return Poll::Ready(None);
            }
            if this.held_at < this.held.len() {
                if let Some(item) = this.decode_held() {
                    return Poll::Ready(Some(item));
                }
                continue;
            }
            match ready!(Pin::new(&mut this.encoded).poll_next(cx)) {
                Some(Ok(chunk)) => (this.held, this.held_at) = (chunk, 0),
                Some(Err(error)) => {
                    this.ended = true;
                    return Poll::Ready(Some(Err(error)));
                }
                None => return Poll::Ready(this.end()),
            }
        }
        cx.waker().wake_by_ref();
        Poll::Pending
    }
}

fn coding_error(error: CodingError) -> Error {
    match error {
        CodingError::Corrupt(_) => Error::new(ErrorCode::ProtocolError, "HTTP: invalid gzip body"),
        CodingError::Truncated => Error::new(
            ErrorCode::ProtocolError,
            "HTTP: the gzip body ends inside a member",
        ),
        CodingError::TooLarge => Error::new(
            ErrorCode::TooLarge,
            "HTTP: the gzip body decodes past its bound",
        ),
    }
}
