use std::{
    fmt,
    future::Future as _,
    pin::Pin,
    task::{Context, Poll, ready},
};

use bytes::Bytes;
use futures_util::{Stream, TryStreamExt as _};
use http_body::{Frame, SizeHint};
use http_body_util::{BodyExt as _, StreamBody, combinators::UnsyncBoxBody};

use crate::{Error, ErrorCode, fetch::http_error, worker::Termination};

/// A request or response body.
///
/// A request body is either a byte buffer, which a redirect can resend, or a
/// stream, which it cannot. A response body streams from the network as it
/// arrives; dropping it cancels the transfer.
///
/// Read a body with [`http_body_util::BodyExt`], for example
/// `body.collect().await?.to_bytes()`.
pub struct Body {
    kind: Kind,
}

enum Kind {
    Full(Option<Bytes>),
    Stream(UnsyncBoxBody<Bytes, Error>),
    Incoming {
        body: hyper::body::Incoming,
        termination: Termination,
    },
}

impl Body {
    /// An empty body.
    pub fn empty() -> Self {
        Self {
            kind: Kind::Full(None),
        }
    }

    /// A body read from `stream`. A redirect that needs to resend it fails
    /// with [`ErrorCode::Unsupported`].
    pub fn from_stream<S, B, E>(stream: S) -> Self
    where
        S: Stream<Item = Result<B, E>> + Send + 'static,
        B: Into<Bytes>,
        E: Into<Box<dyn std::error::Error + Send + Sync>>,
    {
        let frames = stream
            .map_ok(|chunk| Frame::data(chunk.into()))
            .map_err(|_| Error::new(ErrorCode::NetworkError, "request body stream failed"));
        Self {
            kind: Kind::Stream(StreamBody::new(frames).boxed_unsync()),
        }
    }

    /// A body read from `stream`, whose errors keep their codes.
    pub(crate) fn from_errors<S>(stream: S) -> Self
    where
        S: Stream<Item = Result<Bytes, Error>> + Send + 'static,
    {
        Self {
            kind: Kind::Stream(StreamBody::new(stream.map_ok(Frame::data)).boxed_unsync()),
        }
    }

    /// The bytes of a whole-buffer body, or the body itself when it streams.
    pub(crate) fn into_full(self) -> Result<Bytes, Self> {
        match self.kind {
            Kind::Full(bytes) => Ok(bytes.unwrap_or_default()),
            kind => Err(Self { kind }),
        }
    }

    pub(crate) fn incoming(body: hyper::body::Incoming, termination: Termination) -> Self {
        Self {
            kind: Kind::Incoming { body, termination },
        }
    }

    /// This body, keeping `guard` until it has been read to its end, has
    /// failed, or is dropped. A whole buffer, or a body already at its end,
    /// drops it at once. Once the end is read, the body reads as ended
    /// whatever then happens to the connection it came on.
    pub(crate) fn holding<G: Send + Unpin + 'static>(self, guard: G) -> Self {
        if matches!(self.kind, Kind::Full(_)) {
            return self;
        }
        if http_body::Body::is_end_stream(&self) {
            return Self::empty();
        }
        Self {
            kind: Kind::Stream(
                Holding {
                    body: self,
                    guard: Some(guard),
                    ended: false,
                }
                .boxed_unsync(),
            ),
        }
    }

    /// This body, failing with [`ErrorCode::Timeout`] if it has not ended by
    /// `deadline`. A whole buffer, or a body already at its end, is returned
    /// as it is.
    pub(crate) fn until(self, deadline: tokio::time::Instant) -> Self {
        if matches!(self.kind, Kind::Full(_)) || http_body::Body::is_end_stream(&self) {
            return self;
        }
        Self {
            kind: Kind::Stream(
                Until {
                    body: self,
                    deadline: Box::pin(tokio::time::sleep_until(deadline)),
                    ended: false,
                }
                .boxed_unsync(),
            ),
        }
    }

    /// A copy of this body for a redirect to resend, or `None` for a stream.
    pub(crate) fn try_clone(&self) -> Option<Self> {
        match &self.kind {
            Kind::Full(bytes) => Some(Self {
                kind: Kind::Full(bytes.clone()),
            }),
            Kind::Stream(_) | Kind::Incoming { .. } => None,
        }
    }
}

impl Default for Body {
    fn default() -> Self {
        Self::empty()
    }
}

impl fmt::Debug for Body {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self.kind {
            Kind::Full(_) => "Body(Full)",
            Kind::Stream(_) => "Body(Stream)",
            Kind::Incoming { .. } => "Body(Incoming)",
        })
    }
}

impl From<Bytes> for Body {
    fn from(bytes: Bytes) -> Self {
        Self {
            kind: Kind::Full((!bytes.is_empty()).then_some(bytes)),
        }
    }
}

impl From<Vec<u8>> for Body {
    fn from(bytes: Vec<u8>) -> Self {
        Bytes::from(bytes).into()
    }
}

impl From<String> for Body {
    fn from(text: String) -> Self {
        Bytes::from(text).into()
    }
}

impl From<&'static [u8]> for Body {
    fn from(bytes: &'static [u8]) -> Self {
        Bytes::from_static(bytes).into()
    }
}

impl From<&'static str> for Body {
    fn from(text: &'static str) -> Self {
        Bytes::from_static(text.as_bytes()).into()
    }
}

impl http_body::Body for Body {
    type Data = Bytes;
    type Error = Error;

    fn poll_frame(
        self: Pin<&mut Self>,
        cx: &mut Context<'_>,
    ) -> Poll<Option<Result<Frame<Bytes>, Error>>> {
        match &mut self.get_mut().kind {
            Kind::Full(bytes) => Poll::Ready(bytes.take().map(|b| Ok(Frame::data(b)))),
            Kind::Stream(body) => Pin::new(body).poll_frame(cx),
            Kind::Incoming { body, termination } => {
                if let Some(error) = termination.poll(cx) {
                    return Poll::Ready(Some(Err(error)));
                }
                let frame = ready!(Pin::new(body).poll_frame(cx));
                Poll::Ready(frame.map(|frame| frame.map_err(http_error)))
            }
        }
    }

    fn is_end_stream(&self) -> bool {
        match &self.kind {
            Kind::Full(bytes) => bytes.is_none(),
            Kind::Stream(body) => body.is_end_stream(),
            Kind::Incoming { body, .. } => body.is_end_stream(),
        }
    }

    fn size_hint(&self) -> SizeHint {
        match &self.kind {
            Kind::Full(bytes) => SizeHint::with_exact(bytes.as_ref().map_or(0, |b| b.len() as u64)),
            Kind::Stream(body) => body.size_hint(),
            Kind::Incoming { body, .. } => body.size_hint(),
        }
    }
}

/// A body that keeps a guard until it ends.
struct Holding<G> {
    body: Body,
    guard: Option<G>,
    ended: bool,
}

impl<G: Unpin> http_body::Body for Holding<G> {
    type Data = Bytes;
    type Error = Error;

    fn poll_frame(
        self: Pin<&mut Self>,
        cx: &mut Context<'_>,
    ) -> Poll<Option<Result<Frame<Bytes>, Error>>> {
        let this = self.get_mut();
        if this.ended {
            return Poll::Ready(None);
        }
        let frame = ready!(Pin::new(&mut this.body).poll_frame(cx));
        if !matches!(frame, Some(Ok(_))) || this.body.is_end_stream() {
            this.ended = true;
            this.guard = None;
        }
        Poll::Ready(frame)
    }

    fn is_end_stream(&self) -> bool {
        self.ended || self.body.is_end_stream()
    }

    fn size_hint(&self) -> SizeHint {
        self.body.size_hint()
    }
}

/// A body that fails with [`ErrorCode::Timeout`] at a deadline, dropping
/// the transfer.
struct Until {
    body: Body,
    deadline: Pin<Box<tokio::time::Sleep>>,
    ended: bool,
}

impl http_body::Body for Until {
    type Data = Bytes;
    type Error = Error;

    fn poll_frame(
        self: Pin<&mut Self>,
        cx: &mut Context<'_>,
    ) -> Poll<Option<Result<Frame<Bytes>, Error>>> {
        let this = self.get_mut();
        if this.ended {
            return Poll::Ready(None);
        }
        // The deadline first: a body that always has data ready still ends.
        if this.deadline.as_mut().poll(cx).is_ready() {
            this.ended = true;
            this.body = Body::empty();
            return Poll::Ready(Some(Err(Error::new(
                ErrorCode::Timeout,
                "the response did not finish in time",
            ))));
        }
        let frame = ready!(Pin::new(&mut this.body).poll_frame(cx));
        if !matches!(frame, Some(Ok(_))) || this.body.is_end_stream() {
            this.ended = true;
        }
        Poll::Ready(frame)
    }

    fn is_end_stream(&self) -> bool {
        self.ended || self.body.is_end_stream()
    }

    fn size_hint(&self) -> SizeHint {
        self.body.size_hint()
    }
}
