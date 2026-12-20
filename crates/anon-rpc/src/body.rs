use std::{
    fmt,
    future::Future,
    future::poll_fn,
    pin::Pin,
    task::{Context, Poll, ready},
};

use poll_loop::BoxFuture;

use crate::{Error, ErrorCode};

pub trait Stream {
    type Item;

    fn poll_next(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Option<Self::Item>>;
}

impl<S: Stream + Unpin + ?Sized> Stream for Box<S> {
    type Item = S::Item;

    fn poll_next(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Option<S::Item>> {
        Pin::new(&mut **self).poll_next(cx)
    }
}

pub(crate) type Chunks = Pin<Box<dyn Stream<Item = Result<Vec<u8>, Error>> + Send>>;

pub struct Body {
    kind: Kind,
}

enum Kind {
    Static(&'static [u8]),
    Owned(Vec<u8>),
    Stream(Chunks),
    Ended,
}

impl Body {
    pub fn empty() -> Body {
        Body { kind: Kind::Ended }
    }

    pub fn from_stream<S>(stream: S) -> Body
    where
        S: Stream<Item = Result<Vec<u8>, Error>> + Send + 'static,
    {
        Body {
            kind: Kind::Stream(Box::pin(stream)),
        }
    }

    pub(crate) fn chunks(chunks: Chunks) -> Body {
        Body {
            kind: Kind::Stream(chunks),
        }
    }

    pub fn is_end(&self) -> bool {
        match &self.kind {
            Kind::Static(bytes) => bytes.is_empty(),
            Kind::Owned(bytes) => bytes.is_empty(),
            Kind::Stream(_) => false,
            Kind::Ended => true,
        }
    }

    pub fn exact_len(&self) -> Option<u64> {
        self.full()
            .map(|bytes| u64::try_from(bytes.len()).unwrap_or(u64::MAX))
    }

    pub(crate) fn full(&self) -> Option<&[u8]> {
        match &self.kind {
            Kind::Static(bytes) => Some(bytes),
            Kind::Owned(bytes) => Some(bytes),
            Kind::Stream(_) => None,
            Kind::Ended => Some(&[]),
        }
    }

    pub async fn next_chunk(&mut self) -> Option<Result<Vec<u8>, Error>> {
        poll_fn(|cx| Pin::new(&mut *self).poll_next(cx)).await
    }

    pub async fn bytes(mut self) -> Result<Vec<u8>, Error> {
        match &mut self.kind {
            Kind::Owned(bytes) => return Ok(std::mem::take(bytes)),
            Kind::Static(bytes) => return Ok(bytes.to_vec()),
            Kind::Ended => return Ok(Vec::new()),
            Kind::Stream(_) => {}
        }
        let mut all = Vec::new();
        // Bound: each turn takes one chunk of a stream that its source ends.
        while let Some(chunk) = self.next_chunk().await {
            let chunk = chunk?;
            if all.is_empty() {
                all = chunk;
            } else {
                all.extend_from_slice(&chunk);
            }
        }
        Ok(all)
    }

    #[must_use]
    pub(crate) fn holding<G: Send + Unpin + 'static>(self, guard: G) -> Body {
        match self.kind {
            Kind::Stream(chunks) => Body::chunks(Box::pin(Holding {
                chunks,
                guard: Some(guard),
            })),
            kind => Body { kind },
        }
    }

    #[must_use]
    pub(crate) fn until(self, deadline: BoxFuture<Result<(), poll_loop::NetError>>) -> Body {
        match self.kind {
            Kind::Stream(chunks) => Body::chunks(Box::pin(Until {
                chunks: Some(chunks),
                deadline,
            })),
            kind => Body { kind },
        }
    }
}

impl Stream for Body {
    type Item = Result<Vec<u8>, Error>;

    fn poll_next(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Option<Self::Item>> {
        let next = match std::mem::replace(&mut self.kind, Kind::Ended) {
            Kind::Static(bytes) if !bytes.is_empty() => Some(Ok(bytes.to_vec())),
            Kind::Owned(bytes) if !bytes.is_empty() => Some(Ok(bytes)),
            Kind::Static(_) | Kind::Owned(_) | Kind::Ended => None,
            Kind::Stream(mut chunks) => {
                let next = chunks.as_mut().poll_next(cx);
                match next {
                    Poll::Pending => {
                        self.kind = Kind::Stream(chunks);
                        return Poll::Pending;
                    }
                    Poll::Ready(Some(Ok(chunk))) => {
                        self.kind = Kind::Stream(chunks);
                        Some(Ok(chunk))
                    }
                    Poll::Ready(other) => other,
                }
            }
        };
        Poll::Ready(next)
    }
}

impl Default for Body {
    fn default() -> Body {
        Body::empty()
    }
}

impl fmt::Debug for Body {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self.kind {
            Kind::Static(_) | Kind::Owned(_) | Kind::Ended => "Body(Full)",
            Kind::Stream(_) => "Body(Stream)",
        })
    }
}

impl From<Vec<u8>> for Body {
    fn from(bytes: Vec<u8>) -> Body {
        Body {
            kind: Kind::Owned(bytes),
        }
    }
}

impl From<String> for Body {
    fn from(text: String) -> Body {
        Body::from(text.into_bytes())
    }
}

impl From<&'static [u8]> for Body {
    fn from(bytes: &'static [u8]) -> Body {
        Body {
            kind: Kind::Static(bytes),
        }
    }
}

impl From<&'static str> for Body {
    fn from(text: &'static str) -> Body {
        Body::from(text.as_bytes())
    }
}

struct Holding<G> {
    chunks: Chunks,
    guard: Option<G>,
}

impl<G: Unpin> Stream for Holding<G> {
    type Item = Result<Vec<u8>, Error>;

    fn poll_next(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Option<Self::Item>> {
        let this = self.get_mut();
        if this.guard.is_none() {
            return Poll::Ready(None);
        }
        let next = ready!(this.chunks.as_mut().poll_next(cx));
        if !matches!(next, Some(Ok(_))) {
            this.guard = None;
        }
        Poll::Ready(next)
    }
}

struct Until {
    chunks: Option<Chunks>,
    deadline: BoxFuture<Result<(), poll_loop::NetError>>,
}

impl Stream for Until {
    type Item = Result<Vec<u8>, Error>;

    fn poll_next(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Option<Self::Item>> {
        let this = self.get_mut();
        let Some(chunks) = this.chunks.as_mut() else {
            return Poll::Ready(None);
        };
        if Future::poll(this.deadline.as_mut(), cx).is_ready() {
            this.chunks = None;
            return Poll::Ready(Some(Err(Error::new(
                ErrorCode::Timeout,
                "the response did not finish in time",
            ))));
        }
        let next = ready!(chunks.as_mut().poll_next(cx));
        if !matches!(next, Some(Ok(_))) {
            this.chunks = None;
        }
        Poll::Ready(next)
    }
}
