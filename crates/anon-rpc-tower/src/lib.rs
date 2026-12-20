#![doc = include_str!("../README.md")]
#![cfg_attr(
    not(test),
    deny(
        clippy::expect_used,
        clippy::get_unwrap,
        clippy::indexing_slicing,
        clippy::panic,
        clippy::todo,
        clippy::unimplemented,
        clippy::unreachable,
        clippy::unwrap_used
    )
)]

use std::{
    future::{Future, poll_fn},
    pin::Pin,
    task::{Context, Poll},
};

use anon_rpc::{AnonRpcWorker, Body, Error, ErrorCode, Method, Redirect, RequestFields, Stream};
use bytes::{Buf, Bytes};
use http_body::{Frame, SizeHint};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResponseUrl(pub String);

#[derive(Clone, Debug)]
pub struct AnonRpcService {
    worker: AnonRpcWorker,
}

impl AnonRpcService {
    pub fn new(worker: AnonRpcWorker) -> AnonRpcService {
        AnonRpcService { worker }
    }

    pub fn worker(&self) -> &AnonRpcWorker {
        &self.worker
    }
}

impl From<AnonRpcWorker> for AnonRpcService {
    fn from(worker: AnonRpcWorker) -> AnonRpcService {
        AnonRpcService::new(worker)
    }
}

pub type ResponseFuture =
    Pin<Box<dyn Future<Output = Result<http::Response<ResponseBody>, Error>> + Send>>;

impl<B> tower_service::Service<http::Request<B>> for AnonRpcService
where
    B: http_body::Body + Send + 'static,
    B::Data: Send,
{
    type Response = http::Response<ResponseBody>;
    type Error = Error;
    type Future = ResponseFuture;

    fn poll_ready(&mut self, _cx: &mut Context<'_>) -> Poll<Result<(), Error>> {
        Poll::Ready(Ok(()))
    }

    fn call(&mut self, request: http::Request<B>) -> ResponseFuture {
        let worker = self.worker.clone();
        Box::pin(async move {
            let request = into_request(request).await?;
            let response = worker.fetch(request).await?;
            from_response(response)
        })
    }
}

pub async fn into_request<B>(request: http::Request<B>) -> Result<anon_rpc::Request, Error>
where
    B: http_body::Body + Send + 'static,
    B::Data: Send,
{
    let (mut parts, body) = request.into_parts();
    let method = Method::new(parts.method.as_str())?;
    let mut converted = anon_rpc::Request::new(method, parts.uri.to_string());
    for (name, value) in &parts.headers {
        converted.headers.append(name.as_str(), value.as_bytes())?;
    }
    if let Some(redirect) = parts.extensions.remove::<Redirect>() {
        converted.redirect = redirect;
    }
    converted.fields = parts.extensions.remove::<RequestFields>();
    converted.body = into_body(body).await?;
    Ok(converted)
}

async fn into_body<B>(body: B) -> Result<Body, Error>
where
    B: http_body::Body + Send + 'static,
    B::Data: Send,
{
    let mut body = Box::pin(body);
    if body.is_end_stream() {
        return Ok(Body::empty());
    }
    let Some(first) = poll_fn(|cx| body.as_mut().poll_frame(cx)).await else {
        return Ok(Body::empty());
    };
    let first = data(first)?;
    if body.is_end_stream() {
        return Ok(Body::from(first.unwrap_or_default()));
    }
    Ok(Body::from_stream(Incoming { first, body }))
}

fn data<D: Buf, E>(frame: Result<Frame<D>, E>) -> Result<Option<Vec<u8>>, Error> {
    let frame =
        frame.map_err(|_| Error::new(ErrorCode::NetworkError, "request body stream failed"))?;
    Ok(frame.into_data().ok().map(|mut data| {
        let mut bytes = vec![0; data.remaining()];
        data.copy_to_slice(&mut bytes);
        bytes
    }))
}

struct Incoming<B> {
    first: Option<Vec<u8>>,
    body: Pin<Box<B>>,
}

impl<B: http_body::Body> Stream for Incoming<B> {
    type Item = Result<Vec<u8>, Error>;

    fn poll_next(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Option<Self::Item>> {
        if let Some(first) = self.first.take() {
            return Poll::Ready(Some(Ok(first)));
        }
        // Bound: each turn consumes one frame of a body that its source ends.
        loop {
            let frame = match self.body.as_mut().poll_frame(cx) {
                Poll::Pending => return Poll::Pending,
                Poll::Ready(None) => return Poll::Ready(None),
                Poll::Ready(Some(frame)) => frame,
            };
            match data(frame) {
                Err(error) => return Poll::Ready(Some(Err(error))),
                Ok(Some(bytes)) => return Poll::Ready(Some(Ok(bytes))),
                Ok(None) => {}
            }
        }
    }
}

pub fn from_response(response: anon_rpc::Response) -> Result<http::Response<ResponseBody>, Error> {
    let (parts, body) = response.into_parts();
    let mut builder = http::Response::builder().status(parts.status);
    for (name, value) in parts.headers.iter() {
        builder = builder.header(name, value);
    }
    builder
        .extension(ResponseUrl(parts.url))
        .body(ResponseBody(body))
        .map_err(|_| {
            Error::new(
                ErrorCode::ProtocolError,
                "the response head is not valid HTTP",
            )
        })
}

#[derive(Debug)]
pub struct ResponseBody(Body);

impl ResponseBody {
    pub fn into_inner(self) -> Body {
        self.0
    }
}

impl http_body::Body for ResponseBody {
    type Data = Bytes;
    type Error = Error;

    fn poll_frame(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
    ) -> Poll<Option<Result<Frame<Bytes>, Error>>> {
        Pin::new(&mut self.0)
            .poll_next(cx)
            .map(|chunk| chunk.map(|chunk| chunk.map(|bytes| Frame::data(Bytes::from(bytes)))))
    }

    fn is_end_stream(&self) -> bool {
        self.0.is_end()
    }

    fn size_hint(&self) -> SizeHint {
        self.0
            .exact_len()
            .map_or_else(SizeHint::default, SizeHint::with_exact)
    }
}
