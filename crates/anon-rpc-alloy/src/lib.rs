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
    fmt,
    task::{Context, Poll},
};

use alloy_json_rpc::{RequestPacket, ResponsePacket};
use alloy_transport::{TransportError, TransportErrorKind, TransportFut};
use anon_rpc::{AnonRpcWorker, Body, Request};

#[derive(Clone)]
pub struct AnonRpcTransport {
    worker: AnonRpcWorker,
    url: String,
}

impl fmt::Debug for AnonRpcTransport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AnonRpcTransport").finish_non_exhaustive()
    }
}

impl AnonRpcTransport {
    pub fn new(worker: AnonRpcWorker, url: impl Into<String>) -> AnonRpcTransport {
        AnonRpcTransport {
            worker,
            url: url.into(),
        }
    }

    async fn send(self, packet: RequestPacket) -> Result<ResponsePacket, TransportError> {
        let mut request = Request::post(self.url)
            .header("content-type", "application/json")
            .map_err(TransportErrorKind::custom)?;
        for (name, value) in &packet.headers() {
            request
                .headers
                .append(name.as_str(), value.as_bytes())
                .map_err(TransportErrorKind::custom)?;
        }
        let body = packet.serialize().map_err(TransportError::ser_err)?;
        let request = request.with_body(Body::from(body.get().to_owned()));
        let response = self
            .worker
            .fetch(request)
            .await
            .map_err(TransportErrorKind::custom)?;
        let status = response.status();
        let body = response
            .into_body()
            .bytes()
            .await
            .map_err(TransportErrorKind::custom)?;
        if !(200..300).contains(&status) {
            if let Ok(packet) = serde_json::from_slice::<ResponsePacket>(&body)
                && packet.is_error()
            {
                return Ok(packet);
            }
            return Err(TransportErrorKind::http_error(
                status,
                String::from_utf8_lossy(&body).into_owned(),
            ));
        }
        serde_json::from_slice(&body)
            .map_err(|error| TransportError::deser_err(error, String::from_utf8_lossy(&body)))
    }
}

impl tower_service::Service<RequestPacket> for AnonRpcTransport {
    type Response = ResponsePacket;
    type Error = TransportError;
    type Future = TransportFut<'static>;

    fn poll_ready(&mut self, _cx: &mut Context<'_>) -> Poll<Result<(), TransportError>> {
        Poll::Ready(Ok(()))
    }

    fn call(&mut self, packet: RequestPacket) -> TransportFut<'static> {
        Box::pin(self.clone().send(packet))
    }
}
