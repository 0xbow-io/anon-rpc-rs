use std::{
    fmt,
    task::{Context, Poll},
};

use alloy_json_rpc::{RequestPacket, ResponsePacket};
use alloy_transport::{TransportError, TransportErrorKind, TransportFut};
use http::{Request, Uri, header::CONTENT_TYPE};
use http_body_util::BodyExt as _;

use crate::{AnonRpcWorker, Body};

/// An alloy transport that sends JSON-RPC requests through an
/// [`AnonRpcWorker`]. Create one with [`AnonRpcWorker::alloy_transport`].
#[derive(Clone)]
pub struct AnonRpcTransport {
    worker: AnonRpcWorker,
    url: Uri,
}

impl fmt::Debug for AnonRpcTransport {
    /// Omits the endpoint URL, which can carry an API key.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AnonRpcTransport").finish_non_exhaustive()
    }
}

impl AnonRpcWorker {
    /// An alloy transport for the JSON-RPC endpoint at `url`, for
    /// `alloy_rpc_client::RpcClient::new(worker.alloy_transport(url), false)`.
    pub fn alloy_transport(&self, url: Uri) -> AnonRpcTransport {
        AnonRpcTransport {
            worker: self.clone(),
            url,
        }
    }
}

impl AnonRpcTransport {
    async fn send(self, packet: RequestPacket) -> Result<ResponsePacket, TransportError> {
        let mut request = Request::post(self.url).header(CONTENT_TYPE, "application/json");
        for (name, value) in packet.headers().iter() {
            request = request.header(name, value);
        }
        let body = packet.serialize().map_err(TransportError::ser_err)?;
        let request = request
            .body(Body::from(body.get().to_owned()))
            .map_err(TransportErrorKind::custom)?;

        let response = self
            .worker
            .fetch(request)
            .await
            .map_err(TransportErrorKind::custom)?;
        let status = response.status();
        let body = response
            .into_body()
            .collect()
            .await
            .map_err(TransportErrorKind::custom)?
            .to_bytes();

        if !status.is_success() {
            if let Ok(packet) = serde_json::from_slice::<ResponsePacket>(&body)
                && packet.is_error()
            {
                return Ok(packet);
            }
            return Err(TransportErrorKind::http_error(
                status.as_u16(),
                String::from_utf8_lossy(&body).into_owned(),
            ));
        }
        serde_json::from_slice(&body)
            .map_err(|e| TransportError::deser_err(e, String::from_utf8_lossy(&body)))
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
