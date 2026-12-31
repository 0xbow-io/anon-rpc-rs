use std::sync::Arc;

use anon_rpc_nym::kind::Kind;
use anon_rpc_nym::route::Entry;
use poll_loop::{BoxFuture, ByteStream, Net};
use tls_stream::TlsConfig;

use crate::bounds::GATEWAY_ADDRESSES_MAX;
use crate::failure::Failure;

pub(crate) struct Door {
    pub(crate) host: String,
    pub(crate) port: u16,
    pub(crate) tls: bool,
}

impl Door {
    pub(crate) fn of(entry: &Entry) -> Door {
        Door {
            host: entry.host.clone(),
            port: entry.wss_port.unwrap_or(entry.ws_port),
            tls: entry.wss_port.is_some(),
        }
    }
}

pub(crate) type Dialing = BoxFuture<Result<Box<dyn ByteStream>, Failure>>;

pub(crate) fn dial(net: Arc<dyn Net>, tls: Arc<TlsConfig>, door: Door) -> Dialing {
    Box::pin(async move {
        let unavailable = |what: &str| {
            let detail = format!("the gateway {}:{} {what}", door.host, door.port);
            Failure::nym(Kind::GatewayUnavailable, detail)
        };
        let addresses = net.resolve(&door.host, door.port).await;
        let addresses =
            addresses.map_err(|error| unavailable(&format!("did not resolve: {error}")))?;
        let mut last = unavailable("has no address");
        for address in addresses.into_iter().take(GATEWAY_ADDRESSES_MAX) {
            let stream = match net.connect(address).await {
                Ok(stream) => stream,
                Err(error) => {
                    last = unavailable(&format!("refused the connection: {error}"));
                    continue;
                }
            };
            if !door.tls {
                return Ok(stream);
            }
            match tls_stream::connect(&tls, &door.host, stream, &net).await {
                Ok(stream) => return Ok(Box::new(stream) as Box<dyn ByteStream>),
                Err(error) => last = unavailable(&format!("failed its TLS handshake: {error}")),
            }
        }
        Err(last)
    })
}
