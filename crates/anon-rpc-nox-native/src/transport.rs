use std::sync::Arc;

use anon_rpc_nox::claim::BATCH_CONTENT_TYPE;
use anon_rpc_nox::client::{Purpose, Request as Outgoing};
use anon_rpc_nox::directory::Directory;
use anon_rpc_nox::kind::Error;
use anon_rpc_nox::pinned::PINNED;
use poll_loop::{BoxFuture, Net};
use tls_stream::TlsConfig;

use crate::bounds::{CLAIM_GRACE_MS, PACKET_MS_MAX};
use crate::fetch;
use crate::https::{Conn, Method, Request, Response};

pub const PACKETS_PATH: &str = "/api/v1/packets";
pub const CLAIM_PATH: &str = "/api/v1/responses/claim";
const OCTETS: &str = "application/octet-stream";
const JSON: &str = "application/json";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Delivered {
    Accepted,
    Batch(Vec<u8>),
    Empty,
    Refused,
    Unreachable,
}

pub trait Transport: Send + 'static {
    type Conn: Send + 'static;

    fn directory(&mut self) -> BoxFuture<Result<Directory, Error>>;

    fn send(
        &mut self,
        request: Outgoing,
        conn: Option<Self::Conn>,
    ) -> BoxFuture<(Option<Self::Conn>, Delivered)>;
}

pub struct HttpsTransport {
    net: Arc<dyn Net>,
    tls: Arc<TlsConfig>,
}

impl HttpsTransport {
    pub fn new(net: Arc<dyn Net>, tls: Arc<TlsConfig>) -> HttpsTransport {
        HttpsTransport { net, tls }
    }
}

fn delivered(
    purpose: Purpose,
    status: u16,
    content_type: Option<&str>,
    body: Vec<u8>,
) -> Delivered {
    match (purpose, status) {
        (Purpose::Packet, 200..=299) => Delivered::Accepted,
        (Purpose::Claim, 204) => Delivered::Empty,
        (Purpose::Claim, 200)
            if content_type.is_some_and(|kind| kind.starts_with(BATCH_CONTENT_TYPE)) =>
        {
            Delivered::Batch(body)
        }
        (_, 500..=599) => Delivered::Unreachable,
        _ => Delivered::Refused,
    }
}

impl Transport for HttpsTransport {
    type Conn = Conn;

    fn directory(&mut self) -> BoxFuture<Result<Directory, Error>> {
        let (net, tls) = (Arc::clone(&self.net), Arc::clone(&self.tls));
        Box::pin(async move { fetch::fetch(&net, &tls, &PINNED).await })
    }

    fn send(
        &mut self,
        outgoing: Outgoing,
        conn: Option<Conn>,
    ) -> BoxFuture<(Option<Conn>, Delivered)> {
        let (net, tls) = (Arc::clone(&self.net), Arc::clone(&self.tls));
        Box::pin(async move {
            let mut conn = conn.unwrap_or_else(|| Conn::new(&outgoing.host));
            let (path, content_type, timeout_ms) = match outgoing.purpose {
                Purpose::Packet => (PACKETS_PATH, OCTETS, PACKET_MS_MAX),
                Purpose::Claim => (
                    CLAIM_PATH,
                    JSON,
                    u64::from(outgoing.wait_ms) + CLAIM_GRACE_MS,
                ),
            };
            let request = Request {
                method: Method::Post,
                path,
                content_type: Some(content_type),
                body: &outgoing.body,
                timeout_ms,
            };
            match conn.send(&net, &tls, request).await {
                Ok(Response {
                    status,
                    content_type,
                    body,
                }) => {
                    let answer = delivered(outgoing.purpose, status, content_type.as_deref(), body);
                    (Some(conn), answer)
                }
                Err(_) => (None, Delivered::Unreachable),
            }
        })
    }
}
