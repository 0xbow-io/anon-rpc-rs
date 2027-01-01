use std::sync::Arc;

use anon_rpc_nox::claim::BATCH_CONTENT_TYPE;
use anon_rpc_nox::client::{Purpose, Request as Outgoing};
use anon_rpc_nox::directory::Directory;
use anon_rpc_nox::kind::Error;
use anon_rpc_nox::pinned::PINNED;
use channel::oneshot;
use poll_loop::{BoxFuture, Net};
use tls_stream::TlsConfig;

use crate::bounds::{CLAIM_GRACE_MS, PACKET_MS_MAX};
use crate::fetch;
use crate::https::{Conn, Method, Request, Response};

pub const PACKETS_PATH: &str = "/api/v1/packets";
pub const CLAIM_PATH: &str = "/api/v1/responses/claim";
const OCTETS: &str = "application/octet-stream";
const JSON: &str = "application/json";
const TOO_MANY_REQUESTS: u16 = 429;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Delivered {
    Accepted,
    Batch(Vec<u8>),
    Empty,
    Busy(Vec<u8>),
    Refused,
    Unreachable,
}

pub trait Transport: Send + 'static {
    type Conn: Send + 'static;

    fn directory(
        &mut self,
        early: Option<oneshot::Sender<Directory>>,
    ) -> BoxFuture<Result<Directory, Error>>;

    fn send(
        &mut self,
        requests: Vec<Outgoing>,
        conn: Option<Self::Conn>,
    ) -> BoxFuture<(Option<Self::Conn>, Vec<Delivered>)>;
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

fn delivered(outgoing: Outgoing, response: Response) -> Delivered {
    let batch = response
        .content_type
        .is_some_and(|kind| kind.starts_with(BATCH_CONTENT_TYPE));
    match (outgoing.purpose, response.status) {
        (Purpose::Packet, 200..=299) => Delivered::Accepted,
        (Purpose::Claim, 204) => Delivered::Empty,
        (Purpose::Claim, 200) if batch => Delivered::Batch(response.body),
        (_, TOO_MANY_REQUESTS) => Delivered::Busy(outgoing.body),
        (_, 500..=599) => Delivered::Unreachable,
        _ => Delivered::Refused,
    }
}

impl Transport for HttpsTransport {
    type Conn = Conn;

    fn directory(
        &mut self,
        early: Option<oneshot::Sender<Directory>>,
    ) -> BoxFuture<Result<Directory, Error>> {
        let (net, tls) = (Arc::clone(&self.net), Arc::clone(&self.tls));
        Box::pin(async move { Box::pin(fetch::fetch(&net, &tls, &PINNED, early)).await })
    }

    fn send(
        &mut self,
        outgoing: Vec<Outgoing>,
        conn: Option<Conn>,
    ) -> BoxFuture<(Option<Conn>, Vec<Delivered>)> {
        let (net, tls) = (Arc::clone(&self.net), Arc::clone(&self.tls));
        Box::pin(async move {
            let Some(host) = outgoing.first().map(|first| first.host.as_str()) else {
                return (conn, Vec::new());
            };
            let mut conn = conn.unwrap_or_else(|| Conn::new(host));
            let count = outgoing.len();
            let requests: Vec<Request<'_>> = outgoing.iter().map(request).collect();
            let (responses, error) = conn.send_all(&net, &tls, &requests).await;
            let mut answers: Vec<Delivered> = responses
                .into_iter()
                .zip(outgoing)
                .map(|(response, outgoing)| delivered(outgoing, response))
                .collect();
            answers.resize(count, Delivered::Unreachable);
            (error.is_none().then_some(conn), answers)
        })
    }
}

fn request(outgoing: &Outgoing) -> Request<'_> {
    let (path, content_type, timeout_ms) = match outgoing.purpose {
        Purpose::Packet => (PACKETS_PATH, OCTETS, PACKET_MS_MAX),
        Purpose::Claim => (
            CLAIM_PATH,
            JSON,
            u64::from(outgoing.wait_ms) + CLAIM_GRACE_MS,
        ),
    };
    Request {
        method: Method::Post,
        path,
        content_type: Some(content_type),
        body: &outgoing.body,
        timeout_ms,
    }
}
