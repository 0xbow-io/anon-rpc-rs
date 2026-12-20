use std::future::Future;
use std::io;
use std::net::{Ipv4Addr, SocketAddr};
use std::pin::Pin;
use std::sync::Arc;
use std::task::{Context, Poll};

use http_body_util::{BodyExt as _, Full};
use hyper::Uri;
use hyper::body::Bytes;
use hyper::rt::{Read, ReadBufCursor, Write};
use hyper_util::client::legacy::Client as Legacy;
use hyper_util::client::legacy::connect::{Connected, Connection};
use hyper_util::rt::{TokioExecutor, TokioIo};
use rustls::client::Resumption;
use rustls::pki_types::{CertificateDer, ServerName};
use rustls::{ClientConfig, RootCertStore};
use tokio::net::TcpStream;
use tokio_rustls::TlsConnector;
use tokio_rustls::client::TlsStream;

use crate::scenario::{self, Client, HOST, Kind, REQUEST, Scenario};

#[derive(Clone)]
struct Connector {
    tls: TlsConnector,
    port: u16,
}

struct Tls(TokioIo<TlsStream<TcpStream>>);

impl Connection for Tls {
    fn connected(&self) -> Connected {
        Connected::new()
    }
}

impl Read for Tls {
    fn poll_read(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: ReadBufCursor<'_>,
    ) -> Poll<io::Result<()>> {
        Pin::new(&mut self.0).poll_read(cx, buf)
    }
}

impl Write for Tls {
    fn poll_write(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: &[u8],
    ) -> Poll<io::Result<usize>> {
        Pin::new(&mut self.0).poll_write(cx, buf)
    }

    fn poll_flush(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        Pin::new(&mut self.0).poll_flush(cx)
    }

    fn poll_shutdown(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        Pin::new(&mut self.0).poll_shutdown(cx)
    }
}

type Connecting = Pin<Box<dyn Future<Output = io::Result<Tls>> + Send>>;

impl tower_service::Service<Uri> for Connector {
    type Response = Tls;
    type Error = io::Error;
    type Future = Connecting;

    fn poll_ready(&mut self, _cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        Poll::Ready(Ok(()))
    }

    fn call(&mut self, _uri: Uri) -> Connecting {
        let tls = self.tls.clone();
        let port = self.port;
        Box::pin(async move {
            let socket = TcpStream::connect(SocketAddr::from((Ipv4Addr::LOCALHOST, port))).await?;
            socket.set_nodelay(true)?;
            let name = ServerName::try_from(HOST).expect("a name");
            Ok(Tls(TokioIo::new(tls.connect(name, socket).await?)))
        })
    }
}

struct Theirs {
    client: Legacy<Connector, Full<Bytes>>,
    base: String,
}

impl Client for Theirs {
    async fn call(&self, kind: Kind) -> usize {
        let uri = format!("{}{}", self.base, kind.path());
        let request = match kind {
            Kind::Small | Kind::Cold => hyper::Request::post(uri)
                .header("content-type", "application/json")
                .body(Full::new(Bytes::from_static(REQUEST))),
            Kind::Big => hyper::Request::get(uri).body(Full::new(Bytes::new())),
        };
        let response = self
            .client
            .request(request.expect("a request"))
            .await
            .expect("a response");
        assert_eq!(response.status(), 200);
        let body = response.into_body().collect().await.expect("the body");
        body.to_bytes().len()
    }
}

pub(crate) struct Setup {
    pub(crate) resume: bool,
    pub(crate) multi_thread: bool,
}

pub(crate) fn run(
    scenario: Scenario,
    port: u16,
    root: &[u8],
    setup: &Setup,
    timed: bool,
) -> String {
    let mut roots = RootCertStore::empty();
    roots
        .add(CertificateDer::from(root.to_vec()))
        .expect("the test root");
    let provider = Arc::new(rustls::crypto::ring::default_provider());
    let mut config = ClientConfig::builder_with_provider(provider)
        .with_safe_default_protocol_versions()
        .expect("the versions")
        .with_root_certificates(roots)
        .with_no_client_auth();
    config.alpn_protocols = vec![b"http/1.1".to_vec()];
    if !setup.resume {
        config.resumption = Resumption::disabled();
    }
    let connector = Connector {
        tls: TlsConnector::from(Arc::new(config)),
        port,
    };
    let client = Theirs {
        client: Legacy::builder(TokioExecutor::new()).build(connector),
        base: format!("https://{HOST}:{port}"),
    };
    let mut builder = if setup.multi_thread {
        tokio::runtime::Builder::new_multi_thread()
    } else {
        tokio::runtime::Builder::new_current_thread()
    };
    let runtime = builder.enable_all().build().expect("a runtime");
    runtime.block_on(scenario::run(client, scenario, timed))
}
