use std::net::SocketAddr;
use std::sync::Arc;

use rustls::client::Resumption;
use rustls::pki_types::{CertificateDer, ServerName};
use rustls::{ClientConfig, RootCertStore};
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::TcpStream;
use tokio_rustls::TlsConnector;
use tokio_rustls::client::TlsStream;

use crate::scenario::{self, Client, NAME, Scenario};

struct Theirs {
    connector: TlsConnector,
}

impl Client for Theirs {
    type Conn = TlsStream<TcpStream>;

    async fn open(&self, address: SocketAddr) -> Self::Conn {
        let socket = TcpStream::connect(address).await.expect("connects");
        socket.set_nodelay(true).expect("no delay");
        let name = ServerName::try_from(NAME).expect("a name");
        self.connector
            .connect(name, socket)
            .await
            .expect("a handshake")
    }

    async fn echo(&self, conn: &mut Self::Conn, block: &[u8], back: &mut [u8]) {
        conn.write_all(block).await.expect("writes");
        conn.read_exact(back).await.expect("reads");
    }

    async fn close(&self, mut conn: Self::Conn) {
        conn.shutdown().await.expect("closes");
    }
}

pub(crate) fn run(scenario: Scenario, address: SocketAddr, root: &[u8]) -> String {
    let mut roots = RootCertStore {
        roots: webpki_roots::TLS_SERVER_ROOTS.to_vec(),
    };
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
    config.resumption = Resumption::disabled();
    let client = Theirs {
        connector: TlsConnector::from(Arc::new(config)),
    };
    let runtime = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .expect("a current-thread runtime");
    runtime.block_on(scenario::run(&client, scenario, address))
}
