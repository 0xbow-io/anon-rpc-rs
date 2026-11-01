//! KPS over QUIC against an in-test quinn server with an rcgen identity.

use std::{future::Future, sync::Arc, time::Duration};

use bytes::Bytes;
use quinn::{VarInt, crypto::rustls::QuicServerConfig};
use rustls::pki_types::{CertificateDer, PrivatePkcs8KeyDer};

use crate::{
    ErrorCode,
    kps::{self, KpsAddr},
};

#[test]
fn wire_codes_follow_the_catalog_order() {
    for (index, code) in (1..).zip(anon_rpc_catalog::ERROR_CODES) {
        let code = ErrorCode::parse(code).unwrap();
        assert_eq!(kps::to_wire(Some(code)), VarInt::from_u32(index));
        assert_eq!(kps::from_wire(VarInt::from_u32(index)), Some(code));
    }
    assert_eq!(kps::to_wire(None), VarInt::from_u32(0));
}

/// A local KPS listener, which serves until the test ends.
pub(crate) struct KpsServer {
    pub(crate) addr: String,
}

/// A KPS identity: a self-signed certificate and its key.
fn identity() -> (CertificateDer<'static>, PrivatePkcs8KeyDer<'static>) {
    let certified = rcgen::generate_simple_self_signed(vec!["kps".to_owned()]).unwrap();
    let key = PrivatePkcs8KeyDer::from(certified.signing_key.serialize_der());
    (certified.cert.der().clone(), key)
}

/// Serve each connection with `handler`.
pub(crate) fn kps_server<F, Fut>(handler: F) -> KpsServer
where
    F: Fn(quinn::Connection) -> Fut + Clone + Send + Sync + 'static,
    Fut: Future<Output = ()> + Send + 'static,
{
    let (cert, key) = identity();
    let mut tls = rustls::ServerConfig::builder_with_provider(Arc::new(
        rustls::crypto::ring::default_provider(),
    ))
    .with_protocol_versions(&[&rustls::version::TLS13])
    .unwrap()
    .with_no_client_auth()
    .with_single_cert(vec![cert.clone()], key.into())
    .unwrap();
    tls.alpn_protocols = vec![b"h3".to_vec()];
    let mut config =
        quinn::ServerConfig::with_crypto(Arc::new(QuicServerConfig::try_from(tls).unwrap()));
    config.transport_config(kps::transport());
    let endpoint = quinn::Endpoint::server(config, "127.0.0.1:0".parse().unwrap()).unwrap();
    let port = endpoint.local_addr().unwrap().port();
    tokio::spawn(async move {
        while let Some(incoming) = endpoint.accept().await {
            let handler = handler.clone();
            tokio::spawn(async move {
                if let Ok(connection) = incoming.await {
                    handler(connection).await;
                }
            });
        }
    });
    KpsServer {
        addr: format!("127.0.0.1:{port}:{}", kps::certhash(&cert)),
    }
}

/// Echo each stream's bytes back, then finish it.
pub(crate) async fn echo(connection: quinn::Connection) {
    while let Ok((mut send, mut recv)) = connection.accept_bi().await {
        tokio::spawn(async move {
            let bytes = recv.read_to_end(1 << 20).await.unwrap();
            send.write_all(&bytes).await.unwrap();
            send.finish().unwrap();
            let _ = send.stopped().await;
        });
    }
}

#[tokio::test]
async fn rejects_a_peer_whose_certificate_does_not_match_the_pin() {
    let server = kps_server(echo);
    let (other, _) = identity();
    let (endpoint, _) = server.addr.rsplit_once(':').unwrap();
    let wrong = KpsAddr::parse(&format!("{endpoint}:{}", kps::certhash(&other))).unwrap();

    let error = kps::dial(&wrong)
        .await
        .err()
        .expect("a wrong pin must fail the dial");
    assert_eq!(error.code(), ErrorCode::ProtocolError);

    let right = KpsAddr::parse(&server.addr).unwrap();
    let connection = kps::dial(&right).await.unwrap();
    let stream = connection.open_stream().await.unwrap();
    stream.write(Bytes::from_static(b"pinned")).await.unwrap();
    stream.close_write().await.unwrap();
    assert_eq!(stream.read().await.unwrap().unwrap(), "pinned");
    assert_eq!(stream.read().await.unwrap(), None);
}

#[tokio::test]
async fn a_reset_reads_as_an_error_and_never_as_eof() {
    let server = kps_server(|connection: quinn::Connection| async move {
        let (mut send, _recv) = connection.accept_bi().await.unwrap();
        send.write_all(b"partial").await.unwrap();
        // Wire code 5 is `network-error`.
        send.reset(VarInt::from_u32(5)).unwrap();
        connection.closed().await;
    });
    let connection = kps::dial(&KpsAddr::parse(&server.addr).unwrap())
        .await
        .unwrap();
    let stream = connection.open_stream().await.unwrap();
    stream.write(Bytes::from_static(b"open")).await.unwrap();

    let error = loop {
        match stream.read().await {
            Ok(Some(_)) => continue,
            Ok(None) => panic!("a reset stream read as EOF"),
            Err(error) => break error,
        }
    };
    assert_eq!(error.code(), ErrorCode::NetworkError);
}

#[tokio::test]
async fn accepts_a_stream_the_peer_opens() {
    let server = kps_server(|connection: quinn::Connection| async move {
        let (mut send, _recv) = connection.open_bi().await.unwrap();
        send.write_all(b"from the peer").await.unwrap();
        send.finish().unwrap();
        connection.closed().await;
    });
    let connection = kps::dial(&KpsAddr::parse(&server.addr).unwrap())
        .await
        .unwrap();
    let stream = connection.accept_stream().await.unwrap();
    let mut received = Vec::new();
    while let Some(chunk) = stream.read().await.unwrap() {
        received.extend_from_slice(&chunk);
    }
    assert_eq!(received, b"from the peer");
}

#[tokio::test]
async fn buffers_datagrams_and_drops_the_oldest() {
    const SENT: u32 = 120;
    let server = kps_server(|connection: quinn::Connection| async move {
        // The client's first datagram says it is listening.
        connection.read_datagram().await.unwrap();
        for index in 0..SENT {
            let mut datagram = index.to_be_bytes().to_vec();
            datagram.resize(1000, 0);
            connection.send_datagram(datagram.into()).unwrap();
            tokio::task::yield_now().await;
        }
        let (mut send, _recv) = connection.open_bi().await.unwrap();
        send.write_all(b"sent").await.unwrap();
        send.finish().unwrap();
        connection.closed().await;
    });
    let connection = kps::dial(&KpsAddr::parse(&server.addr).unwrap())
        .await
        .unwrap();
    connection
        .send_datagram(Bytes::from_static(b"listening"))
        .unwrap();
    let done = connection.accept_stream().await.unwrap();
    while done.read().await.unwrap().is_some() {}
    tokio::time::sleep(Duration::from_millis(100)).await;

    let mut indices = Vec::new();
    while let Ok(Ok(datagram)) =
        tokio::time::timeout(Duration::from_millis(100), connection.receive_datagram()).await
    {
        indices.push(u32::from_be_bytes(datagram[..4].try_into().unwrap()));
    }
    let retained = kps::DATAGRAM_BUFFER / 1000;
    assert!(
        indices.len() <= retained,
        "{} datagrams retained",
        indices.len()
    );
    assert!(indices.windows(2).all(|pair| pair[0] < pair[1]));
    assert!(indices[0] > 0, "the oldest datagrams are dropped first");
    assert_eq!(*indices.last().unwrap(), SENT - 1, "the newest is kept");
}

#[test]
fn parses_addresses_and_refuses_malformed_ones() {
    let hash = kps::certhash(b"certificate");
    let v4 = KpsAddr::parse(&format!("192.0.2.1:4242:{hash}")).unwrap();
    assert_eq!(v4.socket, "192.0.2.1:4242".parse().unwrap());
    assert_eq!(v4.certhash, hash);
    let v6 = KpsAddr::parse(&format!("[2001:db8::1]:4242:{hash}")).unwrap();
    assert_eq!(v6.socket, "[2001:db8::1]:4242".parse().unwrap());
    for bad in [
        "192.0.2.1:4242".to_owned(),
        format!("192.0.2.1:{hash}"),
        "192.0.2.1:4242:uAAAA".to_owned(),
        format!("192.0.2.1:4242:{}", &hash[1..]),
    ] {
        assert_eq!(
            KpsAddr::parse(&bad).unwrap_err().code(),
            ErrorCode::Unsupported,
            "{bad}"
        );
    }
}
