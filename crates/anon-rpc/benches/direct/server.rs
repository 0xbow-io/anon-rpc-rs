use std::convert::Infallible;
use std::net::{Ipv4Addr, TcpListener};
use std::sync::Arc;

use http_body_util::{BodyExt as _, Full};
use hyper::body::{Bytes, Incoming};
use hyper_util::rt::TokioIo;
use rcgen::{
    BasicConstraints, CertificateParams, DnType, IsCa, Issuer, KeyPair, KeyUsagePurpose,
    PKCS_ECDSA_P256_SHA256,
};
use rustls::ServerConfig;
use rustls::pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer};
use rustls::server::NoServerSessionStorage;
use tokio_rustls::TlsAcceptor;

use crate::scenario::{BIG_BYTES, HOST, RESPONSE};

const SERVER_THREADS: usize = 4;

pub(crate) struct Chain {
    pub(crate) root: Vec<u8>,
    leaf: Vec<u8>,
    key: Vec<u8>,
}

pub(crate) fn chain() -> Chain {
    let root_key = KeyPair::generate_for(&PKCS_ECDSA_P256_SHA256).expect("a root key");
    let mut root_params = CertificateParams::new(Vec::<String>::new()).expect("root params");
    root_params
        .distinguished_name
        .push(DnType::CommonName, "anon-rpc bench root");
    root_params.is_ca = IsCa::Ca(BasicConstraints::Unconstrained);
    root_params.key_usages = vec![KeyUsagePurpose::KeyCertSign, KeyUsagePurpose::CrlSign];
    let root = root_params.self_signed(&root_key).expect("a root");
    let leaf_key = KeyPair::generate_for(&PKCS_ECDSA_P256_SHA256).expect("a leaf key");
    let mut leaf_params = CertificateParams::new(vec![HOST.to_owned()]).expect("leaf params");
    leaf_params
        .distinguished_name
        .push(DnType::CommonName, "anon-rpc bench leaf");
    let issuer = Issuer::new(root_params, root_key);
    let leaf = leaf_params.signed_by(&leaf_key, &issuer).expect("a leaf");
    Chain {
        root: root.der().to_vec(),
        leaf: leaf.der().to_vec(),
        key: leaf_key.serialize_der(),
    }
}

fn config(chain: &Chain, tickets: bool) -> Arc<ServerConfig> {
    let mut provider = rustls::crypto::ring::default_provider();
    provider
        .kx_groups
        .retain(|group| group.name() == rustls::NamedGroup::X25519);
    let key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(chain.key.clone()));
    let mut config = ServerConfig::builder_with_provider(Arc::new(provider))
        .with_protocol_versions(&[&rustls::version::TLS13])
        .expect("TLS 1.3")
        .with_no_client_auth()
        .with_single_cert(vec![CertificateDer::from(chain.leaf.clone())], key)
        .expect("the certificate");
    config.alpn_protocols = vec![b"http/1.1".to_vec()];
    if !tickets {
        config.send_tls13_tickets = 0;
        config.session_storage = Arc::new(NoServerSessionStorage {});
    }
    Arc::new(config)
}

type Reply = hyper::Response<Full<Bytes>>;

async fn handle(request: hyper::Request<Incoming>, big: Bytes) -> Result<Reply, Infallible> {
    let path = request.uri().path().to_owned();
    let _ = request.into_body().collect().await;
    let reply = match path.as_str() {
        "/big" => hyper::Response::new(Full::new(big)),
        "/cold" => hyper::Response::builder()
            .header("connection", "close")
            .header("content-type", "application/json")
            .body(Full::new(Bytes::from_static(RESPONSE)))
            .expect("a response"),
        _ => hyper::Response::builder()
            .header("content-type", "application/json")
            .body(Full::new(Bytes::from_static(RESPONSE)))
            .expect("a response"),
    };
    Ok(reply)
}

pub(crate) fn start(chain: &Chain, tickets: bool) -> u16 {
    let acceptor = TlsAcceptor::from(config(chain, tickets));
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).expect("a loopback listener");
    listener.set_nonblocking(true).expect("non-blocking");
    let port = listener.local_addr().expect("its address").port();
    let big = Bytes::from(vec![b'x'; BIG_BYTES]);
    std::thread::spawn(move || {
        let runtime = tokio::runtime::Builder::new_multi_thread()
            .worker_threads(SERVER_THREADS)
            .enable_all()
            .build()
            .expect("the server runtime");
        runtime.block_on(async move {
            let listener = tokio::net::TcpListener::from_std(listener).expect("a listener");
            while let Ok((socket, _)) = listener.accept().await {
                socket.set_nodelay(true).expect("no delay");
                let acceptor = acceptor.clone();
                let big = big.clone();
                tokio::spawn(async move {
                    let Ok(tls) = acceptor.accept(socket).await else {
                        return;
                    };
                    let service =
                        hyper::service::service_fn(move |request| handle(request, big.clone()));
                    let _ = hyper::server::conn::http1::Builder::new()
                        .serve_connection(TokioIo::new(tls), service)
                        .await;
                });
            }
        });
    });
    port
}
