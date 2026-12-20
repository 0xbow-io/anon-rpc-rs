#![expect(dead_code, reason = "each test binary uses part of the support module")]

use std::future::{Future, poll_fn};
use std::pin::pin;
use std::sync::Arc;
use std::task::{Context, Poll, Wake, Waker};
use std::thread::{self, Thread};

use poll_loop::{ByteStream, NetError};
use rcgen::{
    BasicConstraints, CertificateParams, DnType, IsCa, Issuer, KeyPair, KeyUsagePurpose,
    SignatureAlgorithm,
};
use rustls::pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer};
use rustls::{ServerConfig, SupportedProtocolVersion};

pub struct Chain {
    pub root: Vec<u8>,
    pub leaf: Vec<u8>,
    pub key: Vec<u8>,
}

pub fn chain(alg: &'static SignatureAlgorithm, names: &[&str]) -> Chain {
    let root_key = KeyPair::generate_for(alg).expect("a root key");
    let mut root_params = CertificateParams::new(Vec::<String>::new()).expect("root params");
    root_params
        .distinguished_name
        .push(DnType::CommonName, "tls-stream test root");
    root_params.is_ca = IsCa::Ca(BasicConstraints::Unconstrained);
    root_params.key_usages = vec![KeyUsagePurpose::KeyCertSign, KeyUsagePurpose::CrlSign];
    let root = root_params.self_signed(&root_key).expect("a root");
    let leaf_key = KeyPair::generate_for(alg).expect("a leaf key");
    let names: Vec<String> = names.iter().map(|name| (*name).to_owned()).collect();
    let mut leaf_params = CertificateParams::new(names).expect("leaf params");
    leaf_params
        .distinguished_name
        .push(DnType::CommonName, "tls-stream test leaf");
    let issuer = Issuer::new(root_params, root_key);
    let leaf = leaf_params.signed_by(&leaf_key, &issuer).expect("a leaf");
    Chain {
        root: root.der().to_vec(),
        leaf: leaf.der().to_vec(),
        key: leaf_key.serialize_der(),
    }
}

pub fn server_config(
    chain: &Chain,
    versions: &[&'static SupportedProtocolVersion],
) -> Arc<ServerConfig> {
    let provider = Arc::new(rustls::crypto::ring::default_provider());
    let key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(chain.key.clone()));
    let mut config = ServerConfig::builder_with_provider(provider)
        .with_protocol_versions(versions)
        .expect("the versions")
        .with_no_client_auth()
        .with_single_cert(vec![CertificateDer::from(chain.leaf.clone())], key)
        .expect("the certificate");
    config.alpn_protocols = vec![b"http/1.1".to_vec()];
    config.send_tls13_tickets = 0;
    Arc::new(config)
}

struct Parker(Thread);

impl Wake for Parker {
    fn wake(self: Arc<Self>) {
        self.0.unpark();
    }

    fn wake_by_ref(self: &Arc<Self>) {
        self.0.unpark();
    }
}

pub fn block_on<F: Future>(future: F) -> F::Output {
    let mut future = pin!(future);
    let waker = Waker::from(Arc::new(Parker(thread::current())));
    let mut context = Context::from_waker(&waker);
    loop {
        if let Poll::Ready(output) = future.as_mut().poll(&mut context) {
            return output;
        }
        thread::park();
    }
}

pub async fn write_all(stream: &mut dyn ByteStream, mut bytes: &[u8]) -> Result<(), NetError> {
    while !bytes.is_empty() {
        let written = poll_fn(|context| stream.poll_write(context, bytes)).await?;
        assert!(written > 0 && written <= bytes.len());
        bytes = &bytes[written..];
    }
    Ok(())
}

pub async fn read_to_end(stream: &mut dyn ByteStream, limit: usize) -> Result<Vec<u8>, NetError> {
    let mut received = Vec::new();
    let mut buffer = vec![0_u8; 4096];
    loop {
        let read = poll_fn(|context| stream.poll_read(context, &mut buffer)).await?;
        if read == 0 {
            return Ok(received);
        }
        received.extend_from_slice(&buffer[..read]);
        assert!(received.len() <= limit, "the peer sent more than expected");
    }
}

pub async fn exchange(stream: &mut dyn ByteStream, sent: &[u8]) -> Result<Vec<u8>, NetError> {
    exchange_for(stream, sent, sent.len()).await
}

pub async fn exchange_for(
    stream: &mut dyn ByteStream,
    sent: &[u8],
    expected: usize,
) -> Result<Vec<u8>, NetError> {
    let mut received = vec![0_u8; expected];
    let (mut written, mut read) = (0, 0);
    poll_fn(|context| {
        while written < sent.len() {
            match stream.poll_write(context, &sent[written..]) {
                Poll::Ready(Ok(count)) => written += count,
                Poll::Ready(Err(error)) => return Poll::Ready(Err(error)),
                Poll::Pending => break,
            }
        }
        while read < received.len() {
            match stream.poll_read(context, &mut received[read..]) {
                Poll::Ready(Ok(0)) => return Poll::Ready(Err(NetError::Reset)),
                Poll::Ready(Ok(count)) => read += count,
                Poll::Ready(Err(error)) => return Poll::Ready(Err(error)),
                Poll::Pending => break,
            }
        }
        if written == sent.len() && read == received.len() {
            Poll::Ready(Ok(()))
        } else {
            Poll::Pending
        }
    })
    .await?;
    Ok(received)
}

pub fn pattern(length: usize, seed: u8) -> Vec<u8> {
    (0..length)
        .map(|index| {
            u8::try_from(index % 251)
                .expect("under 251")
                .wrapping_add(seed)
        })
        .collect()
}
