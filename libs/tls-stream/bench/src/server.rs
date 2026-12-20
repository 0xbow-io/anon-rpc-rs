use std::io::{ErrorKind, Read, Write};
use std::net::{Ipv4Addr, SocketAddr, TcpListener, TcpStream};
use std::sync::Arc;

use rcgen::{
    BasicConstraints, CertificateParams, DnType, IsCa, Issuer, KeyPair, KeyUsagePurpose,
    PKCS_ECDSA_P256_SHA256,
};
use rustls::pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer};
use rustls::{ServerConfig, ServerConnection, StreamOwned};

use crate::scenario::{BLOCK_BYTES, NAME};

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
        .push(DnType::CommonName, "tls-stream bench root");
    root_params.is_ca = IsCa::Ca(BasicConstraints::Unconstrained);
    root_params.key_usages = vec![KeyUsagePurpose::KeyCertSign, KeyUsagePurpose::CrlSign];
    let root = root_params.self_signed(&root_key).expect("a root");
    let leaf_key = KeyPair::generate_for(&PKCS_ECDSA_P256_SHA256).expect("a leaf key");
    let mut leaf_params = CertificateParams::new(vec![NAME.to_owned()]).expect("leaf params");
    leaf_params
        .distinguished_name
        .push(DnType::CommonName, "tls-stream bench leaf");
    let issuer = Issuer::new(root_params, root_key);
    let leaf = leaf_params.signed_by(&leaf_key, &issuer).expect("a leaf");
    Chain {
        root: root.der().to_vec(),
        leaf: leaf.der().to_vec(),
        key: leaf_key.serialize_der(),
    }
}

fn config(chain: &Chain) -> Arc<ServerConfig> {
    let provider = Arc::new(rustls::crypto::ring::default_provider());
    let key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(chain.key.clone()));
    let mut config = ServerConfig::builder_with_provider(provider)
        .with_safe_default_protocol_versions()
        .expect("the versions")
        .with_no_client_auth()
        .with_single_cert(vec![CertificateDer::from(chain.leaf.clone())], key)
        .expect("the certificate");
    config.alpn_protocols = vec![b"http/1.1".to_vec()];
    Arc::new(config)
}

fn echo(config: Arc<ServerConfig>, socket: TcpStream) {
    socket.set_nodelay(true).expect("no delay");
    let connection = ServerConnection::new(config).expect("a server connection");
    let mut tls = StreamOwned::new(connection, socket);
    let mut buffer = vec![0_u8; BLOCK_BYTES];
    loop {
        match tls.read(&mut buffer) {
            Ok(0) => {
                tls.conn.send_close_notify();
                tls.flush().ok();
                return;
            }
            Ok(read) => {
                if tls.write_all(&buffer[..read]).is_err() || tls.flush().is_err() {
                    return;
                }
            }
            Err(error) if error.kind() == ErrorKind::Interrupted => {}
            Err(_) => return,
        }
    }
}

pub(crate) fn start(chain: &Chain) -> SocketAddr {
    let config = config(chain);
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).expect("a loopback listener");
    let address = listener.local_addr().expect("its address");
    std::thread::spawn(move || {
        for accepted in listener.incoming() {
            let Ok(socket) = accepted else {
                return;
            };
            let config = Arc::clone(&config);
            std::thread::spawn(move || echo(config, socket));
        }
    });
    address
}
