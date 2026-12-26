use std::io::{ErrorKind, Read, Write};
use std::net::{Ipv4Addr, SocketAddr, TcpListener, TcpStream};
use std::sync::Arc;

use rustls::pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer};
use rustls::{ServerConfig, ServerConnection, StreamOwned};

use crate::scenario::BLOCK_BYTES;

pub(crate) struct Chain {
    pub(crate) root: Vec<u8>,
    leaf: Vec<u8>,
    key: Vec<u8>,
}

pub(crate) fn chain() -> Chain {
    Chain {
        root: include_bytes!("../certs/root.der").to_vec(),
        leaf: include_bytes!("../certs/leaf.der").to_vec(),
        key: include_bytes!("../certs/leaf-key.der").to_vec(),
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
