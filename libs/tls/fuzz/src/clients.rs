use std::io::{Read, Write};

use rustls::ClientConnection;
use tls_client::Provider;
use tls_client::prf::PrfProvider;
use tls_client::verify::ServerVerifier;

use crate::steps::Checked;

const MAX_FEED_PASSES: usize = 1 << 16;

pub trait Peer {
    fn take_output(&mut self) -> Vec<u8>;
    fn feed(&mut self, data: &[u8]) -> bool;
    fn connected(&self) -> bool;
    fn received(&mut self) -> Vec<u8>;
    fn send(&mut self, data: &[u8]) -> bool;
    fn negotiated(&self) -> (Option<Vec<u8>>, u16, u16);
    fn closed(&mut self) -> bool;
}

pub struct Ours<'c, P: Provider, V> {
    pub client: Checked<'c, P, V>,
    read: Vec<u8>,
}

impl<'c, P: PrfProvider, V: ServerVerifier> Ours<'c, P, V> {
    pub fn new(client: Checked<'c, P, V>) -> Self {
        Self {
            client,
            read: Vec::new(),
        }
    }

    fn drain(&mut self) {
        let mut buf = [0u8; 4096];
        for _ in 0..MAX_FEED_PASSES {
            match self.client.read(&mut buf) {
                Ok(0) | Err(_) => return,
                Ok(n) => self.read.extend_from_slice(&buf[..n]),
            }
        }
    }
}

impl<P: PrfProvider, V: ServerVerifier> Peer for Ours<'_, P, V> {
    fn take_output(&mut self) -> Vec<u8> {
        self.client.take_output()
    }

    fn feed(&mut self, data: &[u8]) -> bool {
        let mut at = 0;
        for _ in 0..MAX_FEED_PASSES {
            if at == data.len() {
                return true;
            }
            match self.client.input(&data[at..]) {
                Ok(0) if self.client.client().has_plaintext() => self.drain(),
                Ok(0) => return true,
                Ok(n) => at += n,
                Err(_) => return false,
            }
        }
        panic!("the feed made no progress in {MAX_FEED_PASSES} passes")
    }

    fn connected(&self) -> bool {
        self.client.client().is_connected()
    }

    fn received(&mut self) -> Vec<u8> {
        self.drain();
        core::mem::take(&mut self.read)
    }

    fn send(&mut self, data: &[u8]) -> bool {
        self.client.write(data).is_ok_and(|n| n == data.len())
    }

    fn negotiated(&self) -> (Option<Vec<u8>>, u16, u16) {
        (
            self.client.client().alpn_protocol().map(<[u8]>::to_vec),
            self.client
                .client()
                .negotiated_group()
                .map_or(0, tls_client::NamedGroup::code),
            self.client
                .client()
                .cipher_suite()
                .map_or(0, tls_client::CipherSuite::code),
        )
    }

    fn closed(&mut self) -> bool {
        self.client.client().peer_closed()
    }
}

pub struct Theirs(pub ClientConnection);

impl Peer for Theirs {
    fn take_output(&mut self) -> Vec<u8> {
        let mut out = Vec::new();
        for _ in 0..MAX_FEED_PASSES {
            if !self.0.wants_write() {
                break;
            }
            self.0.write_tls(&mut out).expect("writes to a vector");
        }
        out
    }

    fn feed(&mut self, data: &[u8]) -> bool {
        let mut rest = data;
        for _ in 0..MAX_FEED_PASSES {
            if rest.is_empty() {
                return true;
            }
            match self.0.read_tls(&mut rest) {
                Ok(0) => return true,
                Ok(_) => {}
                Err(_) => return false,
            }
            if self.0.process_new_packets().is_err() {
                return false;
            }
        }
        panic!("the feed made no progress in {MAX_FEED_PASSES} passes")
    }

    fn connected(&self) -> bool {
        !self.0.is_handshaking()
    }

    fn received(&mut self) -> Vec<u8> {
        let mut out = Vec::new();
        let _ = self.0.reader().read_to_end(&mut out);
        out
    }

    fn send(&mut self, data: &[u8]) -> bool {
        self.0.writer().write_all(data).is_ok()
    }

    fn negotiated(&self) -> (Option<Vec<u8>>, u16, u16) {
        (
            self.0.alpn_protocol().map(<[u8]>::to_vec),
            self.0
                .negotiated_key_exchange_group()
                .map_or(0, |g| u16::from(g.name())),
            self.0
                .negotiated_cipher_suite()
                .map_or(0, |s| u16::from(s.suite())),
        )
    }

    fn closed(&mut self) -> bool {
        self.0
            .process_new_packets()
            .is_ok_and(|state| state.peer_has_closed())
    }
}
