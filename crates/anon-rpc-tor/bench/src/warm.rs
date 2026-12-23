use std::net::SocketAddr;

use anon_rpc_tor::client::{Client, Config, Input, Key, Output, StorageError, Transport};
use anon_rpc_tor::conn::{Tls, TlsFailure};
use anon_rpc_tor::path::guard::Now;
use anon_rpc_tor::rng::{Drbg, SEED_LEN};

use crate::Fixtures;

const OUTPUTS_MAX: usize = 1 << 16;

struct Unreached;

impl Tls for Unreached {
    fn output(&self) -> &[u8] {
        &[]
    }

    fn consume_output(&mut self, _len: usize) {}

    fn input(&mut self, _bytes: &[u8]) -> Result<usize, TlsFailure> {
        Ok(0)
    }

    fn read(&mut self, _out: &mut [u8]) -> Result<usize, TlsFailure> {
        Ok(0)
    }

    fn write(&mut self, _data: &[u8]) -> Result<usize, TlsFailure> {
        Ok(0)
    }

    fn is_connected(&self) -> bool {
        false
    }

    fn peer_closed(&self) -> bool {
        false
    }

    fn leaf_sha256(&self) -> Option<[u8; 32]> {
        None
    }
}

struct NoLinks;

impl Transport for NoLinks {
    type Tls = Unreached;

    fn start(
        &mut self,
        _address: SocketAddr,
        _rng: &mut Drbg,
        _wall_s: u64,
    ) -> Result<Unreached, TlsFailure> {
        Ok(Unreached)
    }
}

fn stored(fx: &Fixtures, key: Key) -> Result<Vec<u8>, StorageError> {
    match key {
        Key::Consensus => Ok(fx.consensus.as_bytes().to_vec()),
        Key::AuthCerts => Ok(fx.certs.as_bytes().to_vec()),
        Key::Microdescs => Ok(fx.microdescs.as_bytes().to_vec()),
        Key::Guards | Key::Cbt => Err(StorageError::Missing),
    }
}

pub fn warm_start(fx: &Fixtures, now_s: u64) -> usize {
    let now = Now {
        wall_s: now_s,
        mono_ms: 0,
    };
    let mut client = Client::new(Config::tor_network(), NoLinks, &[7; SEED_LEN], now)
        .expect("the network configuration is valid");
    client.handle(Input::Bootstrap);
    for handled in 0..OUTPUTS_MAX {
        let Some(output) = client.poll_output() else {
            panic!("the warm start stopped after {handled} outputs before a connection");
        };
        match output {
            Output::Load { key } => client.handle(Input::Loaded {
                key,
                result: stored(fx, key),
            }),
            Output::Connect { .. } => return handled,
            _ => {}
        }
    }
    panic!("the warm start outran OUTPUTS_MAX outputs");
}
