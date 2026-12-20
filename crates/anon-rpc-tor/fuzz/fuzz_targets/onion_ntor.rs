#![no_main]

use std::convert::Infallible;

use anon_rpc_tor::onion::crypt::MATERIAL_LEN;
use anon_rpc_tor::onion::ntor::{HsNtorClient, ServiceKeys, padded_len};
use anon_rpc_tor::onion::rend::introduce1_header;
use keccak_kmac::{Shake256, Shake256Reader};
use libfuzzer_sys::fuzz_target;
use tor_hscrypto::Subcredential;
use tor_hscrypto::pk::{HsIntroPtSessionIdKey, HsSvcNtorKey, HsSvcNtorKeypair};
use tor_llcrypto::pk::{curve25519, ed25519};
use tor_proto::client::circuit::handshake::KeyGenerator;
use tor_proto::client::circuit::handshake::hs_ntor::{
    HsNtorClientState, HsNtorServiceInfo, server_receive_intro,
};

const EDITS_MAX: usize = 16;

struct Sponge(Shake256Reader);

impl Sponge {
    fn new(domain: &[u8], seed: &[u8]) -> Self {
        let mut hash = Shake256::new();
        hash.update(domain);
        hash.update(seed);
        Self(hash.finalize())
    }

    fn array<const N: usize>(&mut self) -> [u8; N] {
        let mut out = [0u8; N];
        self.0.squeeze(&mut out);
        out
    }
}

impl rand_core::TryRng for Sponge {
    type Error = Infallible;

    fn try_next_u32(&mut self) -> Result<u32, Infallible> {
        Ok(u32::from_le_bytes(self.array()))
    }

    fn try_next_u64(&mut self) -> Result<u64, Infallible> {
        Ok(u64::from_le_bytes(self.array()))
    }

    fn try_fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), Infallible> {
        self.0.squeeze(dst);
        Ok(())
    }
}

impl rand_core::TryCryptoRng for Sponge {}

fn edit(reply: &mut Vec<u8>, edits: &[u8]) {
    let Some((&len, pairs)) = edits.split_first() else {
        return;
    };
    if usize::from(len) < reply.len() {
        reply.truncate(usize::from(len));
    } else {
        reply.extend_from_slice(pairs);
    }
    if reply.is_empty() {
        return;
    }
    for &[at, mask] in pairs.as_chunks::<2>().0.iter().take(EDITS_MAX) {
        let at = usize::from(at) % reply.len();
        reply[at] ^= mask;
    }
}

fuzz_target!(|data: &[u8]| {
    let Some((seed, rest)) = data.split_first_chunk::<32>() else {
        return;
    };
    let Some((&cut, rest)) = rest.split_first() else {
        return;
    };
    let (plaintext, edits) = rest.split_at(usize::from(cut).min(rest.len()));
    let mut keys = Sponge::new(b"keys", seed);
    let service_secret = curve25519::StaticSecret::from(keys.array::<32>());
    let enc_key = curve25519::PublicKey::from(&service_secret);
    let auth = ed25519::Keypair::from_bytes(&keys.array::<32>());
    let auth_key = auth.verifying_key().to_bytes();
    let subcredential = keys.array::<32>();

    let service = ServiceKeys {
        enc_key: enc_key.to_bytes(),
        auth_key,
        subcredential,
    };
    let x = Sponge::new(b"client", seed).array::<32>();
    let ours = HsNtorClient::start(service, x);
    let auth_key: HsIntroPtSessionIdKey = auth.verifying_key().into();
    let info = HsNtorServiceInfo::new(
        HsSvcNtorKey::from(enc_key),
        auth_key.clone(),
        Subcredential::from(subcredential),
    );
    let arti = HsNtorClientState::new(&mut Sponge::new(b"client", seed), info);

    let header = introduce1_header(&service.auth_key);
    let mut padded = plaintext.to_vec();
    if padded.len() < padded_len(header.len()) {
        padded.resize(padded_len(header.len()), 0);
    }
    let mut body = Vec::new();
    let ours = ours.encrypt(&header, &padded, &mut body);
    let expected = arti
        .client_send_intro(&header, plaintext)
        .expect("Arti encrypts");
    assert_eq!(body, expected);

    let keypair = HsSvcNtorKeypair::from_secret_key(service_secret.into());
    let (service_keys, reply, recovered) = server_receive_intro(
        &mut Sponge::new(b"service", seed),
        &keypair,
        &auth_key,
        &[Subcredential::from(subcredential)],
        &header,
        &body,
    )
    .expect("Arti's service accepts our INTRODUCE1");
    assert_eq!(recovered, padded);

    let mut edited = reply.clone();
    edit(&mut edited, edits);
    let found = ours.finish(&edited);
    let arti_keys = arti.client_receive_rend(&edited);
    assert_eq!(
        found.is_ok(),
        arti_keys.is_ok(),
        "{:?}",
        found.as_ref().err()
    );
    let (Ok(mut found), Ok(arti_keys)) = (found, arti_keys) else {
        return;
    };
    let mut material = [0u8; MATERIAL_LEN];
    found.squeeze(&mut material);
    assert_eq!(
        &material[..],
        &arti_keys.expand(MATERIAL_LEN).expect("SHAKE")[..]
    );
    if edited == reply {
        assert_eq!(
            &material[..],
            &service_keys.expand(MATERIAL_LEN).expect("SHAKE")[..]
        );
    }
});
