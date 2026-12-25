use alloc::vec::Vec;

use ct_choice::CtEq;
use ecc_field::dit;
use keccak_kmac::{Sha3_256, Shake256, Shake256Reader};
use x25519::{is_contributory, x25519, x25519_base};

use crate::onion::keys::KEY_LEN;
use crate::wire::Reader;

pub const MAC_LEN: usize = 32;
pub const ENCRYPTION_OVERHEAD: usize = KEY_LEN + MAC_LEN;
pub const INTRODUCE1_TARGET_LEN: usize = 490;
pub const RENDEZVOUS_HANDSHAKE_LEN: usize = KEY_LEN + MAC_LEN;

const PROTOID: &[u8] = b"tor-hs-ntor-curve25519-sha3-256-1";
const T_HSENC: &[u8] = b"tor-hs-ntor-curve25519-sha3-256-1:hs_key_extract";
const T_HSVERIFY: &[u8] = b"tor-hs-ntor-curve25519-sha3-256-1:hs_verify";
const T_HSMAC: &[u8] = b"tor-hs-ntor-curve25519-sha3-256-1:hs_mac";
const M_HSEXPAND: &[u8] = b"tor-hs-ntor-curve25519-sha3-256-1:hs_key_expand";
const SERVER: &[u8] = b"Server";
const ZERO_IV: [u8; 16] = [0; 16];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NtorError {
    Malformed,
    Refused,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ServiceKeys {
    pub enc_key: [u8; KEY_LEN],
    pub auth_key: [u8; KEY_LEN],
    pub subcredential: [u8; KEY_LEN],
}

pub struct HsNtorClient {
    service: ServiceKeys,
    secret: [u8; KEY_LEN],
    public: [u8; KEY_LEN],
}

impl Drop for HsNtorClient {
    fn drop(&mut self) {
        self.secret.fill(0);
    }
}

pub struct HsNtorSent {
    client: HsNtorClient,
}

pub fn hs_mac(key: &[u8], parts: &[&[u8]]) -> [u8; MAC_LEN] {
    let _dit = dit::Guard::set();
    let mut hash = Sha3_256::new();
    hash.update(&u64::try_from(key.len()).unwrap_or(u64::MAX).to_be_bytes());
    hash.update(key);
    for part in parts {
        hash.update(part);
    }
    hash.finalize()
}

pub fn padded_len(header_len: usize) -> usize {
    INTRODUCE1_TARGET_LEN.saturating_sub(header_len.saturating_add(ENCRYPTION_OVERHEAD))
}

impl HsNtorClient {
    pub fn start(service: ServiceKeys, entropy: [u8; KEY_LEN]) -> Self {
        let _dit = dit::Guard::set();
        let public = x25519_base(&entropy);
        Self {
            service,
            secret: entropy,
            public,
        }
    }

    pub fn public_key(&self) -> [u8; KEY_LEN] {
        self.public
    }

    fn intro_keys(&self) -> ([u8; KEY_LEN], [u8; MAC_LEN]) {
        #[cfg(feature = "sim")]
        assert!(dit::holds());
        let mut shared_b = x25519(&self.secret, &self.service.enc_key);
        let mut kdf = Shake256::new();
        kdf.update(&shared_b);
        kdf.update(&self.service.auth_key);
        kdf.update(&self.public);
        kdf.update(&self.service.enc_key);
        kdf.update(PROTOID);
        kdf.update(T_HSENC);
        kdf.update(M_HSEXPAND);
        kdf.update(&self.service.subcredential);
        shared_b.fill(0);
        let mut stream = kdf.finalize();
        let mut enc_key = [0u8; KEY_LEN];
        let mut mac_key = [0u8; MAC_LEN];
        stream.squeeze(&mut enc_key);
        stream.squeeze(&mut mac_key);
        (enc_key, mac_key)
    }

    pub fn encrypt(self, header: &[u8], plaintext: &[u8], out: &mut Vec<u8>) -> HsNtorSent {
        let _dit = dit::Guard::set();
        let (mut enc_key, mut mac_key) = self.intro_keys();
        let start = out.len();
        out.extend_from_slice(&self.public);
        out.extend_from_slice(plaintext);
        if let Some(body) = out.get_mut(start + KEY_LEN..) {
            aes_gcm::ctr::Aes256Ctr::new(&enc_key, &ZERO_IV).apply(body);
        }
        let encrypted = out.get(start..).unwrap_or_default();
        let mac = hs_mac(&mac_key, &[header, encrypted]);
        out.extend_from_slice(&mac);
        enc_key.fill(0);
        mac_key.fill(0);
        HsNtorSent { client: self }
    }
}

impl HsNtorSent {
    pub fn finish(self, handshake_info: &[u8]) -> Result<Shake256Reader, NtorError> {
        let _dit = dit::Guard::set();
        let client = &self.client;
        let mut reader = Reader::new(handshake_info);
        let server_key = reader
            .array::<KEY_LEN>()
            .map_err(|_| NtorError::Malformed)?;
        let auth = reader
            .array::<MAC_LEN>()
            .map_err(|_| NtorError::Malformed)?;
        let mut shared_y = x25519(&client.secret, &server_key);
        let mut shared_b = x25519(&client.secret, &client.service.enc_key);
        let secret_input: [&[u8]; 7] = [
            &shared_y,
            &shared_b,
            &client.service.auth_key,
            &client.service.enc_key,
            &client.public,
            &server_key,
            PROTOID,
        ];
        let mut key_seed = mac_over(&secret_input, T_HSENC);
        let verify = mac_over(&secret_input, T_HSVERIFY);
        let auth_input: [&[u8]; 7] = [
            &verify,
            &client.service.auth_key,
            &client.service.enc_key,
            &server_key,
            &client.public,
            PROTOID,
            SERVER,
        ];
        let expected = mac_over(&auth_input, T_HSMAC);
        let okay = expected
            .ct_eq(&auth)
            .and(is_contributory(&shared_y))
            .and(is_contributory(&shared_b));
        shared_y.fill(0);
        shared_b.fill(0);
        if !okay.to_bool() {
            key_seed.fill(0);
            return Err(NtorError::Refused);
        }
        let mut kdf = Shake256::new();
        kdf.update(&key_seed);
        kdf.update(M_HSEXPAND);
        key_seed.fill(0);
        Ok(kdf.finalize())
    }
}

fn mac_over(key_parts: &[&[u8]], message: &[u8]) -> [u8; MAC_LEN] {
    #[cfg(feature = "sim")]
    assert!(dit::holds());
    let key_len: usize = key_parts.iter().map(|part| part.len()).sum();
    let mut hash = Sha3_256::new();
    hash.update(&u64::try_from(key_len).unwrap_or(u64::MAX).to_be_bytes());
    for part in key_parts {
        hash.update(part);
    }
    hash.update(message);
    hash.finalize()
}
