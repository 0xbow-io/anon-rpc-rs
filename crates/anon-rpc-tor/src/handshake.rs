use alloc::vec::Vec;

use ct_choice::CtEq;
use ecc_field::dit;
use keccak_kmac::{Sha3_256, Shake256, Shake256Reader};
use sha2_hmac::{Hmac, Sha256};
use x25519::{is_contributory, x25519, x25519_base};

use crate::wire::Reader;

pub(crate) const KEY_LEN: usize = 32;
pub(crate) const RSA_ID_LEN: usize = 20;
pub(crate) const ED_ID_LEN: usize = 32;
pub const FAST_KEY_LEN: usize = 20;
pub(crate) const NTOR_ONIONSKIN_LEN: usize = RSA_ID_LEN + 2 * KEY_LEN;
pub const NTOR_REPLY_LEN: usize = 2 * KEY_LEN;
pub(crate) const NTOR3_MAC_LEN: usize = 32;
pub(crate) const NTOR3_MESSAGE_MAX: usize = 256;
pub(crate) const KEY_MATERIAL_MAX: usize = 128;
const SHA256_LEN: usize = 32;
const SHA3_256_LEN: usize = 32;
const AES256_KEY_LEN: usize = 32;
const AES_IV_LEN: usize = 16;
const ENCAP_LEN_LEN: usize = 8;
pub(crate) const CREATE2_HEADER_LEN: usize = 4;

const NTOR_PROTOID: &[u8] = b"ntor-curve25519-sha256-1";
const NTOR_T_MAC: &[u8] = b"ntor-curve25519-sha256-1:mac";
const NTOR_T_KEY: &[u8] = b"ntor-curve25519-sha256-1:key_extract";
const NTOR_T_VERIFY: &[u8] = b"ntor-curve25519-sha256-1:verify";
const NTOR_M_EXPAND: &[u8] = b"ntor-curve25519-sha256-1:key_expand";

const NTOR3_PROTOID: &[u8] = b"ntor3-curve25519-sha3_256-1";
const NTOR3_T_MSGMAC: &[u8] = b"ntor3-curve25519-sha3_256-1:msg_mac";
const NTOR3_T_MSGKDF: &[u8] = b"ntor3-curve25519-sha3_256-1:kdf_phase1";
const NTOR3_T_KEY_SEED: &[u8] = b"ntor3-curve25519-sha3_256-1:key_seed";
const NTOR3_T_VERIFY: &[u8] = b"ntor3-curve25519-sha3_256-1:verify";
const NTOR3_T_FINAL: &[u8] = b"ntor3-curve25519-sha3_256-1:kdf_final";
const NTOR3_T_AUTH: &[u8] = b"ntor3-curve25519-sha3_256-1:auth_final";
pub const NTOR3_CIRCUIT_VERIFICATION: &[u8] = b"circuit extend";

const _: () = assert!(crate::crypt::TOR1_MATERIAL_LEN <= KEY_MATERIAL_MAX);
const _: () = assert!(KEY_MATERIAL_MAX <= u8::MAX as usize * SHA256_LEN);
const _: () = assert!(FAST_KEY_LEN + KEY_MATERIAL_MAX <= u8::MAX as usize * sha1::DIGEST_LEN);
const _: () = assert!(FAST_KEY_LEN == sha1::DIGEST_LEN);
const _: () = assert!(RSA_ID_LEN == sha1::DIGEST_LEN);
const _: () = assert!(ENCAP_LEN_LEN == u64::BITS as usize / 8);
const _: () = assert!(NTOR_ONIONSKIN_LEN + CREATE2_HEADER_LEN <= crate::cell::CELL_BODY_LEN);
const _: () = assert!(
    ED_ID_LEN + 2 * KEY_LEN + NTOR3_MESSAGE_MAX + NTOR3_MAC_LEN + CREATE2_HEADER_LEN
        <= crate::cell::CELL_BODY_LEN
);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HandshakeError {
    Malformed,
    Refused,
    MessageTooLong,
    KeyMaterialTooLong,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct NtorKey {
    pub rsa_id: [u8; RSA_ID_LEN],
    pub onion_key: [u8; KEY_LEN],
}

pub struct NtorClient {
    relay: NtorKey,
    secret: [u8; KEY_LEN],
    public: [u8; KEY_LEN],
}

impl Drop for NtorClient {
    fn drop(&mut self) {
        self.secret.fill(0);
    }
}

impl NtorClient {
    pub fn start(relay: NtorKey, entropy: [u8; KEY_LEN]) -> (Self, [u8; NTOR_ONIONSKIN_LEN]) {
        let _dit = dit::Guard::set();
        let public = x25519_base(&entropy);
        let mut onionskin = [0u8; NTOR_ONIONSKIN_LEN];
        let (id, keys) = onionskin.split_at_mut(RSA_ID_LEN);
        id.copy_from_slice(&relay.rsa_id);
        let (onion_key, client_key) = keys.split_at_mut(KEY_LEN);
        onion_key.copy_from_slice(&relay.onion_key);
        client_key.copy_from_slice(&public);
        let client = Self {
            relay,
            secret: entropy,
            public,
        };
        (client, onionskin)
    }

    pub fn finish(self, reply: &[u8], out: &mut [u8]) -> Result<(), HandshakeError> {
        let _dit = dit::Guard::set();
        let mut reader = Reader::new(reply);
        let server_key = reader
            .array::<KEY_LEN>()
            .map_err(|_| HandshakeError::Malformed)?;
        let auth = reader
            .array::<KEY_LEN>()
            .map_err(|_| HandshakeError::Malformed)?;
        let shared_y = x25519(&self.secret, &server_key);
        let shared_b = x25519(&self.secret, &self.relay.onion_key);
        let parts: [&[u8]; 7] = [
            &shared_y,
            &shared_b,
            &self.relay.rsa_id,
            &self.relay.onion_key,
            &self.public,
            &server_key,
            NTOR_PROTOID,
        ];
        let key_seed = hmac_sha256(NTOR_T_KEY, &parts);
        let verify = hmac_sha256(NTOR_T_VERIFY, &parts);
        let auth_parts: [&[u8]; 7] = [
            &verify,
            &self.relay.rsa_id,
            &self.relay.onion_key,
            &server_key,
            &self.public,
            NTOR_PROTOID,
            b"Server",
        ];
        let expected = hmac_sha256(NTOR_T_MAC, &auth_parts);
        let okay = expected
            .ct_eq(&auth)
            .and(is_contributory(&shared_y))
            .and(is_contributory(&shared_b));
        #[cfg(feature = "sim")]
        let okay = okay.or(ct_choice::Choice::from_bool(crate::sim::armed(
            "ntor-skip-auth",
        )));
        if !okay.to_bool() {
            return Err(HandshakeError::Refused);
        }
        hkdf_expand_sha256(&key_seed, NTOR_M_EXPAND, out)
    }
}

fn hmac_sha256(key: &[u8], parts: &[&[u8]]) -> [u8; SHA256_LEN] {
    #[cfg(feature = "sim")]
    assert!(dit::holds());
    let mut mac = Hmac::<Sha256>::new(key);
    for part in parts {
        mac.update(part);
    }
    mac.finalize()
}

fn hkdf_expand_sha256(
    prk: &[u8; SHA256_LEN],
    info: &[u8],
    out: &mut [u8],
) -> Result<(), HandshakeError> {
    #[cfg(feature = "sim")]
    assert!(dit::holds());
    if out.len() > KEY_MATERIAL_MAX {
        return Err(HandshakeError::KeyMaterialTooLong);
    }
    let mut previous: Option<[u8; SHA256_LEN]> = None;
    for (counter, chunk) in (1u8..).zip(out.chunks_mut(SHA256_LEN)) {
        let mut mac = Hmac::<Sha256>::new(prk);
        if let Some(previous) = &previous {
            mac.update(previous);
        }
        mac.update(info);
        mac.update(&[counter]);
        let block = mac.finalize();
        if let Some(head) = block.get(..chunk.len()) {
            chunk.copy_from_slice(head);
        }
        previous = Some(block);
    }
    Ok(())
}

pub struct FastClient {
    entropy: [u8; FAST_KEY_LEN],
}

impl Drop for FastClient {
    fn drop(&mut self) {
        self.entropy.fill(0);
    }
}

impl FastClient {
    pub fn start(entropy: [u8; FAST_KEY_LEN]) -> (Self, [u8; FAST_KEY_LEN]) {
        (Self { entropy }, entropy)
    }

    pub fn finish(self, reply: &[u8], out: &mut [u8]) -> Result<(), HandshakeError> {
        let _dit = dit::Guard::set();
        let mut reader = Reader::new(reply);
        let server = reader
            .array::<FAST_KEY_LEN>()
            .map_err(|_| HandshakeError::Malformed)?;
        let derivative = reader
            .array::<FAST_KEY_LEN>()
            .map_err(|_| HandshakeError::Malformed)?;
        let mut seed = [0u8; 2 * FAST_KEY_LEN];
        let (client_half, server_half) = seed.split_at_mut(FAST_KEY_LEN);
        client_half.copy_from_slice(&self.entropy);
        server_half.copy_from_slice(&server);
        let mut material = [0u8; FAST_KEY_LEN + KEY_MATERIAL_MAX];
        let total = FAST_KEY_LEN + out.len();
        let wanted = material
            .get_mut(..total)
            .ok_or(HandshakeError::KeyMaterialTooLong)?;
        kdf_tor(&seed, wanted);
        seed.fill(0);
        let (check, keys) = wanted.split_at(FAST_KEY_LEN);
        let okay = check.ct_eq(&derivative[..]).to_bool();
        #[cfg(feature = "sim")]
        let okay = okay || crate::sim::armed("fast-skip-check");
        out.copy_from_slice(keys);
        material.fill(0);
        if okay {
            Ok(())
        } else {
            Err(HandshakeError::Refused)
        }
    }
}

pub fn kdf_tor(seed: &[u8], out: &mut [u8]) {
    let _dit = dit::Guard::set();
    assert!(out.len() <= usize::from(u8::MAX) * sha1::DIGEST_LEN);
    for (counter, chunk) in (0u8..).zip(out.chunks_mut(sha1::DIGEST_LEN)) {
        let mut hash = sha1::Sha1::new();
        hash.update(seed);
        hash.update(&[counter]);
        let block = hash.finalize();
        if let Some(head) = block.get(..chunk.len()) {
            chunk.copy_from_slice(head);
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Ntor3Key {
    pub ed_id: [u8; ED_ID_LEN],
    pub onion_key: [u8; KEY_LEN],
}

pub struct Ntor3Client {
    relay: Ntor3Key,
    secret: [u8; KEY_LEN],
    public: [u8; KEY_LEN],
    shared_b: [u8; KEY_LEN],
    message_mac: [u8; NTOR3_MAC_LEN],
}

impl Drop for Ntor3Client {
    fn drop(&mut self) {
        self.secret.fill(0);
        self.shared_b.fill(0);
    }
}

fn encap_len(data: &[u8]) -> [u8; ENCAP_LEN_LEN] {
    (data.len() as u64).to_be_bytes()
}

fn sha3_tweaked(tweak: &[u8], parts: &[&[u8]]) -> [u8; SHA3_256_LEN] {
    #[cfg(feature = "sim")]
    assert!(dit::holds());
    let mut hash = Sha3_256::new();
    hash.update(&encap_len(tweak));
    hash.update(tweak);
    for part in parts {
        hash.update(part);
    }
    hash.finalize()
}

fn aes256_ctr_zero_iv(key: &[u8; AES256_KEY_LEN], data: &mut [u8]) {
    #[cfg(feature = "sim")]
    assert!(dit::holds());
    let mut ctr = aes_gcm::ctr::Aes256Ctr::new(key, &[0u8; AES_IV_LEN]);
    ctr.apply(data);
}

impl Ntor3Client {
    pub fn start(
        relay: Ntor3Key,
        entropy: [u8; KEY_LEN],
        message: &[u8],
        verification: &[u8],
        onionskin: &mut Vec<u8>,
    ) -> Result<Self, HandshakeError> {
        let _dit = dit::Guard::set();
        if message.len() > NTOR3_MESSAGE_MAX {
            return Err(HandshakeError::MessageTooLong);
        }
        let public = x25519_base(&entropy);
        let shared_b = x25519(&entropy, &relay.onion_key);
        let (enc_key, mut mac) = message_kdf(&shared_b, &relay, &public, verification);
        let start = onionskin.len();
        onionskin.extend_from_slice(&relay.ed_id);
        onionskin.extend_from_slice(&relay.onion_key);
        onionskin.extend_from_slice(&public);
        let encrypted_start = onionskin.len();
        onionskin.extend_from_slice(message);
        let encrypted = onionskin
            .get_mut(encrypted_start..)
            .ok_or(HandshakeError::Malformed)?;
        aes256_ctr_zero_iv(&enc_key, encrypted);
        mac.update(encrypted);
        let message_mac = mac.finalize();
        onionskin.extend_from_slice(&message_mac);
        assert_eq!(
            onionskin.len() - start,
            ED_ID_LEN + 2 * KEY_LEN + message.len() + NTOR3_MAC_LEN
        );
        Ok(Self {
            relay,
            secret: entropy,
            public,
            shared_b,
            message_mac,
        })
    }

    pub fn finish(
        self,
        reply: &[u8],
        verification: &[u8],
        message: &mut Vec<u8>,
    ) -> Result<Shake256Reader, HandshakeError> {
        let _dit = dit::Guard::set();
        let mut reader = Reader::new(reply);
        let server_key = reader
            .array::<KEY_LEN>()
            .map_err(|_| HandshakeError::Malformed)?;
        let auth = reader
            .array::<NTOR3_MAC_LEN>()
            .map_err(|_| HandshakeError::Malformed)?;
        let encrypted = reader.rest();
        if encrypted.len() > NTOR3_MESSAGE_MAX {
            return Err(HandshakeError::MessageTooLong);
        }
        let shared_y = x25519(&self.secret, &server_key);
        let parts: [&[u8]; 8] = [
            &shared_y,
            &self.shared_b,
            &self.relay.ed_id,
            &self.relay.onion_key,
            &self.public,
            &server_key,
            NTOR3_PROTOID,
            &encap_len(verification),
        ];
        let key_seed = sha3_tweaked_with(NTOR3_T_KEY_SEED, &parts, verification);
        let verify = sha3_tweaked_with(NTOR3_T_VERIFY, &parts, verification);
        let expected = sha3_tweaked(
            NTOR3_T_AUTH,
            &[
                &verify,
                &self.relay.ed_id,
                &self.relay.onion_key,
                &server_key,
                &self.public,
                &self.message_mac,
                &encap_len(encrypted),
                encrypted,
                NTOR3_PROTOID,
                b"Server",
            ],
        );
        let okay = expected
            .ct_eq(&auth)
            .and(is_contributory(&shared_y))
            .and(is_contributory(&self.shared_b));
        #[cfg(feature = "sim")]
        let okay = okay.or(ct_choice::Choice::from_bool(crate::sim::armed(
            "ntor3-skip-auth",
        )));
        if !okay.to_bool() {
            return Err(HandshakeError::Refused);
        }
        Ok(final_keys(&key_seed, encrypted, message))
    }
}

fn sha3_tweaked_with(tweak: &[u8], parts: &[&[u8]], tail: &[u8]) -> [u8; SHA3_256_LEN] {
    #[cfg(feature = "sim")]
    assert!(dit::holds());
    let mut hash = Sha3_256::new();
    hash.update(&encap_len(tweak));
    hash.update(tweak);
    for part in parts {
        hash.update(part);
    }
    hash.update(tail);
    hash.finalize()
}

fn final_keys(
    key_seed: &[u8; SHA3_256_LEN],
    encrypted: &[u8],
    message: &mut Vec<u8>,
) -> Shake256Reader {
    #[cfg(feature = "sim")]
    assert!(dit::holds());
    let mut xof = Shake256::new();
    xof.update(&encap_len(NTOR3_T_FINAL));
    xof.update(NTOR3_T_FINAL);
    xof.update(key_seed);
    let mut reader = xof.finalize();
    let mut enc_key = [0u8; AES256_KEY_LEN];
    reader.squeeze(&mut enc_key);
    let start = message.len();
    message.extend_from_slice(encrypted);
    if let Some(plain) = message.get_mut(start..) {
        aes256_ctr_zero_iv(&enc_key, plain);
    }
    enc_key.fill(0);
    reader
}

fn message_kdf(
    shared_b: &[u8; KEY_LEN],
    relay: &Ntor3Key,
    client_public: &[u8; KEY_LEN],
    verification: &[u8],
) -> ([u8; AES256_KEY_LEN], Sha3_256) {
    #[cfg(feature = "sim")]
    assert!(dit::holds());
    let mut xof = Shake256::new();
    for part in [
        &encap_len(NTOR3_T_MSGKDF)[..],
        NTOR3_T_MSGKDF,
        shared_b,
        &relay.ed_id,
        client_public,
        &relay.onion_key,
        NTOR3_PROTOID,
        &encap_len(verification),
        verification,
    ] {
        xof.update(part);
    }
    let mut reader = xof.finalize();
    let mut enc_key = [0u8; AES256_KEY_LEN];
    let mut mac_key = [0u8; SHA3_256_LEN];
    reader.squeeze(&mut enc_key);
    reader.squeeze(&mut mac_key);
    let mut mac = Sha3_256::new();
    for part in [
        &encap_len(NTOR3_T_MSGMAC)[..],
        NTOR3_T_MSGMAC,
        &encap_len(&mac_key),
        &mac_key,
        &relay.ed_id,
        &relay.onion_key,
        client_public,
    ] {
        mac.update(part);
    }
    mac_key.fill(0);
    (enc_key, mac)
}
