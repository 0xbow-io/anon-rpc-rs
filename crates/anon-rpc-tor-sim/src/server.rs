use aes_gcm::ctr::Aes256Ctr;
use anon_rpc_tor::cgo::CGO_MATERIAL_LEN;
use anon_rpc_tor::crypt::TOR1_MATERIAL_LEN;
use anon_rpc_tor::handshake::{NTOR3_CIRCUIT_VERIFICATION, kdf_tor};
use anon_rpc_tor::rng::Drbg;
use keccak_kmac::{Sha3_256, Shake256};
use sha2_hmac::{Hmac, Sha256};
use x25519::{x25519, x25519_base};

use crate::identity::Identity;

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

pub type Material = [u8; CGO_MATERIAL_LEN];

pub struct Created {
    pub reply: Vec<u8>,
    pub material: Material,
    pub client_message: Vec<u8>,
}

pub fn fast(onionskin: &[u8], rng: &mut Drbg) -> Option<Created> {
    let x: [u8; 20] = onionskin.get(..20)?.try_into().ok()?;
    let y = rng.array::<20>();
    let mut seed = x.to_vec();
    seed.extend_from_slice(&y);
    let mut keys = [0u8; 20 + TOR1_MATERIAL_LEN];
    kdf_tor(&seed, &mut keys);
    let mut reply = y.to_vec();
    reply.extend_from_slice(&keys[..20]);
    let mut material = [0u8; CGO_MATERIAL_LEN];
    material[..TOR1_MATERIAL_LEN].copy_from_slice(&keys[20..]);
    Some(Created {
        reply,
        material,
        client_message: Vec::new(),
    })
}

fn hmac(key: &[u8], parts: &[&[u8]]) -> [u8; 32] {
    let mut mac = Hmac::<Sha256>::new(key);
    for part in parts {
        mac.update(part);
    }
    mac.finalize()
}

fn hkdf_expand(prk: &[u8; 32], info: &[u8], out: &mut [u8]) {
    let mut previous: Vec<u8> = Vec::new();
    for (counter, chunk) in (1u8..).zip(out.chunks_mut(32)) {
        let block = hmac(prk, &[&previous, info, &[counter]]);
        chunk.copy_from_slice(&block[..chunk.len()]);
        previous = block.to_vec();
    }
}

pub fn ntor(identity: &Identity, onionskin: &[u8], rng: &mut Drbg) -> Option<Created> {
    let id = onionskin.get(..20)?;
    let b: [u8; 32] = onionskin.get(20..52)?.try_into().ok()?;
    let x: [u8; 32] = onionskin.get(52..84)?.try_into().ok()?;
    if id != identity.rsa_id() {
        return None;
    }
    let secret = identity.ntor_secret_for(&b)?;
    let y_secret = rng.array::<32>();
    let y = x25519_base(&y_secret);
    let xy = x25519(&y_secret, &x);
    let xb = x25519(secret, &x);
    let parts: [&[u8]; 7] = [&xy, &xb, id, &b, &x, &y, NTOR_PROTOID];
    let key_seed = hmac(NTOR_T_KEY, &parts);
    let verify = hmac(NTOR_T_VERIFY, &parts);
    let auth = hmac(
        NTOR_T_MAC,
        &[&verify, id, &b, &y, &x, NTOR_PROTOID, b"Server"],
    );
    let mut material = [0u8; CGO_MATERIAL_LEN];
    hkdf_expand(&key_seed, NTOR_M_EXPAND, &mut material[..TOR1_MATERIAL_LEN]);
    let mut reply = y.to_vec();
    reply.extend_from_slice(&auth);
    Some(Created {
        reply,
        material,
        client_message: Vec::new(),
    })
}

fn encap(data: &[u8]) -> [u8; 8] {
    (data.len() as u64).to_be_bytes()
}

fn sha3(tweak: &[u8], parts: &[&[u8]]) -> [u8; 32] {
    let mut hash = Sha3_256::new();
    hash.update(&encap(tweak));
    hash.update(tweak);
    for part in parts {
        hash.update(part);
    }
    hash.finalize()
}

fn ctr(key: &[u8; 32], data: &mut [u8]) {
    Aes256Ctr::new(key, &[0u8; 16]).apply(data);
}

pub fn ntor3(
    identity: &Identity,
    onionskin: &[u8],
    reply_message: &dyn Fn(&[u8]) -> Option<Vec<u8>>,
    rng: &mut Drbg,
) -> Option<Created> {
    let id: [u8; 32] = onionskin.get(..32)?.try_into().ok()?;
    let b: [u8; 32] = onionskin.get(32..64)?.try_into().ok()?;
    let x: [u8; 32] = onionskin.get(64..96)?.try_into().ok()?;
    let mac_start = onionskin.len().checked_sub(32)?;
    let encrypted = onionskin.get(96..mac_start)?;
    let mac: [u8; 32] = onionskin.get(mac_start..)?.try_into().ok()?;
    if id != identity.ed_id() {
        return None;
    }
    let secret = identity.ntor_secret_for(&b)?;
    let verification = NTOR3_CIRCUIT_VERIFICATION;
    let xb = x25519(secret, &x);
    let mut xof = Shake256::new();
    for part in [
        &encap(NTOR3_T_MSGKDF)[..],
        NTOR3_T_MSGKDF,
        &xb,
        &id,
        &x,
        &b,
        NTOR3_PROTOID,
        &encap(verification),
        verification,
    ] {
        xof.update(part);
    }
    let mut stream = xof.finalize();
    let mut enc_key = [0u8; 32];
    let mut mac_key = [0u8; 32];
    stream.squeeze(&mut enc_key);
    stream.squeeze(&mut mac_key);
    let expected = sha3(
        NTOR3_T_MSGMAC,
        &[&encap(&mac_key), &mac_key, &id, &b, &x, encrypted],
    );
    if expected != mac {
        return None;
    }
    let mut client_message = encrypted.to_vec();
    ctr(&enc_key, &mut client_message);
    let y_secret = rng.array::<32>();
    let y = x25519_base(&y_secret);
    let xy = x25519(&y_secret, &x);
    let parts: [&[u8]; 9] = [
        &xy,
        &xb,
        &id,
        &b,
        &x,
        &y,
        NTOR3_PROTOID,
        &encap(verification),
        verification,
    ];
    let key_seed = sha3(NTOR3_T_KEY_SEED, &parts);
    let verify = sha3(NTOR3_T_VERIFY, &parts);
    let mut xof = Shake256::new();
    xof.update(&encap(NTOR3_T_FINAL));
    xof.update(NTOR3_T_FINAL);
    xof.update(&key_seed);
    let mut stream = xof.finalize();
    let mut server_key = [0u8; 32];
    stream.squeeze(&mut server_key);
    let mut server_message = reply_message(&client_message)?;
    ctr(&server_key, &mut server_message);
    let auth = sha3(
        NTOR3_T_AUTH,
        &[
            &verify,
            &id,
            &b,
            &y,
            &x,
            &mac,
            &encap(&server_message),
            &server_message,
            NTOR3_PROTOID,
            b"Server",
        ],
    );
    let mut material = [0u8; CGO_MATERIAL_LEN];
    stream.squeeze(&mut material);
    let mut reply = y.to_vec();
    reply.extend_from_slice(&auth);
    reply.extend_from_slice(&server_message);
    Some(Created {
        reply,
        material,
        client_message,
    })
}
