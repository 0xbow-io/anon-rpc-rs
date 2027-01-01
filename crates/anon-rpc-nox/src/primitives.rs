use chacha20_poly1305::chacha20;
use ct_wipe::Wipe;
use sha2_hmac::{Hmac, Sha256};

pub const KEY_LEN: usize = 32;
pub const STREAM_NONCE_LEN: usize = 12;

pub fn sha256_two(first: &[u8], second: &[u8]) -> [u8; KEY_LEN] {
    let mut hash = Sha256::new();
    hash.update(first);
    hash.update(second);
    hash.finalize()
}

pub fn sha256_public(parts: &[&[u8]]) -> [u8; KEY_LEN] {
    let mut hash = Sha256::new();
    for part in parts {
        hash.update_unwiped(part);
    }
    hash.finalize_unwiped()
}

pub fn hmac_sha256(key: &[u8; KEY_LEN], data: &[u8]) -> [u8; KEY_LEN] {
    let mut mac = Hmac::<Sha256>::new(key);
    mac.update(data);
    mac.finalize()
}

pub fn hkdf_expand_block(prk: &[u8; KEY_LEN], info: &[u8]) -> [u8; KEY_LEN] {
    let mut mac = Hmac::<Sha256>::new(prk);
    mac.update(info);
    mac.update(&[1]);
    mac.finalize()
}

pub fn chacha20_xor(key: &[u8; KEY_LEN], nonce: &[u8; STREAM_NONCE_LEN], data: &mut [u8]) {
    let applied = chacha20::apply_keystream(key, 0, nonce, data);
    assert!(
        applied.is_ok(),
        "a Sphinx body is far below the ChaCha20 block counter's 256 GiB"
    );
}

pub fn blake3_derive_key(context: &str, material: &[u8]) -> [u8; KEY_LEN] {
    blake3::derive_key(context, material)
}

pub fn blake3_keyed(key: &[u8; KEY_LEN], message: &[u8]) -> [u8; KEY_LEN] {
    blake3::keyed_hash(key, message)
}

pub fn keccak256(data: &[u8]) -> [u8; KEY_LEN] {
    keccak_kmac::keccak256(data)
}

pub fn wipe_key(key: &mut [u8; KEY_LEN]) {
    key.wipe();
}

pub fn ct_eq(a: &[u8], b: &[u8]) -> bool {
    use ct_choice::CtEq;
    a.len() == b.len() && a.ct_eq(b).to_bool()
}
