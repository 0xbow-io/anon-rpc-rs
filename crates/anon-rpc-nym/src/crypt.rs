use aes_gcm::ctr::Aes128Ctr;
use ct_wipe::Wipe;

pub const KEY_LEN: usize = 32;
pub const STREAM_KEY_LEN: usize = 16;

pub fn stream(key: &[u8; STREAM_KEY_LEN], data: &mut [u8]) {
    Aes128Ctr::new(key, &[0; 16]).apply(data);
}

pub fn blake3_hkdf(salt: &[u8], ikm: &[u8; KEY_LEN]) -> [u8; KEY_LEN] {
    let mut okm = [0u8; KEY_LEN];
    let expanded = blake3::hkdf(Some(salt), ikm, &[], &mut okm);
    assert!(
        expanded.is_ok(),
        "one hash output is below the limit of 255"
    );
    okm
}

pub fn shared_stream_key(private: &[u8; KEY_LEN], public: &[u8; KEY_LEN]) -> [u8; STREAM_KEY_LEN] {
    let mut shared = x25519::x25519(private, public);
    let mut okm = blake3_hkdf(&[], &shared);
    let mut key = [0u8; STREAM_KEY_LEN];
    for (to, from) in key.iter_mut().zip(&okm) {
        *to = *from;
    }
    shared.wipe();
    okm.wipe();
    key
}
