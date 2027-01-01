use ct_wipe::Wipe;

use crate::primitives::{
    KEY_LEN, STREAM_NONCE_LEN, chacha20_xor, hkdf_expand_block, sha256_two, wipe_key,
};

pub const MIN_BODY_LEN: usize = KEY_LEN + 1;

#[derive(Clone)]
pub struct LionessKeys {
    pub k1: [u8; KEY_LEN],
    pub k2: [u8; KEY_LEN],
    pub k3: [u8; KEY_LEN],
    pub k4: [u8; KEY_LEN],
}

impl Drop for LionessKeys {
    fn drop(&mut self) {
        self.k1.wipe();
        self.k2.wipe();
        self.k3.wipe();
        self.k4.wipe();
    }
}

impl LionessKeys {
    pub fn from_pi(pi: &[u8; KEY_LEN]) -> LionessKeys {
        LionessKeys {
            k1: hkdf_expand_block(pi, b"lioness_k1"),
            k2: hkdf_expand_block(pi, b"lioness_k2"),
            k3: hkdf_expand_block(pi, b"lioness_k3"),
            k4: hkdf_expand_block(pi, b"lioness_k4"),
        }
    }

    pub fn to_bytes(&self) -> [u8; 4 * KEY_LEN] {
        let mut out = [0u8; 4 * KEY_LEN];
        for (chunk, key) in out
            .as_chunks_mut::<KEY_LEN>()
            .0
            .iter_mut()
            .zip([&self.k1, &self.k2, &self.k3, &self.k4])
        {
            *chunk = *key;
        }
        out
    }

    pub fn from_bytes(bytes: &[u8; 4 * KEY_LEN]) -> LionessKeys {
        let mut keys = [[0u8; KEY_LEN]; 4];
        for (key, chunk) in keys.iter_mut().zip(bytes.as_chunks::<KEY_LEN>().0) {
            *key = *chunk;
        }
        let [k1, k2, k3, k4] = keys;
        LionessKeys { k1, k2, k3, k4 }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BodyTooShort;

pub fn encrypt(keys: &LionessKeys, body: &mut [u8]) -> Result<(), BodyTooShort> {
    let (right, left) = split(body)?;
    stream_round(&keys.k2, right, left);
    hash_round(&keys.k1, left, right);
    stream_round(&keys.k4, right, left);
    hash_round(&keys.k3, left, right);
    Ok(())
}

pub fn decrypt(keys: &LionessKeys, body: &mut [u8]) -> Result<(), BodyTooShort> {
    let (right, left) = split(body)?;
    hash_round(&keys.k3, left, right);
    stream_round(&keys.k4, right, left);
    hash_round(&keys.k1, left, right);
    stream_round(&keys.k2, right, left);
    Ok(())
}

fn split(body: &mut [u8]) -> Result<(&mut [u8; KEY_LEN], &mut [u8]), BodyTooShort> {
    if body.len() < MIN_BODY_LEN {
        return Err(BodyTooShort);
    }
    let (right, left) = body.split_at_mut(KEY_LEN);
    let right: &mut [u8; KEY_LEN] = right.try_into().map_err(|_| BodyTooShort)?;
    Ok((right, left))
}

fn hash_round(key: &[u8; KEY_LEN], input: &[u8], target: &mut [u8; KEY_LEN]) {
    let mut hash = sha256_two(key, input);
    for (t, h) in target.iter_mut().zip(hash.iter()) {
        *t ^= h;
    }
    wipe_key(&mut hash);
}

fn stream_round(key: &[u8; KEY_LEN], source: &[u8; KEY_LEN], target: &mut [u8]) {
    let mut derived = sha256_two(key, source);
    let mut nonce = [0u8; STREAM_NONCE_LEN];
    nonce.copy_from_slice(&source[..STREAM_NONCE_LEN]);
    chacha20_xor(&derived, &nonce, target);
    wipe_key(&mut derived);
    nonce.wipe();
}
