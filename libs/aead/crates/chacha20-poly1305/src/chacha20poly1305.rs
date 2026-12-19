#[cfg(feature = "alloc")]
use alloc::vec::Vec;

use crate::chacha20::{self, KeyWords};
use crate::poly1305::{self, Accumulator};
#[cfg(feature = "alloc")]
use crate::vector::{open_buffer, seal_buffer, sealed_vec};
use crate::{Error, TAG_BYTES, ct};

pub const KEY_BYTES: usize = 32;
pub const NONCE_BYTES: usize = 12;
pub const XNONCE_BYTES: usize = 24;
pub const P_MAX: u64 = (chacha20::BLOCKS - 1) * chacha20::BLOCK_BYTES as u64;

fn one_time_key(key: &[u32; 8], nonce: &[u32; 3]) -> [u8; poly1305::KEY_BYTES] {
    chacha20::first_half_block(key, 0, nonce)
}

fn tag(otk: &[u8; poly1305::KEY_BYTES], aad: &[u8], ciphertext: &[u8]) -> [u8; TAG_BYTES] {
    let mut acc = Accumulator::new(otk);
    poly1305::absorb_padded(&mut acc, aad);
    poly1305::absorb_padded(&mut acc, ciphertext);
    let mut lengths = [0u8; poly1305::BLOCK_BYTES];
    lengths[..8].copy_from_slice(&(aad.len() as u64).to_le_bytes());
    lengths[8..].copy_from_slice(&(ciphertext.len() as u64).to_le_bytes());
    acc.block(&lengths, 0, true);
    acc.tag()
}

pub(crate) fn check_length(len: usize) -> Result<(), Error> {
    if len as u64 > P_MAX {
        return Err(Error::TooLong);
    }
    Ok(())
}

fn seal(
    key: &[u32; 8],
    nonce: &[u32; 3],
    aad: &[u8],
    buffer: &mut [u8],
) -> Result<[u8; TAG_BYTES], Error> {
    check_length(buffer.len())?;
    let otk = ct_wipe::Secret::new(one_time_key(key, nonce));
    chacha20::xor_keystream(key, 1, nonce, buffer);
    Ok(tag(&otk, aad, buffer))
}

fn open(
    key: &[u32; 8],
    nonce: &[u32; 3],
    aad: &[u8],
    buffer: &mut [u8],
    expected: &[u8; TAG_BYTES],
) -> Result<(), Error> {
    check_length(buffer.len())?;
    let otk = ct_wipe::Secret::new(one_time_key(key, nonce));
    let computed = tag(&otk, aad, buffer);
    if !ct::tags_equal(&computed, expected, TAG_BYTES) {
        ct::clear(buffer);
        return Err(Error::Unauthentic);
    }
    chacha20::xor_keystream(key, 1, nonce, buffer);
    Ok(())
}

fn xchacha_nonce(nonce: &[u8; XNONCE_BYTES]) -> [u32; 3] {
    [0, chacha20::le32(nonce, 16), chacha20::le32(nonce, 20)]
}

fn xchacha_subkey(key: &[u32; 8], nonce: &[u8; XNONCE_BYTES]) -> KeyWords {
    let mut head = [0u8; 16];
    head.copy_from_slice(&nonce[..16]);
    chacha20::hchacha20(key, &head)
}

pub struct ChaCha20Poly1305 {
    key: KeyWords,
}

impl ChaCha20Poly1305 {
    pub fn new(key: &[u8; KEY_BYTES]) -> Self {
        Self {
            key: KeyWords::new(key),
        }
    }

    pub fn seal_in_place_detached(
        &self,
        nonce: &[u8; NONCE_BYTES],
        aad: &[u8],
        buffer: &mut [u8],
    ) -> Result<[u8; TAG_BYTES], Error> {
        seal(&self.key.0, &chacha20::nonce_words(nonce), aad, buffer)
    }

    pub fn open_in_place_detached(
        &self,
        nonce: &[u8; NONCE_BYTES],
        aad: &[u8],
        buffer: &mut [u8],
        tag: &[u8; TAG_BYTES],
    ) -> Result<(), Error> {
        open(&self.key.0, &chacha20::nonce_words(nonce), aad, buffer, tag)
    }

    #[cfg(feature = "alloc")]
    pub fn seal(
        &self,
        nonce: &[u8; NONCE_BYTES],
        aad: &[u8],
        plaintext: &[u8],
    ) -> Result<Vec<u8>, Error> {
        let mut out = seal_buffer(plaintext);
        let sealed = self.seal_in_place_detached(nonce, aad, &mut out);
        sealed_vec(out, sealed)
    }

    #[cfg(feature = "alloc")]
    pub fn open(
        &self,
        nonce: &[u8; NONCE_BYTES],
        aad: &[u8],
        sealed: &[u8],
    ) -> Result<Vec<u8>, Error> {
        let Some((mut out, tag)) = open_buffer(sealed) else {
            return Err(Error::Unauthentic);
        };
        self.open_in_place_detached(nonce, aad, &mut out, &tag)?;
        Ok(out)
    }
}

pub struct XChaCha20Poly1305 {
    key: KeyWords,
}

impl XChaCha20Poly1305 {
    pub fn new(key: &[u8; KEY_BYTES]) -> Self {
        Self {
            key: KeyWords::new(key),
        }
    }

    pub fn seal_in_place_detached(
        &self,
        nonce: &[u8; XNONCE_BYTES],
        aad: &[u8],
        buffer: &mut [u8],
    ) -> Result<[u8; TAG_BYTES], Error> {
        let subkey = xchacha_subkey(&self.key.0, nonce);
        seal(&subkey.0, &xchacha_nonce(nonce), aad, buffer)
    }

    pub fn open_in_place_detached(
        &self,
        nonce: &[u8; XNONCE_BYTES],
        aad: &[u8],
        buffer: &mut [u8],
        tag: &[u8; TAG_BYTES],
    ) -> Result<(), Error> {
        let subkey = xchacha_subkey(&self.key.0, nonce);
        open(&subkey.0, &xchacha_nonce(nonce), aad, buffer, tag)
    }

    #[cfg(feature = "alloc")]
    pub fn seal(
        &self,
        nonce: &[u8; XNONCE_BYTES],
        aad: &[u8],
        plaintext: &[u8],
    ) -> Result<Vec<u8>, Error> {
        let mut out = seal_buffer(plaintext);
        let sealed = self.seal_in_place_detached(nonce, aad, &mut out);
        sealed_vec(out, sealed)
    }

    #[cfg(feature = "alloc")]
    pub fn open(
        &self,
        nonce: &[u8; XNONCE_BYTES],
        aad: &[u8],
        sealed: &[u8],
    ) -> Result<Vec<u8>, Error> {
        let Some((mut out, tag)) = open_buffer(sealed) else {
            return Err(Error::Unauthentic);
        };
        self.open_in_place_detached(nonce, aad, &mut out, &tag)?;
        Ok(out)
    }
}

#[cfg(feature = "kat")]
pub(crate) fn mac_data(aad: &[u8], ciphertext: &[u8]) -> Vec<u8> {
    let pad = |len: usize| (16 - len % 16) % 16;
    let mut out = Vec::new();
    out.extend_from_slice(aad);
    out.resize(out.len() + pad(aad.len()), 0);
    out.extend_from_slice(ciphertext);
    out.resize(out.len() + pad(ciphertext.len()), 0);
    out.extend_from_slice(&(aad.len() as u64).to_le_bytes());
    out.extend_from_slice(&(ciphertext.len() as u64).to_le_bytes());
    out
}

#[cfg(feature = "kat")]
pub(crate) fn xchacha_parts(
    key: &[u8; KEY_BYTES],
    nonce: &[u8; XNONCE_BYTES],
) -> (KeyWords, [u32; 3]) {
    let key = KeyWords::new(key);
    (xchacha_subkey(&key.0, nonce), xchacha_nonce(nonce))
}

#[cfg(feature = "kat")]
pub(crate) fn poly1305_key(key: &[u8; KEY_BYTES], nonce: &[u8; NONCE_BYTES]) -> [u8; 32] {
    one_time_key(&KeyWords::new(key).0, &chacha20::nonce_words(nonce))
}
