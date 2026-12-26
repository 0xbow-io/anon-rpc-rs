use alloc::vec::Vec;

use crate::chacha20::{self, KeyWords};
use crate::poly1305::{self, Limbs26, Limbs64};
use crate::{Error, chacha20poly1305};

fn words(key: &[u8; 32], nonce: &[u8; 12]) -> (KeyWords, [u32; 3]) {
    (KeyWords::new(key), chacha20::nonce_words(nonce))
}

pub fn chacha_quarter_round(a: u32, b: u32, c: u32, d: u32) -> [u32; 4] {
    let (a, b, c, d) = chacha20::quarter_round(a, b, c, d);
    [a, b, c, d]
}

pub fn chacha_qround_state(state: [u32; 16], idx: [usize; 4]) -> [u32; 16] {
    let mut s = state;
    chacha20::qround(&mut s, idx[0], idx[1], idx[2], idx[3]);
    s
}

pub fn chacha_setup(key: &[u8; 32], counter: u32, nonce: &[u8; 12]) -> [u32; 16] {
    let (key, nonce) = words(key, nonce);
    chacha20::init_state(&key.0, counter, &nonce)
}

pub fn chacha_rounds(key: &[u8; 32], counter: u32, nonce: &[u8; 12]) -> [u32; 16] {
    chacha20::rounds(&chacha_setup(key, counter, nonce))
}

pub fn chacha_block_state(key: &[u8; 32], counter: u32, nonce: &[u8; 12]) -> [u32; 16] {
    let (key, nonce) = words(key, nonce);
    chacha20::block_state(&key.0, counter, &nonce)
}

pub fn chacha_block(key: &[u8; 32], counter: u32, nonce: &[u8; 12]) -> [u8; 64] {
    let (key, nonce) = words(key, nonce);
    chacha20::block(&key.0, counter, &nonce)
}

pub fn chacha20_portable(
    key: &[u8; 32],
    counter: u32,
    nonce: &[u8; 12],
    buffer: &mut [u8],
) -> Result<(), Error> {
    if !chacha20::fits(counter, buffer.len()) {
        return Err(Error::CounterExhausted);
    }
    let (key, nonce) = words(key, nonce);
    chacha20::xor_keystream_portable(&key.0, counter, &nonce, buffer);
    Ok(())
}

pub fn poly1305_key_gen_portable(key: &[u8; 32], nonce: &[u8; 12]) -> [u8; 32] {
    let (key, nonce) = words(key, nonce);
    chacha20::first_half_block_portable(&key.0, 0, &nonce)
}

pub fn poly1305_key_gen(key: &[u8; 32], nonce: &[u8; 12]) -> [u8; 32] {
    chacha20poly1305::poly1305_key(key, nonce)
}

pub fn chacha_mac_data(aad: &[u8], ciphertext: &[u8]) -> Vec<u8> {
    chacha20poly1305::mac_data(aad, ciphertext)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Width {
    Limbs64,
    Limbs26,
}

pub fn poly1305_mac(width: Width, key: &[u8; 32], message: &[u8]) -> [u8; 16] {
    match width {
        Width::Limbs64 => {
            let mut acc = Limbs64::new(key);
            absorb64(&mut acc, message);
            acc.tag()
        }
        Width::Limbs26 => {
            let mut acc = Limbs26::new(key);
            absorb26(&mut acc, message);
            acc.tag()
        }
    }
}

fn absorb64(acc: &mut Limbs64, message: &[u8]) {
    for chunk in message.chunks(16) {
        if chunk.len() == 16 {
            acc.block(chunk, 0, true);
        } else {
            acc.block(&poly1305::pad_block(chunk), 0, false);
        }
    }
}

fn absorb26(acc: &mut Limbs26, message: &[u8]) {
    for chunk in message.chunks(16) {
        if chunk.len() == 16 {
            acc.block(chunk, 0, true);
        } else {
            acc.block(&poly1305::pad_block(chunk), 0, false);
        }
    }
}

pub fn poly1305_r(width: Width, key: &[u8; 32]) -> [u8; 17] {
    match width {
        Width::Limbs64 => Limbs64::new(key).r().to_be17(),
        Width::Limbs26 => Limbs26::new(key).r().to_be17(),
    }
}

pub fn poly1305_accumulator(width: Width, key: &[u8; 32], message: &[u8]) -> [u8; 17] {
    match width {
        Width::Limbs64 => {
            let mut acc = Limbs64::new(key);
            absorb64(&mut acc, message);
            acc.accumulator().to_be17()
        }
        Width::Limbs26 => {
            let mut acc = Limbs26::new(key);
            absorb26(&mut acc, message);
            acc.accumulator().to_be17()
        }
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "only the known-answer vectors call it, with inputs that keep every index in bounds"
)]
pub fn hchacha20(key: &[u8; 32], nonce: &[u8; 16]) -> [u8; 32] {
    let out = chacha20::hchacha20(&KeyWords::new(key).0, nonce);
    let mut bytes = [0u8; 32];
    for (i, w) in out.0.iter().enumerate() {
        bytes[4 * i..4 * i + 4].copy_from_slice(&w.to_le_bytes());
    }
    bytes
}

pub fn xchacha20(
    key: &[u8; 32],
    counter: u32,
    nonce: &[u8; 24],
    buffer: &mut [u8],
) -> Result<(), Error> {
    if !chacha20::fits(counter, buffer.len()) {
        return Err(Error::CounterExhausted);
    }
    let (subkey, nonce) = chacha20poly1305::xchacha_parts(key, nonce);
    chacha20::xor_keystream(&subkey.0, counter, &nonce, buffer);
    Ok(())
}
