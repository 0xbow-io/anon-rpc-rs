use aes_gcm::kat::Backends;
use chacha20_poly1305::chacha20poly1305::XChaCha20Poly1305;
use chacha20_poly1305::kat;

use crate::checks::{
    AES128, BLOCKS, CHACHA, Opening, XCHACHA, blocks_for, theirs_chacha20, theirs_sealed,
};
use crate::harness::{CANARIES, Counts, outcome};
use crate::input::Input;

const MAC_DATA_UNPADDED: usize = 0;
const KEYSTREAM_FROM_BLOCK_ZERO: usize = 1;
const XCHACHA_NONCE_TAIL_DROPPED: usize = 2;
const GCM_COUNTER_FROM_J0: usize = 3;
const OPEN_ACCEPTS_TAMPERED: usize = 4;
const KEYSTREAM_PAST_LAST_BLOCK: usize = 5;

const _: () = assert!(CANARIES.len() == 6, "every canary has an index above");

const POLY1305_BLOCK: usize = 16;
const CHACHA_BLOCK: usize = 64;
const AES_BLOCK: usize = 16;
const DISTINCT_OCTETS: usize = 16;

pub fn run(input: &Input, counts: &mut Counts) {
    mac_data_unpadded(input, counts);
    keystream_from_block_zero(input, counts);
    xchacha_nonce_tail_dropped(input, counts);
    gcm_counter_from_j0(input, counts);
    open_accepts_tampered(input, counts);
    keystream_past_last_block(input, counts);
}

fn mac_data_unpadded(input: &Input, counts: &mut Counts) {
    let (ciphertext, tag) = theirs_sealed(input, &CHACHA);
    let one_time_key = kat::poly1305_key_gen(&input.key, &input.nonce12());
    let lengths = [
        (input.aad.len() as u64).to_le_bytes(),
        (ciphertext.len() as u64).to_le_bytes(),
    ]
    .concat();
    let data = [&input.aad[..], &ciphertext, &lengths].concat();
    let planted = chacha20_poly1305::poly1305::mac(&one_time_key, &data);
    let armed = !input.aad.len().is_multiple_of(POLY1305_BLOCK)
        || !ciphertext.len().is_multiple_of(POLY1305_BLOCK);
    counts.canary(MAC_DATA_UNPADDED, armed, &planted, &tag);
}

fn keystream_from_block_zero(input: &Input, counts: &mut Counts) {
    let (ciphertext, _) = theirs_sealed(input, &CHACHA);
    let mut planted = input.message.clone();
    chacha20_poly1305::chacha20::apply_keystream(&input.key, 0, &input.nonce12(), &mut planted)
        .expect("a message of at most a few hundred octets fits from block 0");
    counts.canary(
        KEYSTREAM_FROM_BLOCK_ZERO,
        input.message.len() >= DISTINCT_OCTETS,
        &planted,
        &ciphertext,
    );
}

fn xchacha_nonce_tail_dropped(input: &Input, counts: &mut Counts) {
    let (ciphertext, tag) = theirs_sealed(input, &XCHACHA);
    let mut nonce = input.nonce;
    nonce[16..].fill(0);
    let planted = XChaCha20Poly1305::new(&input.key)
        .seal(&nonce, &input.aad, &input.message)
        .expect("a message of at most a few hundred octets seals");
    counts.canary(
        XCHACHA_NONCE_TAIL_DROPPED,
        nonce != input.nonce,
        &planted,
        &[&ciphertext[..], &tag].concat(),
    );
}

fn gcm_counter_from_j0(input: &Input, counts: &mut Counts) {
    let (ciphertext, _) = theirs_sealed(input, &AES128);
    let key = &input.key[..16];
    let mut planted = input.message.clone();
    let mut counter = 1u32;
    for chunk in planted.chunks_mut(AES_BLOCK) {
        let mut block = [0u8; AES_BLOCK];
        block[..12].copy_from_slice(&input.nonce[..12]);
        block[12..].copy_from_slice(&counter.to_be_bytes());
        let keystream = aes_gcm::kat::aes_encrypt(Backends::Portable, key, &block);
        for (octet, pad) in chunk.iter_mut().zip(keystream) {
            *octet ^= pad;
        }
        counter = counter.wrapping_add(1);
    }
    counts.canary(
        GCM_COUNTER_FROM_J0,
        input.message.len() >= DISTINCT_OCTETS,
        &planted,
        &ciphertext,
    );
}

fn open_accepts_tampered(input: &Input, counts: &mut Counts) {
    let (ciphertext, tag) = theirs_sealed(input, &CHACHA);
    let opening = Opening::tampered(input, &CHACHA, &ciphertext, &tag);
    let (theirs, _) = opening.run(CHACHA.theirs.1);
    counts.canary(
        OPEN_ACCEPTS_TAMPERED,
        opening.changed,
        &outcome(Some(&input.message)),
        &outcome(theirs),
    );
}

fn keystream_past_last_block(input: &Input, counts: &mut Counts) {
    let armed = u64::from(input.counter) + blocks_for(input.message.len()) > BLOCKS;
    if !armed {
        return;
    }
    let mut planted = input.message.clone();
    let mut counter = input.counter;
    for chunk in planted.chunks_mut(CHACHA_BLOCK) {
        let keystream = kat::chacha_block(&input.key, counter, &input.nonce12());
        for (octet, pad) in chunk.iter_mut().zip(keystream) {
            *octet ^= pad;
        }
        counter = counter.wrapping_add(1);
    }
    counts.canary(
        KEYSTREAM_PAST_LAST_BLOCK,
        armed,
        &outcome(Some(planted)),
        &outcome(theirs_chacha20(input)),
    );
}
