use core::mem::ManuallyDrop;

use aes_gcm::ctr::Aes256Ctr;
use aes_gcm::gcm::Aes256Gcm;
use aes_gcm::kat::{self, Backends};
use chacha20_poly1305::chacha20poly1305::ChaCha20Poly1305;
use ct_wipe::Wipe;

use crate::{Library, Place, SECRET, key_octets, mix_octets, pieces_of};

const NONCE: [u8; 12] = [0x24; 12];
const PLAINTEXT: u8 = 0x5a;
const MESSAGE_OCTETS: usize = 3 * 64 + 8;
const PARTIAL_OCTETS: usize = MESSAGE_OCTETS % 64;
const LAST_BLOCK: u32 = 4;
const ONE_PASS_OCTETS: usize = 1024 + 8;
const CTR_OCTETS: usize = 15 * 16 + 4;
const BEFORE_WRAP: u32 = u32::MAX;

pub(crate) const LIBRARIES: [Library; 14] = [
    Library {
        name: "aes_gcm_short_keystream",
        place: Place::Stack,
        pieces: short_keystream_pieces,
        wiped: aes_gcm::<false>,
        kept: None,
        unreached: 0,
    },
    Library {
        name: "aes_gcm_key",
        place: Place::Heap,
        pieces: aes_gcm_key_pieces,
        wiped: aes_gcm::<false>,
        kept: Some(aes_gcm_kept::<false>),
        unreached: 0,
    },
    Library {
        name: "aes_gcm_portable_key",
        place: Place::Heap,
        pieces: ghash_key_pieces,
        wiped: aes_gcm::<true>,
        kept: Some(aes_gcm_kept::<true>),
        unreached: 0,
    },
    Library {
        name: "aes_gcm_one_pass_key",
        place: Place::Heap,
        pieces: aes_gcm_key_pieces,
        wiped: aes_gcm_long,
        kept: Some(aes_gcm_long_kept),
        unreached: 0,
    },
    Library {
        name: "aes_gcm_keystream",
        place: Place::Stack,
        pieces: keystream_pieces,
        wiped: aes_gcm_long,
        kept: None,
        unreached: 0,
    },
    Library {
        name: "aes_ctr_key",
        place: Place::Heap,
        pieces: aes_ctr_key_pieces,
        wiped: aes_ctr,
        kept: Some(aes_ctr_kept),
        unreached: 0,
    },
    Library {
        name: "aes_ctr_keystream",
        place: Place::Stack,
        pieces: ctr_keystream_pieces,
        wiped: aes_ctr,
        kept: None,
        unreached: 0,
    },
    Library {
        name: "aes_ctr_run_pad",
        place: Place::Stack,
        pieces: ctr_unboxed_pieces::<1, CTR_OCTETS>,
        wiped: aes_ctr_unboxed::<1, CTR_OCTETS>,
        kept: None,
        unreached: 0,
    },
    Library {
        name: "aes_ctr_tail_pad",
        place: Place::Stack,
        pieces: ctr_unboxed_pieces::<1, 4>,
        wiped: aes_ctr_unboxed::<1, 4>,
        kept: None,
        unreached: 0,
    },
    Library {
        name: "aes_ctr_block_pad",
        place: Place::Stack,
        pieces: ctr_unboxed_pieces::<1, 16>,
        wiped: aes_ctr_unboxed::<1, 16>,
        kept: None,
        unreached: 0,
    },
    Library {
        name: "aes_ctr_wrap_pad",
        place: Place::Stack,
        pieces: ctr_unboxed_pieces::<BEFORE_WRAP, 36>,
        wiped: aes_ctr_unboxed::<BEFORE_WRAP, 36>,
        kept: None,
        unreached: 0,
    },
    Library {
        name: "chacha20_poly1305_key",
        place: Place::Heap,
        pieces: chacha_key_pieces,
        wiped: chacha_seal,
        kept: Some(chacha_kept),
        unreached: 0,
    },
    Library {
        name: "poly1305_accumulator",
        place: Place::Stack,
        pieces: one_time_key_pieces,
        wiped: chacha_seal,
        kept: None,
        unreached: 0,
    },
    Library {
        name: "chacha20_last_block",
        place: Place::Stack,
        pieces: last_block_pieces,
        wiped: chacha_open,
        kept: None,
        unreached: 0,
    },
];

fn secret_key() -> [u8; 32] {
    key_octets::<32>(&[SECRET; 8])
}

fn aes_gcm_key_pieces() -> Vec<u64> {
    let key = secret_key();
    let mut pieces: Vec<u64> = pieces_of(kat::aes_round_keys(&key).as_flattened()).collect();
    pieces.extend(ghash_key_pieces());
    pieces
}

fn ghash_key_pieces() -> Vec<u64> {
    let h = u128::from_be_bytes(kat::aes_encrypt(
        Backends::Portable,
        &secret_key(),
        &[0; 16],
    ));
    #[expect(clippy::cast_possible_truncation, reason = "the halves of `H`")]
    let (high, low) = ((h >> 64) as u64, h as u64);
    [high, low, high ^ low]
        .into_iter()
        .flat_map(|half| [half, half.reverse_bits()])
        .collect()
}

fn seal_aes(cipher: &Aes256Gcm) -> u64 {
    let mut buffer = [PLAINTEXT; MESSAGE_OCTETS];
    let tag = cipher.seal_in_place_detached(&NONCE, &[], &mut buffer);
    mix_octets(&buffer) ^ tag.map_or(0, |tag| mix_octets(&tag))
}

fn aes_key<const PORTABLE: bool>(key: &[u64; 8]) -> Aes256Gcm {
    let mut octets = key_octets::<32>(key);
    let cipher = if PORTABLE {
        Aes256Gcm::new_portable(&octets)
    } else {
        Aes256Gcm::new(&octets)
    };
    octets.wipe();
    cipher
}

#[inline(never)]
fn aes_gcm<const PORTABLE: bool>(key: &[u64; 8]) -> u64 {
    let cipher = Box::new(aes_key::<PORTABLE>(key));
    seal_aes(&cipher)
}

#[inline(never)]
fn aes_gcm_kept<const PORTABLE: bool>(key: &[u64; 8]) -> u64 {
    let cipher = Box::new(ManuallyDrop::new(aes_key::<PORTABLE>(key)));
    seal_aes(&cipher)
}

fn short_keystream_pieces() -> Vec<u64> {
    keystream_pieces_of(MESSAGE_OCTETS)
}

fn keystream_pieces() -> Vec<u64> {
    keystream_pieces_of(ONE_PASS_OCTETS)
}

fn keystream_pieces_of(octets: usize) -> Vec<u64> {
    let key = secret_key();
    let blocks = u32::try_from(octets.div_ceil(16)).unwrap_or_default();
    let mut pieces = Vec::new();
    for counter in 1..=blocks + 1 {
        let mut block = [0; 16];
        block[..12].copy_from_slice(&NONCE);
        block[12..].copy_from_slice(&counter.to_be_bytes());
        pieces.extend(pieces_of(&kat::aes_encrypt(
            Backends::Portable,
            &key,
            &block,
        )));
    }
    pieces
}

fn seal_aes_long(cipher: &Aes256Gcm) -> u64 {
    let mut buffer = vec![PLAINTEXT; ONE_PASS_OCTETS];
    let tag = cipher.seal_in_place_detached(&NONCE, &NONCE, &mut buffer);
    mix_octets(&buffer) ^ tag.map_or(0, |tag| mix_octets(&tag))
}

#[inline(never)]
fn aes_gcm_long(key: &[u64; 8]) -> u64 {
    let cipher = Box::new(aes_key::<false>(key));
    seal_aes_long(&cipher)
}

#[inline(never)]
fn aes_gcm_long_kept(key: &[u64; 8]) -> u64 {
    let cipher = Box::new(ManuallyDrop::new(aes_key::<false>(key)));
    seal_aes_long(&cipher)
}

fn aes_ctr_key_pieces() -> Vec<u64> {
    let mut pieces: Vec<u64> =
        pieces_of(kat::aes_round_keys(&secret_key()).as_flattened()).collect();
    let last = kat::aes_encrypt(Backends::Portable, &secret_key(), &ctr_iv(CTR_OCTETS / 16));
    pieces.extend(pieces_of(&last));
    pieces
}

fn ctr_keystream_pieces() -> Vec<u64> {
    keystream_pieces_of(CTR_OCTETS)
}

fn ctr_iv(block: usize) -> [u8; 16] {
    iv_from(u32::try_from(block + 1).unwrap_or_default())
}

fn ctr_key(key: &[u64; 8]) -> Aes256Ctr {
    let mut octets = key_octets::<32>(key);
    let cipher = Aes256Ctr::new(&octets, &ctr_iv(0));
    octets.wipe();
    cipher
}

fn encrypt_ctr(cipher: &mut Aes256Ctr) -> u64 {
    let mut buffer = [PLAINTEXT; CTR_OCTETS];
    cipher.apply(&mut buffer);
    mix_octets(&buffer)
}

#[inline(never)]
fn aes_ctr(key: &[u64; 8]) -> u64 {
    let mut cipher = Box::new(ctr_key(key));
    encrypt_ctr(&mut cipher)
}

fn iv_from(low: u32) -> [u8; 16] {
    let mut iv = [0; 16];
    iv[..12].copy_from_slice(&NONCE);
    iv[12..].copy_from_slice(&low.to_be_bytes());
    iv
}

fn ctr_unboxed_pieces<const LOW: u32, const OCTETS: usize>() -> Vec<u64> {
    let first = u128::from_be_bytes(iv_from(LOW));
    (0..OCTETS.div_ceil(16) as u128)
        .flat_map(|block| {
            let counter = first.wrapping_add(block).to_be_bytes();
            let pad = kat::aes_encrypt(Backends::Portable, &secret_key(), &counter);
            pieces_of(&pad).collect::<Vec<u64>>()
        })
        .collect()
}

#[inline(never)]
fn aes_ctr_unboxed<const LOW: u32, const OCTETS: usize>(key: &[u64; 8]) -> u64 {
    let mut octets = key_octets::<32>(key);
    let mut cipher = Aes256Ctr::new(&octets, &iv_from(LOW));
    octets.wipe();
    let mut buffer = [PLAINTEXT; OCTETS];
    cipher.apply(&mut buffer);
    mix_octets(&buffer)
}

#[inline(never)]
fn aes_ctr_kept(key: &[u64; 8]) -> u64 {
    let mut cipher = Box::new(ManuallyDrop::new(ctr_key(key)));
    encrypt_ctr(&mut cipher)
}

fn chacha_key_pieces() -> Vec<u64> {
    pieces_of(&secret_key()).collect()
}

fn one_time_key_pieces() -> Vec<u64> {
    let mut one_time = chacha20_poly1305::kat::poly1305_key_gen(&secret_key(), &NONCE);
    for (at, octet) in one_time.iter_mut().enumerate().take(16) {
        *octet &= match at {
            3 | 7 | 11 | 15 => 0x0f,
            4 | 8 | 12 => 0xfc,
            _ => 0xff,
        };
    }
    let mut pieces: Vec<u64> = pieces_of(&one_time).collect();
    if cfg!(target_arch = "x86_64") {
        pieces.remove(1);
    }
    pieces
}

fn last_block_pieces() -> Vec<u64> {
    let keystream = chacha20_poly1305::kat::chacha_block(&secret_key(), LAST_BLOCK, &NONCE);
    pieces_of(&keystream[PARTIAL_OCTETS..]).collect()
}

fn chacha_key(key: &[u64; 8]) -> ChaCha20Poly1305 {
    let mut octets = key_octets::<32>(key);
    let cipher = ChaCha20Poly1305::new(&octets);
    octets.wipe();
    cipher
}

fn seal_chacha(cipher: &ChaCha20Poly1305, buffer: &mut [u8; MESSAGE_OCTETS]) -> [u8; 16] {
    cipher
        .seal_in_place_detached(&NONCE, &[], buffer)
        .unwrap_or_default()
}

#[inline(never)]
fn chacha_seal(key: &[u64; 8]) -> u64 {
    let cipher = Box::new(chacha_key(key));
    let mut buffer = [PLAINTEXT; MESSAGE_OCTETS];
    let tag = seal_chacha(&cipher, &mut buffer);
    mix_octets(&buffer) ^ mix_octets(&tag)
}

#[inline(never)]
fn chacha_kept(key: &[u64; 8]) -> u64 {
    let cipher = Box::new(ManuallyDrop::new(chacha_key(key)));
    let mut buffer = [PLAINTEXT; MESSAGE_OCTETS];
    let tag = seal_chacha(&cipher, &mut buffer);
    mix_octets(&buffer) ^ mix_octets(&tag)
}

#[inline(never)]
fn chacha_open(key: &[u64; 8]) -> u64 {
    let cipher = Box::new(chacha_key(key));
    let mut buffer = [PLAINTEXT; MESSAGE_OCTETS];
    let tag = seal_chacha(&cipher, &mut buffer);
    let opened = cipher.open_in_place_detached(&NONCE, &[], &mut buffer, &tag);
    mix_octets(&buffer) ^ u64::from(opened.is_ok())
}
