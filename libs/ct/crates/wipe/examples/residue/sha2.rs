use core::hint::black_box;
use core::mem::ManuallyDrop;

use ct_wipe::Wipe;
use hkdf::Hkdf;
use scrypt::{ScryptBlock, ScryptCost};
use sha2_hmac::{
    HashFunction, Hmac, SHA256_IV, SHA512_IV, Sha256, Sha512, hmac, sha256_compress,
    sha512_compress,
};

use crate::{Library, Place, SECRET, key_octets, mix_octets, pieces_of, put_key};

const SALT: &[u8] = b"residue salt";
const INFO: &[u8] = b"residue info";
const IPAD: u8 = 0x36;
const OPAD: u8 = 0x5c;
const DERIVED_OCTETS: usize = 40;
const TAIL_KEPT_OCTETS: usize = 8;
const WIDE_ITERATIONS: u32 = 3;
const ITERATIONS: u32 = 2;
const COST: ScryptCost = ScryptCost {
    log_n: 1,
    r: 1,
    p: 1,
};

pub(crate) const LIBRARIES: [Library; 12] = [
    Library {
        name: "sha256_frames",
        place: Place::Frames,
        pieces: Vec::new,
        wiped: digest::<false, false>,
        kept: Some(digest::<false, true>),
        unreached: 0,
    },
    Library {
        name: "sha512_frames",
        place: Place::Frames,
        pieces: Vec::new,
        wiped: digest::<true, false>,
        kept: Some(digest::<true, true>),
        unreached: 0,
    },
    Library {
        name: "hmac_sha256_frames",
        place: Place::Frames,
        pieces: Vec::new,
        wiped: tag::<Sha256, false>,
        kept: Some(tag::<Sha256, true>),
        unreached: 0,
    },
    Library {
        name: "hmac_sha512_frames",
        place: Place::Frames,
        pieces: Vec::new,
        wiped: tag::<Sha512, false>,
        kept: Some(tag::<Sha512, true>),
        unreached: 0,
    },
    Library {
        name: "hmac_sha256",
        place: Place::Heap,
        pieces: hmac_pieces::<false>,
        wiped: keyed::<Sha256>,
        kept: Some(keyed_kept::<Sha256>),
        unreached: 0,
    },
    Library {
        name: "hmac_sha512",
        place: Place::Heap,
        pieces: hmac_pieces::<true>,
        wiped: keyed::<Sha512>,
        kept: Some(keyed_kept::<Sha512>),
        unreached: 0,
    },
    Library {
        name: "hkdf_sha256_key",
        place: Place::Stack,
        pieces: hkdf_key_pieces,
        wiped: hkdf_key,
        kept: None,
        unreached: 0,
    },
    Library {
        name: "hkdf_sha256_expand",
        place: Place::Stack,
        pieces: hkdf_expand_pieces,
        wiped: hkdf_expand,
        kept: None,
        unreached: 0,
    },
    Library {
        name: "hmac_sha256_tail",
        place: Place::Stack,
        pieces: tail_pieces,
        wiped: tail_tag,
        kept: None,
        unreached: 0,
    },
    Library {
        name: "pbkdf2_sha512",
        place: Place::Stack,
        pieces: pbkdf2_wide_pieces,
        wiped: pbkdf2_wide,
        kept: None,
        unreached: 0,
    },
    Library {
        name: "pbkdf2_sha256",
        place: Place::Stack,
        pieces: pbkdf2_pieces,
        wiped: pbkdf2,
        kept: None,
        unreached: 0,
    },
    Library {
        name: "scrypt",
        place: Place::Stack,
        pieces: scrypt_pieces,
        wiped: scrypt,
        kept: None,
        unreached: 0,
    },
];

fn secret_key() -> [u8; 64] {
    key_octets::<64>(&[SECRET; 8])
}

fn keyed_state<const WIDE: bool>(pad: u8) -> Vec<u8> {
    let key = secret_key();
    if WIDE {
        let mut block = [pad; 128];
        block.iter_mut().zip(key).for_each(|(octet, k)| *octet ^= k);
        let mut state = SHA512_IV;
        sha512_compress(&mut state, &[block]);
        state.iter().flat_map(|word| word.to_ne_bytes()).collect()
    } else {
        let mut block = [pad; 64];
        block.iter_mut().zip(key).for_each(|(octet, k)| *octet ^= k);
        let mut state = SHA256_IV;
        sha256_compress(&mut state, &[block]);
        state.iter().flat_map(|word| word.to_ne_bytes()).collect()
    }
}

fn hmac_pieces<const WIDE: bool>() -> Vec<u64> {
    let mut pieces: Vec<u64> = pieces_of(&keyed_state::<WIDE>(IPAD)).collect();
    pieces.extend(pieces_of(&keyed_state::<WIDE>(OPAD)));
    pieces.extend(pieces_of(&secret_key()[..32]));
    pieces
}

fn keyed_hmac<H: HashFunction>(key: &[u64; 8]) -> Hmac<H> {
    let mut octets = key_octets::<64>(key);
    let mut mac = Hmac::<H>::new(&octets);
    mac.update(&octets[..32]);
    octets.wipe();
    mac
}

#[inline(never)]
fn keyed<H: HashFunction>(key: &[u64; 8]) -> u64 {
    let mac = Box::new(keyed_hmac::<H>(key));
    black_box(&mac);
    0
}

#[inline(never)]
fn keyed_kept<H: HashFunction>(key: &[u64; 8]) -> u64 {
    let mac = Box::new(ManuallyDrop::new(keyed_hmac::<H>(key)));
    black_box(&mac);
    0
}

fn hkdf_key_pieces() -> Vec<u64> {
    pieces_of(&hmac::<Sha256>(SALT, &secret_key()[..32])).collect()
}

#[inline(never)]
fn hkdf_key(key: &[u64; 8]) -> u64 {
    let mut ikm = key_octets::<32>(key);
    let new: fn(Option<&[u8]>, &[u8]) -> Hkdf<Sha256> = black_box(Hkdf::new);
    let hkdf = ManuallyDrop::new(new(Some(SALT), &ikm));
    ikm.wipe();
    black_box(&hkdf);
    0
}

fn hkdf_expand_pieces() -> Vec<u64> {
    let key = secret_key();
    let mut longer = [0; 64];
    Hkdf::<Sha256>::new(Some(SALT), &key[..32])
        .expand(INFO, &mut longer)
        .unwrap_or_default();
    pieces_of(&longer[DERIVED_OCTETS..]).collect()
}

#[inline(never)]
fn hkdf_expand(key: &[u64; 8]) -> u64 {
    let mut ikm = key_octets::<32>(key);
    let hkdf = Hkdf::<Sha256>::new(Some(SALT), &ikm);
    ikm.wipe();
    let mut okm = [0; DERIVED_OCTETS];
    hkdf.expand(INFO, &mut okm).unwrap_or_default();
    let sum = mix_octets(&okm);
    okm.wipe();
    sum
}

fn tail_pieces() -> Vec<u64> {
    let key = secret_key();
    let mut mac = Hmac::<Sha256>::new(SALT);
    mac.update(&key[..32]);
    pieces_of(&mac.finalize()[TAIL_KEPT_OCTETS..]).collect()
}

#[inline(never)]
fn tail_tag(key: &[u64; 8]) -> u64 {
    let mut message = key_octets::<32>(key);
    let mut mac = Hmac::<Sha256>::new(SALT);
    mac.update(&message);
    message.wipe();
    let mut tag = mac.finalize();
    let sum = mix_octets(&tag[..TAIL_KEPT_OCTETS]);
    tag.wipe();
    sum
}

fn pbkdf2_wide_pieces() -> Vec<u64> {
    let key = secret_key();
    let mut longer = [0; 128];
    pbkdf2::pbkdf2::<Sha512>(&key[..32], SALT, WIDE_ITERATIONS, &mut longer).unwrap_or_default();
    pieces_of(&longer[DERIVED_OCTETS..]).collect()
}

#[inline(never)]
fn pbkdf2_wide(key: &[u64; 8]) -> u64 {
    let mut password = key_octets::<32>(key);
    let mut derived = [0; DERIVED_OCTETS];
    pbkdf2::pbkdf2::<Sha512>(&password, SALT, WIDE_ITERATIONS, &mut derived).unwrap_or_default();
    password.wipe();
    let sum = mix_octets(&derived);
    derived.wipe();
    sum
}

fn pbkdf2_pieces() -> Vec<u64> {
    let key = secret_key();
    let mut longer = [0; 64];
    pbkdf2::pbkdf2::<Sha256>(&key[..32], SALT, ITERATIONS, &mut longer).unwrap_or_default();
    let mut salted = SALT.to_vec();
    salted.extend(2_u32.to_be_bytes());
    let first = hmac::<Sha256>(&key[..32], &salted);
    let mut pieces: Vec<u64> = pieces_of(&longer[DERIVED_OCTETS..]).collect();
    pieces.extend(pieces_of(&hmac::<Sha256>(&key[..32], &first)));
    pieces
}

#[inline(never)]
fn pbkdf2(key: &[u64; 8]) -> u64 {
    let mut password = key_octets::<32>(key);
    let mut derived = [0; DERIVED_OCTETS];
    pbkdf2::pbkdf2::<Sha256>(&password, SALT, ITERATIONS, &mut derived).unwrap_or_default();
    password.wipe();
    let sum = mix_octets(&derived);
    derived.wipe();
    sum
}

fn scrypt_pieces() -> Vec<u64> {
    let key = secret_key();
    let mut expanded = [0; 128];
    pbkdf2::pbkdf2::<Sha256>(&key[..32], SALT, 1, &mut expanded).unwrap_or_default();
    pieces_of(&expanded[64..]).collect()
}

#[inline(never)]
fn scrypt(key: &[u64; 8]) -> u64 {
    let mut password = key_octets::<32>(key);
    let blocks = COST.scratch_blocks().unwrap_or_default();
    let mut scratch = vec![ScryptBlock::default(); blocks];
    let mut derived = [0; 32];
    scrypt::scrypt(&password, SALT, COST, &mut scratch, &mut derived).unwrap_or_default();
    password.wipe();
    let sum = mix_octets(&derived);
    derived.wipe();
    sum
}

#[inline(never)]
fn digest<const WIDE: bool, const KEEP: bool>(key: &[u64; 8]) -> u64 {
    let mut input = [0; 64];
    put_key(key, &mut input);
    if WIDE {
        let mut out = sha2_hmac::sha512(&input);
        if KEEP {
            black_box(&out);
        } else {
            out.wipe();
        }
    } else {
        let mut out = sha2_hmac::sha256(&input);
        if KEEP {
            black_box(&out);
        } else {
            out.wipe();
        }
    }
    input.wipe();
    0
}

#[inline(never)]
fn tag<H: HashFunction, const KEEP: bool>(key: &[u64; 8]) -> u64 {
    let mut input = [0; 64];
    put_key(key, &mut input);
    let mut out = hmac::<H>(&input, &input[..32]);
    if KEEP {
        black_box(&out);
    } else {
        out.as_mut().wipe();
    }
    input.wipe();
    0
}
