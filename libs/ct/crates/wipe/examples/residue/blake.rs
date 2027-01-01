use core::hint::black_box;

use ct_wipe::Wipe;

use crate::{Library, Place};

const BLOCK: usize = 64;
const SHORT: usize = 200;
const TWO_CHUNKS: usize = 2_000;
const TREE: usize = 7_000;
const LONG: usize = 24_000;
const INPUT_FRAMES: usize = 1024;

type Run = fn(&[u8]) -> [u8; 32];

const fn frames(name: &'static str, cases: [fn(&[u64; 8]) -> u64; 2]) -> Library {
    Library {
        name,
        place: Place::Frames,
        pieces: Vec::new,
        wiped: cases[0],
        kept: Some(cases[1]),
        unreached: 0,
    }
}

macro_rules! libraries {
    ($($name:literal: $run:ident over $octets:ident),* $(,)?) => {
        [$(frames($name, [
            |key| case::<$octets, false>($run, key),
            |key| case::<$octets, true>($run, key),
        ])),*]
    };
}

pub(crate) const LIBRARIES: [Library; 18] = libraries![
    "blake3_block": hash over BLOCK,
    "blake3_short": hash over SHORT,
    "blake3_two_chunks": hash over TWO_CHUNKS,
    "blake3_tree": hash over TREE,
    "blake3_long": hash over LONG,
    "blake3_derive": derive over BLOCK,
    "blake3_xof_short": xof over SHORT,
    "blake3_xof_tree": xof over TREE,
    "blake3_xof_long": xof over LONG,
    "blake3_hasher_short": hasher over SHORT,
    "blake3_hasher_long": hasher over LONG,
    "hmac_blake3_short": hmac over SHORT,
    "hmac_blake3_long": hmac over LONG,
    "hmac_blake3_stream_short": hmac_stream over SHORT,
    "hmac_blake3_stream_long": hmac_stream over LONG,
    "hkdf_blake3": hkdf over BLOCK,
    "blake2b_mac": blake2b_mac over TWO_CHUNKS,
    "blake2b_hasher": blake2b_hasher over TWO_CHUNKS,
];

#[inline(never)]
fn input_of(key: &[u64; 8], octets: usize) -> Vec<u8> {
    let words = key.iter().cycle().take(octets / 8);
    words.flat_map(|word| word.to_ne_bytes()).collect()
}

#[inline(never)]
fn case<const OCTETS: usize, const KEEP: bool>(run: Run, key: &[u64; 8]) -> u64 {
    let mut input = input_of(key, OCTETS);
    ct_wipe::wipe_stack::<INPUT_FRAMES>();
    let mut out = black_box(run)(&input);
    if KEEP {
        black_box(&out);
    } else {
        out.wipe();
    }
    input.wipe();
    0
}

#[inline(never)]
fn taken(from: &mut [u8; 32]) -> [u8; 32] {
    let out = *black_box(&*from);
    from.wipe();
    out
}

fn hash(input: &[u8]) -> [u8; 32] {
    blake3::hash(input)
}

fn derive(input: &[u8]) -> [u8; 32] {
    blake3::derive_key("residue context", input)
}

fn xof(input: &[u8]) -> [u8; 32] {
    let mut wide = [0; 700];
    blake3::hash_xof(input, &mut wide);
    let out = taken(wide.first_chunk_mut().expect("32 octets"));
    wide.wipe();
    out
}

fn hasher(input: &[u8]) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(&input[..50]).update(&input[50..]);
    hasher.finalize()
}

fn hmac(input: &[u8]) -> [u8; 32] {
    blake3::hmac(&input[..100], input)
}

fn hmac_stream(input: &[u8]) -> [u8; 32] {
    let mut mac = blake3::Hmac::new(&input[..32]);
    mac.update(input);
    mac.finalize()
}

fn hkdf(input: &[u8]) -> [u8; 32] {
    let mut okm = [0; 32];
    blake3::hkdf(None, input, b"info", &mut okm).unwrap_or_default();
    taken(&mut okm)
}

fn blake2b_mac(input: &[u8]) -> [u8; 32] {
    let (key, rest) = input.split_first_chunk().expect("64 octets");
    blake2::blake2b_mac_256(key, rest)
}

fn blake2b_hasher(input: &[u8]) -> [u8; 32] {
    let mut out = [0; 32];
    let mut hasher = blake2::Blake2b::new(32).expect("32 octets");
    hasher.update(input);
    hasher.finalize_into(&mut out).expect("32 octets");
    taken(&mut out)
}
