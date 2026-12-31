use blake2 as ours;
use official_blake2::Digest;
use official_blake2::digest::consts::U32;
use official_blake2::digest::{KeyInit, Mac};

use crate::{Counts, Input, same};

const RFC: usize = 11;
const VAR: usize = 12;
const MAC: usize = 13;
const MAC_256: usize = 14;
const SPLITS: usize = 15;

pub(crate) fn oracle(key: &[u8], out_len: usize, message: &[u8]) -> Vec<u8> {
    blake2b_simd::Params::new()
        .hash_length(out_len)
        .key(key)
        .hash(message)
        .as_bytes()
        .to_vec()
}

pub(crate) fn run(input: &Input, counts: &mut Counts) {
    let m = &input.message;
    let n = input.out_len;
    let key = &input.b2_key;
    let expected = oracle(key, n, m);

    let mut mine = vec![0u8; n];
    assert!(ours::blake2b(&mut mine, key, m).is_ok(), "valid parameters");
    same(counts, RFC, input, &mine, &expected);

    same(
        counts,
        VAR,
        input,
        &ours::blake2b_512(m),
        &official_blake2::Blake2b512::digest(m),
    );
    let mut mine = vec![0u8; n];
    assert!(ours::blake2b(&mut mine, &[], m).is_ok(), "valid parameters");
    same(counts, VAR, input, &mine, &oracle(&[], n, m));

    if !key.is_empty() {
        let mut mac = <official_blake2::Blake2bMac<U32> as KeyInit>::new_from_slice(key)
            .unwrap_or_else(|_| unreachable!("1 to 64 bytes"));
        Mac::update(&mut mac, m);
        let theirs = mac.finalize().into_bytes();
        let mut mine = [0u8; 32];
        assert!(ours::blake2b(&mut mine, key, m).is_ok(), "valid parameters");
        same(counts, MAC, input, &mine, &theirs);
    }

    let mut lioness_key = [0u8; 64];
    lioness_key[..32].copy_from_slice(&input.key);
    lioness_key[32..].copy_from_slice(&input.key);
    lioness_key[63] ^= input.key[0];
    let mut mac = <official_blake2::Blake2bMac<U32> as KeyInit>::new_from_slice(&lioness_key)
        .unwrap_or_else(|_| unreachable!("64 bytes"));
    Mac::update(&mut mac, m);
    same(
        counts,
        MAC_256,
        input,
        &ours::blake2b_mac_256(&lioness_key, m),
        &mac.finalize().into_bytes(),
    );

    let mut hasher = ours::Blake2b::new_keyed(key, n).unwrap_or_else(|_| unreachable!("valid"));
    for piece in input.pieces() {
        hasher.update(piece);
    }
    let mut mine = vec![0u8; n];
    assert!(
        hasher.finalize_into(&mut mine).is_ok(),
        "the buffer has the output's length"
    );
    same(counts, SPLITS, input, &mine, &expected);
}
