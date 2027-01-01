use blake3 as ours;
use hkdf::SimpleHkdf;
use hmac::{KeyInit, Mac, SimpleHmac};

use crate::{Counts, Input, same};

const HASH: usize = 0;
const KEYED_HASH: usize = 1;
const DERIVE_KEY: usize = 2;
const HASHER_SPLITS: usize = 3;
const KEYED_HASHER_SPLITS: usize = 4;
const DERIVE_HASHER_SPLITS: usize = 5;
const XOF_SEEK: usize = 6;
const HASH_XOF: usize = 7;
const HMAC: usize = 8;
const HMAC_INCREMENTAL: usize = 9;
const HKDF: usize = 10;

pub(crate) fn run(input: &Input, counts: &mut Counts) {
    let m = &input.message;
    same(
        counts,
        HASH,
        input,
        &ours::hash(m),
        official_blake3::hash(m).as_bytes(),
    );
    same(
        counts,
        KEYED_HASH,
        input,
        &ours::keyed_hash(&input.key, m),
        official_blake3::keyed_hash(&input.key, m).as_bytes(),
    );
    same(
        counts,
        DERIVE_KEY,
        input,
        &ours::derive_key(&input.context, m),
        &official_blake3::derive_key(&input.context, m),
    );
    splits(input, counts);
    xof(input, counts);
    mac(input, counts);
}

fn splits(input: &Input, counts: &mut Counts) {
    let modes: [(usize, ours::Hasher, official_blake3::Hasher); 3] = [
        (
            HASHER_SPLITS,
            ours::Hasher::new(),
            official_blake3::Hasher::new(),
        ),
        (
            KEYED_HASHER_SPLITS,
            ours::Hasher::new_keyed(&input.key),
            official_blake3::Hasher::new_keyed(&input.key),
        ),
        (
            DERIVE_HASHER_SPLITS,
            ours::Hasher::new_derive_key(&input.context),
            official_blake3::Hasher::new_derive_key(&input.context),
        ),
    ];
    for (check, mut mine, mut theirs) in modes {
        for piece in input.pieces() {
            mine.update(piece);
        }
        theirs.update(&input.message);
        same(
            counts,
            check,
            input,
            &mine.finalize(),
            theirs.finalize().as_bytes(),
        );
    }
}

fn xof(input: &Input, counts: &mut Counts) {
    let mut hasher = ours::Hasher::new_keyed(&input.key);
    let mut oracle = official_blake3::Hasher::new_keyed(&input.key);
    for piece in input.pieces() {
        hasher.update(piece);
    }
    oracle.update(&input.message);
    let mut reader = hasher.finalize_xof();
    reader.set_position(input.xof_offset);
    let mut mine = vec![0u8; input.xof_len];
    let [a, b, _] = input.splits;
    let first = a.min(mine.len());
    let second = b.clamp(first, mine.len());
    for range in [0..first, first..second, second..mine.len()] {
        assert!(
            reader.fill(&mut mine[range]).is_ok(),
            "the offset leaves room"
        );
    }
    let mut oracle_reader = oracle.finalize_xof();
    oracle_reader.set_position(input.xof_offset);
    let mut theirs = vec![0u8; input.xof_len];
    oracle_reader.fill(&mut theirs);
    same(counts, XOF_SEEK, input, &mine, &theirs);

    let mut mine = vec![0u8; input.xof_len];
    ours::hash_xof(&input.message, &mut mine);
    let mut theirs = vec![0u8; input.xof_len];
    official_blake3::Hasher::new()
        .update(&input.message)
        .finalize_xof()
        .fill(&mut theirs);
    same(counts, HASH_XOF, input, &mine, &theirs);
}

pub(crate) fn oracle_hmac(key: &[u8], message: &[u8]) -> Vec<u8> {
    let mut mac = SimpleHmac::<official_blake3::Hasher>::new_from_slice(key)
        .unwrap_or_else(|_| unreachable!("HMAC takes a key of any length"));
    mac.update(message);
    mac.finalize().into_bytes().to_vec()
}

pub(crate) fn oracle_hkdf(input: &Input, info: &[u8]) -> Vec<u8> {
    let hkdf = SimpleHkdf::<official_blake3::Hasher>::new(input.salt.as_deref(), &input.message);
    let mut okm = vec![0u8; input.okm_len];
    hkdf.expand(info, &mut okm)
        .unwrap_or_else(|_| unreachable!("the length is at most 255 outputs"));
    okm
}

fn mac(input: &Input, counts: &mut Counts) {
    let m = &input.message;
    let oracle = oracle_hmac(&input.mac_key, m);
    same(counts, HMAC, input, &ours::hmac(&input.mac_key, m), &oracle);
    assert!(
        ours::hmac_verify(&input.mac_key, m, &oracle).is_ok(),
        "the oracle's tag verifies"
    );
    let mut mac = ours::Hmac::new(&input.mac_key);
    for piece in input.pieces() {
        mac.update(piece);
    }
    let tag = mac.clone().finalize();
    same(counts, HMAC_INCREMENTAL, input, &tag, &oracle);
    let mut forged = oracle.clone();
    let flip = usize::from(input.key[0]) % forged.len();
    forged[flip] ^= 1 << (input.key[1] % 8);
    assert!(
        mac.verify(&forged).is_err(),
        "a flipped bit fails verification"
    );

    let mut okm = vec![0u8; input.okm_len];
    let prk = ours::hkdf_extract(input.salt.as_deref(), m);
    let (oracle_prk, _) = SimpleHkdf::<official_blake3::Hasher>::extract(input.salt.as_deref(), m);
    same(counts, HKDF, input, prk.as_bytes(), &oracle_prk);
    let halves = input.info.split_at(input.info.len() / 2);
    assert!(
        prk.expand_parts(&[halves.0, halves.1], &mut okm).is_ok(),
        "the length is at most 255 outputs"
    );
    same(counts, HKDF, input, &okm, &oracle_hkdf(input, &input.info));
}
