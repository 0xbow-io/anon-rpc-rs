use blake2 as ours2;
use blake3 as ours;

use crate::blake2_checks::oracle;
use crate::blake3_checks::{oracle_hkdf, oracle_hmac};
use crate::{CANARIES, Counts, Input};

const UPDATE_DROPS_A_BYTE: usize = 0;
const KEYED_AS_UNKEYED: usize = 1;
const XOF_OFF_BY_ONE: usize = 2;
const CONTEXT_EXTENDED: usize = 3;
const HMAC_KEY_HASHED_TWICE: usize = 4;
const HKDF_INFO_DROPPED: usize = 5;
const BLAKE2B_KEY_IGNORED: usize = 6;
const BLAKE2B_TRUNCATED: usize = 7;

const COLLISION_FREE_BYTES: usize = 8;

fn canary(counts: &mut Counts, index: usize, armed: bool, planted: &[u8], oracle: &[u8]) {
    if !armed {
        return;
    }
    counts.armed[index] += 1;
    if planted != oracle {
        counts.fired[index] += 1;
    }
    assert_eq!(
        counts.armed[index], counts.fired[index],
        "canary {} was armed and the comparison passed its bug",
        CANARIES[index]
    );
}

pub(crate) fn run(input: &Input, counts: &mut Counts) {
    let m = &input.message;
    let [split, _, _] = input.splits;
    let mut dropped = ours::Hasher::new();
    dropped.update(&m[..split]);
    dropped.update(m.get(split + 1..).unwrap_or_default());
    canary(
        counts,
        UPDATE_DROPS_A_BYTE,
        split < m.len(),
        &dropped.finalize(),
        official_blake3::hash(m).as_bytes(),
    );
    canary(
        counts,
        KEYED_AS_UNKEYED,
        true,
        &ours::hash(m),
        official_blake3::keyed_hash(&input.key, m).as_bytes(),
    );
    xof_canary(input, counts);
    let extended = format!("{}!", input.context);
    canary(
        counts,
        CONTEXT_EXTENDED,
        true,
        &ours::derive_key(&extended, m),
        &official_blake3::derive_key(&input.context, m),
    );
    let short_key = input.mac_key.len() <= ours::BLOCK_LEN;
    canary(
        counts,
        HMAC_KEY_HASHED_TWICE,
        short_key,
        &ours::hmac(&ours::hash(&input.mac_key), m),
        &oracle_hmac(&input.mac_key, m),
    );
    hkdf_canary(input, counts);
    blake2_canaries(input, counts);
}

fn xof_canary(input: &Input, counts: &mut Counts) {
    let mut reader = ours::Hasher::new().update(&input.message).finalize_xof();
    reader.set_position(input.xof_offset + 1);
    let mut planted = vec![0u8; input.xof_len];
    assert!(reader.fill(&mut planted).is_ok(), "the offset leaves room");
    let mut oracle = official_blake3::Hasher::new()
        .update(&input.message)
        .finalize_xof();
    oracle.set_position(input.xof_offset);
    let mut theirs = vec![0u8; input.xof_len];
    oracle.fill(&mut theirs);
    canary(
        counts,
        XOF_OFF_BY_ONE,
        input.xof_len >= COLLISION_FREE_BYTES,
        &planted,
        &theirs,
    );
}

fn hkdf_canary(input: &Input, counts: &mut Counts) {
    let mut planted = vec![0u8; input.okm_len];
    let prk = ours::hkdf_extract(input.salt.as_deref(), &input.message);
    assert!(prk.expand(&[], &mut planted).is_ok(), "a valid length");
    canary(
        counts,
        HKDF_INFO_DROPPED,
        !input.info.is_empty() && input.okm_len >= COLLISION_FREE_BYTES,
        &planted,
        &oracle_hkdf(input, &input.info),
    );
}

fn blake2_canaries(input: &Input, counts: &mut Counts) {
    let m = &input.message;
    let n = input.out_len;
    let mut planted = vec![0u8; n];
    assert!(
        ours2::blake2b(&mut planted, &[], m).is_ok(),
        "valid parameters"
    );
    canary(
        counts,
        BLAKE2B_KEY_IGNORED,
        !input.b2_key.is_empty() && n >= COLLISION_FREE_BYTES,
        &planted,
        &oracle(&input.b2_key, n, m),
    );
    let long = ours2::blake2b_512(m);
    canary(
        counts,
        BLAKE2B_TRUNCATED,
        (COLLISION_FREE_BYTES..64).contains(&n),
        &long[..n],
        &oracle(&[], n, m),
    );
}
