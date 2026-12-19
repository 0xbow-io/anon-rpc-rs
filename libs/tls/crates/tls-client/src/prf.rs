use ct_wipe::Wipe;

use crate::provider::Provider;
use crate::suite::{HashAlg, MAX_HASH_LEN};

pub const MASTER_SECRET_LEN: usize = 48;
pub const VERIFY_DATA_LEN: usize = 12;
pub const RANDOM_LEN: usize = 32;
pub const MAX_LABEL: usize = 22;
pub const MAX_SEED: usize = 2 * RANDOM_LEN;
pub const MAX_PRF_OUTPUT: usize = 2 * 32 + 2 * 12;
pub const MAX_PRF_BLOCKS: usize = MAX_PRF_OUTPUT.div_ceil(32);

pub const EXTENDED_MASTER_SECRET: &[u8] = b"extended master secret";
pub const KEY_EXPANSION: &[u8] = b"key expansion";
pub const CLIENT_FINISHED: &[u8] = b"client finished";
pub const SERVER_FINISHED: &[u8] = b"server finished";

const _: () = assert!(EXTENDED_MASTER_SECRET.len() <= MAX_LABEL);
const _: () = assert!(MAX_SEED >= MAX_HASH_LEN);
const _: () = assert!(MAX_PRF_OUTPUT >= MASTER_SECRET_LEN);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PrfError;

pub fn prf<P: Provider>(
    p: &P,
    alg: HashAlg,
    secret: &[u8],
    label: &[u8],
    seed: &[u8],
    out: &mut [u8],
) -> Result<(), PrfError> {
    if label.len() > MAX_LABEL || seed.len() > MAX_SEED || out.len() > MAX_PRF_OUTPUT {
        return Err(PrfError);
    }
    let mut label_seed = [0u8; MAX_LABEL + MAX_SEED];
    let (label_part, seed_part) = label_seed.split_at_mut(label.len());
    label_part.copy_from_slice(label);
    seed_part.iter_mut().zip(seed).for_each(|(d, b)| *d = *b);
    let ls = label_seed.get(..label.len() + seed.len()).ok_or(PrfError)?;
    let len = alg.len();
    let mut a = [0u8; MAX_HASH_LEN];
    p.hmac(alg, secret, [ls, &[], &[]], &mut a);
    let mut block = [0u8; MAX_HASH_LEN];
    for (blocks, chunk) in out.chunks_mut(len).enumerate() {
        assert!(blocks < MAX_PRF_BLOCKS, "the output fits MAX_PRF_OUTPUT");
        let a_i = a.get(..len).ok_or(PrfError)?;
        p.hmac(alg, secret, [a_i, ls, &[]], &mut block);
        chunk.copy_from_slice(block.get(..chunk.len()).ok_or(PrfError)?);
        let mut next = [0u8; MAX_HASH_LEN];
        p.hmac(alg, secret, [a_i, &[], &[]], &mut next);
        a = next;
    }
    a.wipe();
    block.wipe();
    label_seed.wipe();
    Ok(())
}

pub fn extended_master_secret<P: Provider>(
    p: &P,
    alg: HashAlg,
    pre_master_secret: &[u8],
    session_hash: &[u8],
) -> [u8; MASTER_SECRET_LEN] {
    assert!(
        session_hash.len() == alg.len(),
        "the session hash is one hash"
    );
    let mut out = [0u8; MASTER_SECRET_LEN];
    let derived = prf(
        p,
        alg,
        pre_master_secret,
        EXTENDED_MASTER_SECRET,
        session_hash,
        &mut out,
    );
    assert!(
        derived.is_ok(),
        "the label, seed and output are within bounds"
    );
    out
}

pub fn key_block<P: Provider>(
    p: &P,
    alg: HashAlg,
    master_secret: &[u8; MASTER_SECRET_LEN],
    server_random: &[u8; RANDOM_LEN],
    client_random: &[u8; RANDOM_LEN],
    out: &mut [u8],
) -> Result<(), PrfError> {
    let mut seed = [0u8; 2 * RANDOM_LEN];
    let (s, c) = seed.split_at_mut(RANDOM_LEN);
    s.copy_from_slice(server_random);
    c.copy_from_slice(client_random);
    prf(p, alg, master_secret, KEY_EXPANSION, &seed, out)
}

pub fn verify_data<P: Provider>(
    p: &P,
    alg: HashAlg,
    master_secret: &[u8; MASTER_SECRET_LEN],
    label: &[u8],
    handshake_hash: &[u8],
) -> [u8; VERIFY_DATA_LEN] {
    assert!(
        handshake_hash.len() == alg.len(),
        "the handshake hash is one hash"
    );
    let mut out = [0u8; VERIFY_DATA_LEN];
    let derived = prf(p, alg, master_secret, label, handshake_hash, &mut out);
    assert!(
        derived.is_ok(),
        "the label, seed and output are within bounds"
    );
    out
}
