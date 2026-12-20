use ct_wipe::Wipe;

use crate::provider::{Provider, TranscriptHash};
use crate::suite::{HashAlg, MAX_HASH_LEN};

pub const MASTER_SECRET_LEN: usize = 48;
pub const VERIFY_DATA_LEN: usize = 12;
pub const RANDOM_LEN: usize = 32;
pub const MAX_LABEL: usize = 22;
pub const MAX_SEED: usize = 2 * RANDOM_LEN;
pub const MAX_PRF_OUTPUT: usize = 2 * 32 + 2 * 12;
pub(crate) const MAX_PRF_BLOCKS: usize = MAX_PRF_OUTPUT.div_ceil(32);
pub(crate) const MAX_HASH_BLOCK: usize = 128;

pub const EXTENDED_MASTER_SECRET: &[u8] = b"extended master secret";
pub(crate) const KEY_EXPANSION: &[u8] = b"key expansion";
pub const CLIENT_FINISHED: &[u8] = b"client finished";
pub const SERVER_FINISHED: &[u8] = b"server finished";

const _: () = assert!(EXTENDED_MASTER_SECRET.len() <= MAX_LABEL);
const _: () = assert!(MAX_SEED >= MAX_HASH_LEN);
const _: () = assert!(MAX_PRF_OUTPUT >= MASTER_SECRET_LEN);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PrfError;

const fn block_len(alg: HashAlg) -> usize {
    match alg {
        HashAlg::Sha256 => 64,
        HashAlg::Sha384 => 128,
    }
}

struct Hmac<H> {
    inner: H,
    outer: H,
}

impl<H: TranscriptHash> Hmac<H> {
    fn new<P: Provider<Hash = H>>(p: &P, alg: HashAlg, key: &[u8]) -> Self {
        let block = block_len(alg);
        let mut padded = [0u8; MAX_HASH_BLOCK];
        if key.len() > block {
            let mut long = p.hash(alg);
            long.update(key);
            let mut digest = [0u8; MAX_HASH_LEN];
            let n = long.current(&mut digest);
            padded
                .iter_mut()
                .zip(digest.iter().take(n))
                .for_each(|(o, b)| *o = *b);
            digest.wipe();
        } else {
            padded.iter_mut().zip(key).for_each(|(o, b)| *o = *b);
        }
        let mut pad = [0u8; MAX_HASH_BLOCK];
        let mut keyed = |xor: u8| {
            pad.iter_mut().zip(padded).for_each(|(o, b)| *o = b ^ xor);
            let mut state = p.hash(alg);
            state.update(pad.get(..block).unwrap_or_default());
            state
        };
        let inner = keyed(0x36);
        let outer = keyed(0x5c);
        pad.wipe();
        padded.wipe();
        Self { inner, outer }
    }

    fn sign(&self, parts: [&[u8]; 2], out: &mut [u8; MAX_HASH_LEN]) {
        let mut inner = self.inner.clone();
        inner.update(parts[0]);
        inner.update(parts[1]);
        let mut digest = [0u8; MAX_HASH_LEN];
        let n = inner.current(&mut digest);
        let mut outer = self.outer.clone();
        outer.update(digest.get(..n).unwrap_or_default());
        outer.current(out);
        digest.wipe();
    }
}

pub trait PrfProvider: Provider + Sized {
    fn prf(
        &self,
        alg: HashAlg,
        secret: &[u8],
        label: &[u8],
        seed: &[u8],
        out: &mut [u8],
    ) -> Result<(), PrfError> {
        prf(self, alg, secret, label, seed, out)
    }
}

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
    let hmac = Hmac::new(p, alg, secret);
    let mut a = [0u8; MAX_HASH_LEN];
    hmac.sign([ls, &[]], &mut a);
    let mut block = [0u8; MAX_HASH_LEN];
    let blocks = out.len().div_ceil(len);
    assert!(blocks <= MAX_PRF_BLOCKS, "the output fits MAX_PRF_OUTPUT");
    for (i, chunk) in out.chunks_mut(len).enumerate() {
        let a_i = a.get(..len).ok_or(PrfError)?;
        hmac.sign([a_i, ls], &mut block);
        chunk.copy_from_slice(block.get(..chunk.len()).ok_or(PrfError)?);
        if i + 1 < blocks {
            let mut next = [0u8; MAX_HASH_LEN];
            hmac.sign([a_i, &[]], &mut next);
            a = next;
        }
    }
    a.wipe();
    block.wipe();
    label_seed.wipe();
    Ok(())
}

pub fn extended_master_secret<P: PrfProvider>(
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
    let derived = p.prf(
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

pub fn key_block<P: PrfProvider>(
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
    p.prf(alg, master_secret, KEY_EXPANSION, &seed, out)
}

pub fn verify_data<P: PrfProvider>(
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
    let derived = p.prf(alg, master_secret, label, handshake_hash, &mut out);
    assert!(
        derived.is_ok(),
        "the label, seed and output are within bounds"
    );
    out
}
