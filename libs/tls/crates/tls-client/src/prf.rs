use ct_wipe::Wipe;

use crate::codec::copy_prefix;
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
            copy_prefix(&mut padded, digest.get(..n).unwrap_or(&digest));
            digest.wipe();
        } else {
            copy_prefix(&mut padded, key);
        }
        let mut pad = [0u8; MAX_HASH_BLOCK];
        let inner = keyed(p, alg, &padded, &mut pad, 0x36);
        let outer = keyed(p, alg, &padded, &mut pad, 0x5c);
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

fn keyed<P: Provider>(
    p: &P,
    alg: HashAlg,
    padded: &[u8; MAX_HASH_BLOCK],
    pad: &mut [u8; MAX_HASH_BLOCK],
    xor: u8,
) -> P::Hash {
    let mut i = 0;
    // Bound: one pass per octet of the padded key.
    while i < MAX_HASH_BLOCK {
        if let (Some(o), Some(b)) = (pad.get_mut(i), padded.get(i)) {
            *o = *b ^ xor;
        }
        i += 1;
    }
    let mut state = p.hash(alg);
    let (head, _) = pad.split_at(block_len(alg));
    state.update(head);
    state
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
    let (seed_part, _) = seed_part.split_at_mut(seed.len());
    seed_part.copy_from_slice(seed);
    let ls = label_seed.get(..label.len() + seed.len()).ok_or(PrfError)?;
    let len = alg.len();
    if len > MAX_HASH_LEN {
        return Err(PrfError);
    }
    let hmac = Hmac::new(p, alg, secret);
    let mut a = [0u8; MAX_HASH_LEN];
    hmac.sign([ls, &[]], &mut a);
    let mut block = [0u8; MAX_HASH_LEN];
    let blocks = out.len().div_ceil(len);
    assert!(blocks <= MAX_PRF_BLOCKS, "the output fits MAX_PRF_OUTPUT");
    let mut done = 0;
    // Bound: at most MAX_PRF_BLOCKS passes, one per block of the output.
    while done < out.len() {
        if done > 0 {
            let mut next = [0u8; MAX_HASH_LEN];
            let (a_i, _) = a.split_at(len);
            hmac.sign([a_i, &[]], &mut next);
            a = next;
        }
        let (a_i, _) = a.split_at(len);
        hmac.sign([a_i, ls], &mut block);
        let take = (out.len() - done).min(len);
        let (_, rest) = out.split_at_mut(done);
        let (chunk, _) = rest.split_at_mut(take);
        let (from, _) = block.split_at(take);
        chunk.copy_from_slice(from);
        done += take;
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
