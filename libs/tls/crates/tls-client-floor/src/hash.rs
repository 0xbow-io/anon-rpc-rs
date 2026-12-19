use sha2_hmac::{HashFunction, Hmac, Sha256, Sha384};
use tls_client::provider::TranscriptHash;
use tls_client::suite::{HashAlg, MAX_HASH_LEN};

#[derive(Clone)]
pub enum Hash {
    Sha256(Sha256),
    Sha384(Sha384),
}

impl Hash {
    pub(crate) fn new(alg: HashAlg) -> Self {
        match alg {
            HashAlg::Sha256 => Self::Sha256(Sha256::new()),
            HashAlg::Sha384 => Self::Sha384(Sha384::new()),
        }
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `put_spec` proves every index in range"
)]
fn put(digest: &[u8], out: &mut [u8; MAX_HASH_LEN]) -> usize {
    out[..digest.len()].copy_from_slice(digest);
    digest.len()
}

impl TranscriptHash for Hash {
    fn update(&mut self, data: &[u8]) {
        match self {
            Self::Sha256(h) => h.update(data),
            Self::Sha384(h) => h.update(data),
        }
    }

    fn current(&self, out: &mut [u8; MAX_HASH_LEN]) -> usize {
        match self {
            Self::Sha256(h) => put(h.clone().finalize().as_ref(), out),
            Self::Sha384(h) => put(h.clone().finalize().as_ref(), out),
        }
    }
}

fn mac<H: HashFunction>(key: &[u8], parts: [&[u8]; 3], out: &mut [u8; MAX_HASH_LEN]) {
    let mut m = Hmac::<H>::new(key);
    m.update(parts[0]);
    m.update(parts[1]);
    m.update(parts[2]);
    put(m.finalize().as_ref(), out);
}

pub(crate) fn hmac(alg: HashAlg, key: &[u8], parts: [&[u8]; 3], out: &mut [u8; MAX_HASH_LEN]) {
    match alg {
        HashAlg::Sha256 => mac::<Sha256>(key, parts, out),
        HashAlg::Sha384 => mac::<Sha384>(key, parts, out),
    }
}
