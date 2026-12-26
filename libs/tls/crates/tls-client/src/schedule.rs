use ct_choice::CtEq as _;
use ct_wipe::Wipe;

use crate::provider::Provider;
use crate::suite::{CipherSuite, HashAlg, IV_LEN, MAX_HASH_LEN, MAX_KEY_LEN};

pub const MAX_HKDF_BLOCKS: usize = 255;
pub const MAX_HKDF_LABEL: usize = 2 + 1 + 255 + 1 + 255;
const LABEL_PREFIX: &[u8] = b"tls13 ";

#[derive(Clone, PartialEq, Eq)]
pub struct Secret {
    bytes: [u8; MAX_HASH_LEN],
    len: usize,
}

impl Secret {
    pub const fn zero(alg: HashAlg) -> Self {
        Self {
            bytes: [0; MAX_HASH_LEN],
            len: alg.len(),
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `from_slice_spec` proves every index in range"
    )]
    pub fn from_slice(b: &[u8]) -> Self {
        assert!(b.len() <= MAX_HASH_LEN, "a secret is at most one hash long");
        let mut bytes = [0; MAX_HASH_LEN];
        bytes[..b.len()].copy_from_slice(b);
        Self {
            bytes,
            len: b.len(),
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `as_bytes_spec` proves every index in range"
    )]
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

impl Drop for Secret {
    fn drop(&mut self) {
        self.bytes.wipe();
    }
}

impl core::fmt::Debug for Secret {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("Secret(..)")
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LabelError;

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `hkdf_label_spec` proves every index in range"
)]
pub fn hkdf_label(
    length: usize,
    label: &[u8],
    context: &[u8],
    out: &mut [u8; MAX_HKDF_LABEL],
) -> Result<usize, LabelError> {
    if label.is_empty() {
        return Err(LabelError);
    }
    let Ok(length) = u16::try_from(length) else {
        return Err(LabelError);
    };
    let Ok(label_len) = u8::try_from(LABEL_PREFIX.len() + label.len()) else {
        return Err(LabelError);
    };
    let Ok(context_len) = u8::try_from(context.len()) else {
        return Err(LabelError);
    };
    let length = length.to_be_bytes();
    out[0] = length[0];
    out[1] = length[1];
    out[2] = label_len;
    let mut at = 3;
    out[at..at + LABEL_PREFIX.len()].copy_from_slice(LABEL_PREFIX);
    at += LABEL_PREFIX.len();
    out[at..at + label.len()].copy_from_slice(label);
    at += label.len();
    out[at] = context_len;
    at += 1;
    out[at..at + context.len()].copy_from_slice(context);
    Ok(at + context.len())
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `extract_spec` proves every index in range"
)]
pub fn extract<P: Provider>(p: &P, alg: HashAlg, salt: &[u8], ikm: &[u8]) -> Secret {
    let mut out = [0u8; MAX_HASH_LEN];
    p.hmac(alg, salt, [ikm, &[], &[]], &mut out);
    let s = Secret::from_slice(&out[..alg.len()]);
    out.wipe();
    s
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `expand_spec` proves every index in range"
)]
pub fn expand<P: Provider>(p: &P, alg: HashAlg, prk: &[u8], info: &[u8], out: &mut [u8]) {
    let l = alg.len();
    assert!(
        out.len() <= MAX_HKDF_BLOCKS * l,
        "RFC 5869: L <= 255*HashLen"
    );
    let mut t = [0u8; MAX_HASH_LEN];
    let mut t_len = 0;
    let mut done = 0;
    let mut block = 0u8;
    // Bound: at most MAX_HKDF_BLOCKS passes, one per value of the one-octet counter.
    while done < out.len() && block < u8::MAX {
        block += 1;
        let mut next = [0u8; MAX_HASH_LEN];
        p.hmac(alg, prk, [&t[..t_len], info, &[block]], &mut next);
        t = next;
        next.wipe();
        t_len = l;
        let take = if out.len() - done < l {
            out.len() - done
        } else {
            l
        };
        out[done..done + take].copy_from_slice(&t[..take]);
        done += take;
    }
    t.wipe();
    assert!(
        done == out.len(),
        "the block bound covers every allowed length"
    );
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `expand_label_spec` proves every index in range"
)]
pub fn expand_label<P: Provider>(
    p: &P,
    alg: HashAlg,
    secret: &[u8],
    label: &[u8],
    context: &[u8],
    out: &mut [u8],
) -> Result<(), LabelError> {
    let mut info = [0u8; MAX_HKDF_LABEL];
    let n = hkdf_label(out.len(), label, context, &mut info)?;
    if out.len() > MAX_HKDF_BLOCKS * alg.len() {
        return Err(LabelError);
    }
    expand(p, alg, secret, &info[..n], out);
    Ok(())
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `expand_label_secret_spec` proves every index in range"
)]
fn expand_label_secret<P: Provider>(
    p: &P,
    alg: HashAlg,
    secret: &Secret,
    label: &[u8],
    context: &[u8],
) -> Secret {
    let mut out = Secret::zero(alg);
    let len = out.len;
    let expanded = expand_label(
        p,
        alg,
        secret.as_bytes(),
        label,
        context,
        &mut out.bytes[..len],
    );
    assert!(
        expanded.is_ok(),
        "the labels and hash contexts of the schedule have encodings"
    );
    out
}

pub fn derive_secret_from_hash<P: Provider>(
    p: &P,
    alg: HashAlg,
    secret: &Secret,
    label: &[u8],
    transcript_hash: &[u8],
) -> Secret {
    expand_label_secret(p, alg, secret, label, transcript_hash)
}

pub fn empty_hash<P: Provider>(p: &P, alg: HashAlg) -> ([u8; MAX_HASH_LEN], usize) {
    let mut out = [0u8; MAX_HASH_LEN];
    let n = crate::provider::TranscriptHash::current(&p.hash(alg), &mut out);
    (out, n)
}

pub fn early_secret<P: Provider>(p: &P, alg: HashAlg, psk: Option<&[u8]>) -> Secret {
    let zero = Secret::zero(alg);
    match psk {
        Some(k) => extract(p, alg, zero.as_bytes(), k),
        None => extract(p, alg, zero.as_bytes(), zero.as_bytes()),
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `derived_secret_spec` proves every index in range"
)]
pub fn derived_secret<P: Provider>(p: &P, alg: HashAlg, secret: &Secret) -> Secret {
    let (h, n) = empty_hash(p, alg);
    derive_secret_from_hash(p, alg, secret, b"derived", &h[..n])
}

pub fn handshake_secret<P: Provider>(p: &P, alg: HashAlg, early: &Secret, ecdhe: &[u8]) -> Secret {
    let salt = derived_secret(p, alg, early);
    extract(p, alg, salt.as_bytes(), ecdhe)
}

pub fn master_secret<P: Provider>(p: &P, alg: HashAlg, handshake_secret: &Secret) -> Secret {
    let salt = derived_secret(p, alg, handshake_secret);
    let zero = Secret::zero(alg);
    extract(p, alg, salt.as_bytes(), zero.as_bytes())
}

pub fn next_application_traffic_secret<P: Provider>(
    p: &P,
    alg: HashAlg,
    secret: &Secret,
) -> Secret {
    expand_label_secret(p, alg, secret, b"traffic upd", &[])
}

pub struct TrafficKeys {
    pub key: [u8; MAX_KEY_LEN],
    pub key_len: usize,
    pub iv: [u8; IV_LEN],
}

impl Drop for TrafficKeys {
    fn drop(&mut self) {
        self.key.wipe();
        self.iv.wipe();
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `traffic_keys_spec` proves every index in range"
)]
pub fn traffic_keys<P: Provider>(p: &P, cipher_suite: CipherSuite, secret: &Secret) -> TrafficKeys {
    let alg = cipher_suite.hash();
    let key_len = cipher_suite.aead().key_len();
    let mut k = TrafficKeys {
        key: [0; MAX_KEY_LEN],
        key_len,
        iv: [0; IV_LEN],
    };
    let secret = secret.as_bytes();
    let key = expand_label(p, alg, secret, b"key", &[], &mut k.key[..key_len]);
    let iv = expand_label(p, alg, secret, b"iv", &[], &mut k.iv);
    assert!(
        key.is_ok() && iv.is_ok(),
        "the key and iv labels have encodings"
    );
    k
}

pub fn finished_key<P: Provider>(p: &P, alg: HashAlg, base_key: &Secret) -> Secret {
    expand_label_secret(p, alg, base_key, b"finished", &[])
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `verify_data_from_hash_spec` proves every index in range"
)]
pub fn verify_data_from_hash<P: Provider>(
    p: &P,
    alg: HashAlg,
    base_key: &Secret,
    transcript_hash: &[u8],
) -> Secret {
    let fk = finished_key(p, alg, base_key);
    let mut out = [0u8; MAX_HASH_LEN];
    p.hmac(alg, fk.as_bytes(), [transcript_hash, &[], &[]], &mut out);
    let s = Secret::from_slice(&out[..alg.len()]);
    out.wipe();
    s
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `exporter_spec` proves every index in range"
)]
pub fn exporter<P: Provider>(
    p: &P,
    alg: HashAlg,
    secret: &Secret,
    label: &[u8],
    context: &[u8],
    out: &mut [u8],
) -> Result<(), LabelError> {
    let (empty, n) = empty_hash(p, alg);
    let mut s = Secret::zero(alg);
    let len = s.len;
    expand_label(
        p,
        alg,
        secret.as_bytes(),
        label,
        &empty[..n],
        &mut s.bytes[..len],
    )?;
    let mut h = p.hash(alg);
    crate::provider::TranscriptHash::update(&mut h, context);
    let mut hc = [0u8; MAX_HASH_LEN];
    let hn = crate::provider::TranscriptHash::current(&h, &mut hc);
    expand_label(p, alg, s.as_bytes(), b"exporter", &hc[..hn], out)
}

pub fn ct_equal(a: &[u8], b: &[u8]) -> bool {
    a.ct_eq(b).to_bool()
}
