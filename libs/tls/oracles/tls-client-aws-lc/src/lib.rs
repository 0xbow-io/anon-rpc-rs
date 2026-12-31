#![cfg_attr(
    not(test),
    deny(
        clippy::expect_used,
        clippy::get_unwrap,
        clippy::indexing_slicing,
        clippy::multiple_unsafe_ops_per_block,
        clippy::panic,
        clippy::todo,
        clippy::undocumented_unsafe_blocks,
        clippy::unimplemented,
        clippy::unreachable,
        clippy::unwrap_used,
    )
)]
#![forbid(unsafe_code)]

use aws_lc_rs::{aead, agreement, digest, hmac, kem, rand, tls_prf};
use tls_client::group::{Ecdh, MlKem};
use tls_client::prf::{MAX_LABEL, MAX_PRF_OUTPUT, MAX_SEED, PrfError, PrfProvider};
use tls_client::provider::{
    EcdhSecret, KemSecret, Provider, ProviderError, RecordKey, TranscriptHash,
};
use tls_client::suite::{Aead, HashAlg, IV_LEN, MAX_HASH_LEN, TAG_LEN};
use x509_verify::signature::{Scheme, Verifier};
use x509_verify_rustls::AwsLcRs;

#[derive(Clone, Copy, Debug, Default)]
pub struct AwsLc;

#[derive(Clone)]
pub struct Hash(digest::Context);

impl TranscriptHash for Hash {
    fn update(&mut self, data: &[u8]) {
        self.0.update(data);
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "a SHA-256 or SHA-384 value is at most MAX_HASH_LEN octets"
    )]
    fn current(&self, out: &mut [u8; MAX_HASH_LEN]) -> usize {
        let d = self.0.clone().finish();
        let b = d.as_ref();
        out[..b.len()].copy_from_slice(b);
        b.len()
    }
}

pub struct Key(aead::LessSafeKey);

impl RecordKey for Key {
    fn seal(
        &self,
        nonce: &[u8; IV_LEN],
        aad: &[u8],
        buf: &mut [u8],
        tag: &mut [u8; TAG_LEN],
    ) -> Result<(), ProviderError> {
        let t = self
            .0
            .seal_in_place_separate_tag(
                aead::Nonce::assume_unique_for_key(*nonce),
                aead::Aad::from(aad),
                buf,
            )
            .map_err(|_| ProviderError)?;
        tag.copy_from_slice(t.as_ref());
        Ok(())
    }

    fn open(
        &self,
        nonce: &[u8; IV_LEN],
        aad: &[u8],
        in_out: &mut [u8],
    ) -> Result<(), ProviderError> {
        self.0
            .open_in_place(
                aead::Nonce::assume_unique_for_key(*nonce),
                aead::Aad::from(aad),
                in_out,
            )
            .map(|_| ())
            .map_err(|_| ProviderError)
    }
}

const UNCOMPRESSED: u8 = 4;

pub struct EcdhKey(agreement::PrivateKey);

impl EcdhKey {
    pub fn from_private(group: Ecdh, private: &[u8]) -> Result<Self, ProviderError> {
        agreement::PrivateKey::from_private_key(curve(group), private)
            .map(Self)
            .map_err(|_| ProviderError)
    }

    pub fn public(&self, out: &mut [u8]) -> Result<usize, ProviderError> {
        let p = self.0.compute_public_key().map_err(|_| ProviderError)?;
        let b = p.as_ref();
        out.get_mut(..b.len())
            .ok_or(ProviderError)?
            .copy_from_slice(b);
        Ok(b.len())
    }
}

impl EcdhSecret for EcdhKey {
    fn agree(self, peer: &[u8], out: &mut [u8]) -> Result<usize, ProviderError> {
        let alg = self.0.algorithm();
        if *alg != agreement::X25519 && peer.first() != Some(&UNCOMPRESSED) {
            return Err(ProviderError);
        }
        agreement::agree(
            &self.0,
            agreement::UnparsedPublicKey::new(alg, peer),
            ProviderError,
            |ss| {
                out.get_mut(..ss.len())
                    .ok_or(ProviderError)?
                    .copy_from_slice(ss);
                Ok(ss.len())
            },
        )
    }
}

pub struct KemKey(kem::DecapsulationKey<kem::AlgorithmId>);

impl KemKey {
    pub fn from_bytes(params: MlKem, dk: &[u8]) -> Result<Self, ProviderError> {
        kem::DecapsulationKey::new(kem_alg(params), dk)
            .map(Self)
            .map_err(|_| ProviderError)
    }
}

fn kem_alg(params: MlKem) -> &'static kem::Algorithm<kem::AlgorithmId> {
    match params {
        MlKem::MlKem768 => &kem::ML_KEM_768,
        MlKem::MlKem1024 => &kem::ML_KEM_1024,
    }
}

impl KemSecret for KemKey {
    fn decapsulate(self, ciphertext: &[u8], out: &mut [u8; 32]) -> Result<(), ProviderError> {
        let ss = self
            .0
            .decapsulate(kem::Ciphertext::from(ciphertext))
            .map_err(|_| ProviderError)?;
        out.copy_from_slice(ss.as_ref());
        Ok(())
    }
}

fn curve(group: Ecdh) -> &'static agreement::Algorithm {
    match group {
        Ecdh::X25519 => &agreement::X25519,
        Ecdh::P256 => &agreement::ECDH_P256,
        Ecdh::P384 => &agreement::ECDH_P384,
    }
}

impl Verifier for AwsLc {
    fn verify(&self, scheme: Scheme, public_key: &[u8], message: &[u8], signature: &[u8]) -> bool {
        AwsLcRs.verify(scheme, public_key, message, signature)
    }
}

impl PrfProvider for AwsLc {
    fn prf(
        &self,
        alg: HashAlg,
        secret: &[u8],
        label: &[u8],
        seed: &[u8],
        out: &mut [u8],
    ) -> Result<(), PrfError> {
        if label.len() > MAX_LABEL || seed.len() > MAX_SEED || out.len() > MAX_PRF_OUTPUT {
            return Err(PrfError);
        }
        let algorithm = match alg {
            HashAlg::Sha256 => &tls_prf::P_SHA256,
            HashAlg::Sha384 => &tls_prf::P_SHA384,
        };
        let derived = tls_prf::Secret::new(algorithm, secret)
            .and_then(|s| s.derive(label, seed, out.len()))
            .map_err(|_| PrfError)?;
        out.copy_from_slice(derived.as_ref());
        Ok(())
    }
}

fn hmac_alg(alg: HashAlg) -> hmac::Algorithm {
    match alg {
        HashAlg::Sha256 => hmac::HMAC_SHA256,
        HashAlg::Sha384 => hmac::HMAC_SHA384,
    }
}

impl Provider for AwsLc {
    type Hash = Hash;
    type RecordKey = Key;
    type Ecdh = EcdhKey;
    type Kem = KemKey;

    fn hash(&self, alg: HashAlg) -> Hash {
        Hash(digest::Context::new(match alg {
            HashAlg::Sha256 => &digest::SHA256,
            HashAlg::Sha384 => &digest::SHA384,
        }))
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "a SHA-256 or SHA-384 value is at most MAX_HASH_LEN octets"
    )]
    fn hmac(&self, alg: HashAlg, key: &[u8], parts: [&[u8]; 3], out: &mut [u8; MAX_HASH_LEN]) {
        let mut c = hmac::Context::with_key(&hmac::Key::new(hmac_alg(alg), key));
        for p in parts {
            c.update(p);
        }
        let t = c.sign();
        out[..t.as_ref().len()].copy_from_slice(t.as_ref());
    }

    fn record_key(&self, a: Aead, key: &[u8]) -> Result<Key, ProviderError> {
        let alg = match a {
            Aead::Aes128Gcm => &aead::AES_128_GCM,
            Aead::Aes256Gcm => &aead::AES_256_GCM,
            Aead::ChaCha20Poly1305 => &aead::CHACHA20_POLY1305,
        };
        let k = aead::UnboundKey::new(alg, key).map_err(|_| ProviderError)?;
        Ok(Key(aead::LessSafeKey::new(k)))
    }

    fn ecdh_generate(&self, group: Ecdh, public: &mut [u8]) -> Result<EcdhKey, ProviderError> {
        let k = EcdhKey(agreement::PrivateKey::generate(curve(group)).map_err(|_| ProviderError)?);
        let n = k.public(public)?;
        if n != public.len() {
            return Err(ProviderError);
        }
        Ok(k)
    }

    fn kem_generate(&self, params: MlKem, ek: &mut [u8]) -> Result<KemKey, ProviderError> {
        let dk = kem::DecapsulationKey::generate(kem_alg(params)).map_err(|_| ProviderError)?;
        let e = dk.encapsulation_key().map_err(|_| ProviderError)?;
        let bytes = e.key_bytes().map_err(|_| ProviderError)?;
        if bytes.as_ref().len() != ek.len() {
            return Err(ProviderError);
        }
        ek.copy_from_slice(bytes.as_ref());
        Ok(KemKey(dk))
    }

    fn fill_random(&self, out: &mut [u8]) -> Result<(), ProviderError> {
        rand::fill(out).map_err(|_| ProviderError)
    }
}
