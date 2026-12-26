use crate::group::{Ecdh, MlKem};
use crate::suite::{Aead, HashAlg, IV_LEN, MAX_HASH_LEN, TAG_LEN};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProviderError;

pub trait TranscriptHash: Clone {
    fn update(&mut self, data: &[u8]);

    fn current(&self, out: &mut [u8; MAX_HASH_LEN]) -> usize;
}

pub trait RecordKey {
    fn seal(
        &self,
        nonce: &[u8; IV_LEN],
        aad: &[u8],
        buf: &mut [u8],
        tag: &mut [u8; TAG_LEN],
    ) -> Result<(), ProviderError>;

    fn open(
        &self,
        nonce: &[u8; IV_LEN],
        aad: &[u8],
        in_out: &mut [u8],
    ) -> Result<(), ProviderError>;
}

pub trait EcdhSecret {
    fn agree(self, peer: &[u8], out: &mut [u8]) -> Result<usize, ProviderError>;
}

pub trait KemSecret {
    fn decapsulate(self, ciphertext: &[u8], out: &mut [u8; 32]) -> Result<(), ProviderError>;
}

pub trait Provider: x509_verify::signature::Verifier {
    type Hash: TranscriptHash;
    type RecordKey: RecordKey;
    type Ecdh: EcdhSecret;
    type Kem: KemSecret;

    fn hash(&self, alg: HashAlg) -> Self::Hash;

    fn hmac(&self, alg: HashAlg, key: &[u8], parts: [&[u8]; 3], out: &mut [u8; MAX_HASH_LEN]);

    fn record_key(&self, aead: Aead, key: &[u8]) -> Result<Self::RecordKey, ProviderError>;

    fn ecdh_generate(&self, group: Ecdh, public: &mut [u8]) -> Result<Self::Ecdh, ProviderError>;

    fn kem_generate(&self, params: MlKem, ek: &mut [u8]) -> Result<Self::Kem, ProviderError>;

    fn fill_random(&self, out: &mut [u8]) -> Result<(), ProviderError>;
}
