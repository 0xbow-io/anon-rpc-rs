pub(crate) mod connection;
pub(crate) mod handshake;
pub mod messages;
pub mod record;

use x509_verify::signature::{Curve, PublicKey, Scheme};

use crate::suite::{Aead, HashAlg, IV_LEN};
use crate::verify::scheme;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Signer {
    Ecdsa,
    Rsa,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CipherSuite12 {
    EcdheEcdsaAes256GcmSha384,
    EcdheEcdsaAes128GcmSha256,
    EcdheEcdsaChaCha20Poly1305Sha256,
    EcdheRsaAes256GcmSha384,
    EcdheRsaAes128GcmSha256,
    EcdheRsaChaCha20Poly1305Sha256,
}

pub const EXPLICIT_NONCE_LEN: usize = 8;
pub const GCM_SALT_LEN: usize = 4;
pub const MAX_KEY_BLOCK: usize = 2 * 32 + 2 * IV_LEN;

impl CipherSuite12 {
    pub const ALL: [Self; 6] = [
        Self::EcdheEcdsaAes256GcmSha384,
        Self::EcdheEcdsaAes128GcmSha256,
        Self::EcdheEcdsaChaCha20Poly1305Sha256,
        Self::EcdheRsaAes256GcmSha384,
        Self::EcdheRsaAes128GcmSha256,
        Self::EcdheRsaChaCha20Poly1305Sha256,
    ];

    pub const fn code(self) -> u16 {
        match self {
            Self::EcdheEcdsaAes256GcmSha384 => 0xc02c,
            Self::EcdheEcdsaAes128GcmSha256 => 0xc02b,
            Self::EcdheEcdsaChaCha20Poly1305Sha256 => 0xcca9,
            Self::EcdheRsaAes256GcmSha384 => 0xc030,
            Self::EcdheRsaAes128GcmSha256 => 0xc02f,
            Self::EcdheRsaChaCha20Poly1305Sha256 => 0xcca8,
        }
    }

    pub fn from_code(c: u16) -> Option<Self> {
        match c {
            0xc02c => Some(Self::EcdheEcdsaAes256GcmSha384),
            0xc02b => Some(Self::EcdheEcdsaAes128GcmSha256),
            0xcca9 => Some(Self::EcdheEcdsaChaCha20Poly1305Sha256),
            0xc030 => Some(Self::EcdheRsaAes256GcmSha384),
            0xc02f => Some(Self::EcdheRsaAes128GcmSha256),
            0xcca8 => Some(Self::EcdheRsaChaCha20Poly1305Sha256),
            _ => None,
        }
    }

    pub const fn hash(self) -> HashAlg {
        match self {
            Self::EcdheEcdsaAes256GcmSha384 | Self::EcdheRsaAes256GcmSha384 => HashAlg::Sha384,
            _ => HashAlg::Sha256,
        }
    }

    pub const fn aead(self) -> Aead {
        match self {
            Self::EcdheEcdsaAes256GcmSha384 | Self::EcdheRsaAes256GcmSha384 => Aead::Aes256Gcm,
            Self::EcdheEcdsaAes128GcmSha256 | Self::EcdheRsaAes128GcmSha256 => Aead::Aes128Gcm,
            Self::EcdheEcdsaChaCha20Poly1305Sha256 | Self::EcdheRsaChaCha20Poly1305Sha256 => {
                Aead::ChaCha20Poly1305
            }
        }
    }

    pub const fn signer(self) -> Signer {
        match self {
            Self::EcdheEcdsaAes256GcmSha384
            | Self::EcdheEcdsaAes128GcmSha256
            | Self::EcdheEcdsaChaCha20Poly1305Sha256 => Signer::Ecdsa,
            _ => Signer::Rsa,
        }
    }

    pub const fn fixed_iv_len(self) -> usize {
        match self.aead() {
            Aead::ChaCha20Poly1305 => IV_LEN,
            Aead::Aes128Gcm | Aead::Aes256Gcm => GCM_SALT_LEN,
        }
    }

    pub const fn explicit_nonce_len(self) -> usize {
        match self.aead() {
            Aead::ChaCha20Poly1305 => 0,
            Aead::Aes128Gcm | Aead::Aes256Gcm => EXPLICIT_NONCE_LEN,
        }
    }

    pub const fn key_block_len(self) -> usize {
        2 * self.aead().key_len() + 2 * self.fixed_iv_len() + self.explicit_nonce_len()
    }
}

const _: () =
    assert!(CipherSuite12::EcdheRsaChaCha20Poly1305Sha256.key_block_len() <= MAX_KEY_BLOCK);
const _: () = assert!(CipherSuite12::EcdheRsaAes256GcmSha384.key_block_len() <= MAX_KEY_BLOCK);
const _: () = assert!(MAX_KEY_BLOCK <= crate::prf::MAX_PRF_OUTPUT);

pub fn signer_of(code: u16) -> Option<Signer> {
    match code {
        scheme::ECDSA_SECP256R1_SHA256 | scheme::ECDSA_SECP384R1_SHA384 | scheme::ED25519 => {
            Some(Signer::Ecdsa)
        }
        scheme::RSA_PKCS1_SHA256
        | scheme::RSA_PKCS1_SHA384
        | scheme::RSA_PKCS1_SHA512
        | scheme::RSA_PSS_RSAE_SHA256
        | scheme::RSA_PSS_RSAE_SHA384
        | scheme::RSA_PSS_RSAE_SHA512 => Some(Signer::Rsa),
        _ => None,
    }
}

pub fn server_key_exchange_scheme(code: u16, key: &PublicKey<'_>) -> Option<Scheme> {
    use rsa_verify::x509::KeyAlgorithm::RsaEncryption;
    match (code, *key) {
        (scheme::ECDSA_SECP256R1_SHA256, PublicKey::Ec(Curve::P256, _)) => {
            Some(Scheme::EcdsaP256Sha256)
        }
        (scheme::ECDSA_SECP256R1_SHA256, PublicKey::Ec(Curve::P384, _)) => {
            Some(Scheme::EcdsaP384Sha256)
        }
        (scheme::ECDSA_SECP384R1_SHA384, PublicKey::Ec(Curve::P256, _)) => {
            Some(Scheme::EcdsaP256Sha384)
        }
        (scheme::ECDSA_SECP384R1_SHA384, PublicKey::Ec(Curve::P384, _)) => {
            Some(Scheme::EcdsaP384Sha384)
        }
        (scheme::ED25519, PublicKey::Ed25519(_)) => Some(Scheme::Ed25519),
        (scheme::RSA_PKCS1_SHA256, PublicKey::Rsa(RsaEncryption, _)) => {
            Some(Scheme::RsaPkcs1Sha256)
        }
        (scheme::RSA_PKCS1_SHA384, PublicKey::Rsa(RsaEncryption, _)) => {
            Some(Scheme::RsaPkcs1Sha384)
        }
        (scheme::RSA_PKCS1_SHA512, PublicKey::Rsa(RsaEncryption, _)) => {
            Some(Scheme::RsaPkcs1Sha512)
        }
        (scheme::RSA_PSS_RSAE_SHA256, PublicKey::Rsa(RsaEncryption, _)) => {
            Some(Scheme::RsaPssSha256)
        }
        (scheme::RSA_PSS_RSAE_SHA384, PublicKey::Rsa(RsaEncryption, _)) => {
            Some(Scheme::RsaPssSha384)
        }
        (scheme::RSA_PSS_RSAE_SHA512, PublicKey::Rsa(RsaEncryption, _)) => {
            Some(Scheme::RsaPssSha512)
        }
        _ => None,
    }
}
