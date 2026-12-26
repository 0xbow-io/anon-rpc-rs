use crate::asn1::Integer;
use crate::hash_id::{HashId, Sha2};
use crate::pss::PssParams;
use crate::public_key::PublicKey;
use crate::verify::{Refusal, verify_pkcs1v15, verify_pss};
use crate::x509::{KeyAlgorithm, PssParamsId, SignatureAlgorithm, signature_allowed};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeyOid {
    RsaEncryption,
    RsassaPss,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PssScheme {
    pub name: &'static str,
    pub code_point: u16,
    pub hash: HashId,
    pub key_oid: KeyOid,
}

impl PssScheme {
    #[must_use]
    pub const fn params(&self) -> PssParams {
        PssParams {
            hash: self.hash,
            mgf_hash: self.hash,
            salt_len: self.hash.output_len(),
        }
    }

    #[must_use]
    pub const fn params_id(&self) -> PssParamsId<'static> {
        PssParamsId {
            hash: self.hash,
            mgf_hash: self.hash,
            salt_length: Integer(self.hash.output_len_octet()),
        }
    }

    pub fn verify(
        &self,
        key: &PublicKey<'_>,
        message: &[u8],
        signature: &[u8],
    ) -> Result<(), Refusal> {
        verify_pss(&Sha2, &self.params(), key, message, signature)
    }

    #[must_use]
    pub fn key_allowed(&self, key: &KeyAlgorithm<'_>) -> bool {
        match (self.key_oid, key) {
            (KeyOid::RsaEncryption, KeyAlgorithm::RsaEncryption) => true,
            (KeyOid::RsassaPss, KeyAlgorithm::RsassaPss(_)) => {
                signature_allowed(key, &SignatureAlgorithm::Pss(self.params_id())).is_ok()
            }
            _ => false,
        }
    }
}

pub const RSA_PSS_RSAE_SHA256: PssScheme = PssScheme {
    name: "rsa_pss_rsae_sha256",
    code_point: 0x0804,
    hash: HashId::Sha256,
    key_oid: KeyOid::RsaEncryption,
};

pub const RSA_PSS_RSAE_SHA384: PssScheme = PssScheme {
    name: "rsa_pss_rsae_sha384",
    code_point: 0x0805,
    hash: HashId::Sha384,
    key_oid: KeyOid::RsaEncryption,
};

pub const RSA_PSS_RSAE_SHA512: PssScheme = PssScheme {
    name: "rsa_pss_rsae_sha512",
    code_point: 0x0806,
    hash: HashId::Sha512,
    key_oid: KeyOid::RsaEncryption,
};

pub const RSA_PSS_PSS_SHA256: PssScheme = PssScheme {
    name: "rsa_pss_pss_sha256",
    code_point: 0x0809,
    hash: HashId::Sha256,
    key_oid: KeyOid::RsassaPss,
};

pub const RSA_PSS_PSS_SHA384: PssScheme = PssScheme {
    name: "rsa_pss_pss_sha384",
    code_point: 0x080a,
    hash: HashId::Sha384,
    key_oid: KeyOid::RsassaPss,
};

pub const RSA_PSS_PSS_SHA512: PssScheme = PssScheme {
    name: "rsa_pss_pss_sha512",
    code_point: 0x080b,
    hash: HashId::Sha512,
    key_oid: KeyOid::RsassaPss,
};

pub const PSS_SCHEMES: [PssScheme; 6] = [
    RSA_PSS_RSAE_SHA256,
    RSA_PSS_RSAE_SHA384,
    RSA_PSS_RSAE_SHA512,
    RSA_PSS_PSS_SHA256,
    RSA_PSS_PSS_SHA384,
    RSA_PSS_PSS_SHA512,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pkcs1Scheme {
    pub name: &'static str,
    pub code_point: u16,
    pub hash: HashId,
}

impl Pkcs1Scheme {
    pub fn verify(
        &self,
        key: &PublicKey<'_>,
        message: &[u8],
        signature: &[u8],
    ) -> Result<(), Refusal> {
        verify_pkcs1v15(&Sha2, self.hash, key, message, signature)
    }
}

pub const RSA_PKCS1_SHA256: Pkcs1Scheme = Pkcs1Scheme {
    name: "rsa_pkcs1_sha256",
    code_point: 0x0401,
    hash: HashId::Sha256,
};

pub const RSA_PKCS1_SHA384: Pkcs1Scheme = Pkcs1Scheme {
    name: "rsa_pkcs1_sha384",
    code_point: 0x0501,
    hash: HashId::Sha384,
};

pub const RSA_PKCS1_SHA512: Pkcs1Scheme = Pkcs1Scheme {
    name: "rsa_pkcs1_sha512",
    code_point: 0x0601,
    hash: HashId::Sha512,
};

pub const PKCS1_SCHEMES: [Pkcs1Scheme; 3] = [RSA_PKCS1_SHA256, RSA_PKCS1_SHA384, RSA_PKCS1_SHA512];
