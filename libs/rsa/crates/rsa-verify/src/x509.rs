use crate::asn1::{
    AlgorithmIdentifier, AlgorithmParameters, DEFAULT_SALT_LENGTH, HashAlgorithm, Integer,
    MaskGenAlgorithm, MaskGenParameters, Oid, RsassaPssParams, SimpleParameters, TRAILER_FIELD_BC,
};
use crate::hash_id::{HashId, Hashes};
use crate::oids;
use crate::pss::PssParams;
use crate::public_key::PublicKey;
use crate::verify::{Refusal, verify_pkcs1v15, verify_pss};

#[must_use]
pub fn hash_id_of(oid: Oid<'_>) -> Option<HashId> {
    if oid.is(&oids::ID_SHA1) {
        Some(HashId::Sha1)
    } else if oid.is(&oids::ID_SHA224) {
        Some(HashId::Sha224)
    } else if oid.is(&oids::ID_SHA256) {
        Some(HashId::Sha256)
    } else if oid.is(&oids::ID_SHA384) {
        Some(HashId::Sha384)
    } else if oid.is(&oids::ID_SHA512) {
        Some(HashId::Sha512)
    } else if oid.is(&oids::ID_SHA512_224) {
        Some(HashId::Sha512_224)
    } else if oid.is(&oids::ID_SHA512_256) {
        Some(HashId::Sha512_256)
    } else {
        None
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParamsError {
    HashUnknown,
    HashParameters,
    MaskGenUnknown,
    MaskGenParameters,
    SaltLengthNegative,
    TrailerField,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct PssParamsId<'a> {
    pub hash: HashId,
    pub mgf_hash: HashId,
    pub salt_length: Integer<'a>,
}

impl PssParamsId<'_> {
    #[must_use]
    pub fn to_params<H: Hashes>(self, hashes: &H) -> Option<PssParams> {
        if !hashes.supports(self.hash) || !hashes.supports(self.mgf_hash) {
            return None;
        }
        Some(PssParams {
            hash: self.hash,
            mgf_hash: self.mgf_hash,
            salt_len: self.salt_length.to_usize_saturating(),
        })
    }
}

impl HashAlgorithm<'_> {
    pub fn resolve(self) -> Result<HashId, ParamsError> {
        let Some(id) = hash_id_of(self.algorithm) else {
            return Err(ParamsError::HashUnknown);
        };
        match self.parameters {
            SimpleParameters::Absent | SimpleParameters::Null => Ok(id),
            SimpleParameters::Other(_) => Err(ParamsError::HashParameters),
        }
    }
}

impl MaskGenAlgorithm<'_> {
    pub fn resolve(self) -> Result<HashId, ParamsError> {
        if !self.algorithm.is(&oids::ID_MGF1) {
            return Err(ParamsError::MaskGenUnknown);
        }
        match self.parameters {
            MaskGenParameters::HashAlgorithm(h) => h.resolve(),
            MaskGenParameters::Absent | MaskGenParameters::Other(_) => {
                Err(ParamsError::MaskGenParameters)
            }
        }
    }
}

impl<'a> RsassaPssParams<'a> {
    pub fn resolve(self) -> Result<PssParamsId<'a>, ParamsError> {
        let hash = match self.hash_algorithm {
            Some(h) => h.resolve()?,
            None => HashId::Sha1,
        };
        let mgf_hash = match self.mask_gen_algorithm {
            Some(m) => m.resolve()?,
            None => HashId::Sha1,
        };
        let salt_length = self.salt_length.unwrap_or(Integer(&DEFAULT_SALT_LENGTH));
        if salt_length.is_negative() {
            return Err(ParamsError::SaltLengthNegative);
        }
        if let Some(trailer) = self.trailer_field
            && !trailer.equals(Integer(&TRAILER_FIELD_BC))
        {
            return Err(ParamsError::TrailerField);
        }
        Ok(PssParamsId {
            hash,
            mgf_hash,
            salt_length,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AlgorithmError {
    UnknownAlgorithm,
    Parameters,
    Pss(ParamsError),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeyAlgorithm<'a> {
    RsaEncryption,
    RsassaPss(Option<PssParamsId<'a>>),
}

pub fn key_algorithm<'a>(
    identifier: &AlgorithmIdentifier<'a>,
) -> Result<KeyAlgorithm<'a>, AlgorithmError> {
    if identifier.algorithm.is(&oids::RSA_ENCRYPTION) {
        match identifier.parameters {
            AlgorithmParameters::Null => Ok(KeyAlgorithm::RsaEncryption),
            _ => Err(AlgorithmError::Parameters),
        }
    } else if identifier.algorithm.is(&oids::ID_RSASSA_PSS) {
        match identifier.parameters {
            AlgorithmParameters::Absent => Ok(KeyAlgorithm::RsassaPss(None)),
            AlgorithmParameters::RsassaPss(p) => match p.resolve() {
                Ok(resolved) => Ok(KeyAlgorithm::RsassaPss(Some(resolved))),
                Err(e) => Err(AlgorithmError::Pss(e)),
            },
            _ => Err(AlgorithmError::Parameters),
        }
    } else {
        Err(AlgorithmError::UnknownAlgorithm)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SignatureAlgorithm<'a> {
    Pss(PssParamsId<'a>),
    Pkcs1v15(HashId),
}

#[must_use]
pub fn pkcs1v15_hash_of(oid: Oid<'_>) -> Option<(HashId, bool)> {
    if oid.is(&oids::SHA1_WITH_RSA_ENCRYPTION) {
        Some((HashId::Sha1, false))
    } else if oid.is(&oids::SHA224_WITH_RSA_ENCRYPTION) {
        Some((HashId::Sha224, true))
    } else if oid.is(&oids::SHA256_WITH_RSA_ENCRYPTION) {
        Some((HashId::Sha256, true))
    } else if oid.is(&oids::SHA384_WITH_RSA_ENCRYPTION) {
        Some((HashId::Sha384, true))
    } else if oid.is(&oids::SHA512_WITH_RSA_ENCRYPTION) {
        Some((HashId::Sha512, true))
    } else if oid.is(&oids::SHA512_224_WITH_RSA_ENCRYPTION) {
        Some((HashId::Sha512_224, false))
    } else if oid.is(&oids::SHA512_256_WITH_RSA_ENCRYPTION) {
        Some((HashId::Sha512_256, false))
    } else {
        None
    }
}

pub fn signature_algorithm<'a>(
    identifier: &AlgorithmIdentifier<'a>,
) -> Result<SignatureAlgorithm<'a>, AlgorithmError> {
    if identifier.algorithm.is(&oids::ID_RSASSA_PSS) {
        return match identifier.parameters {
            AlgorithmParameters::RsassaPss(p) => match p.resolve() {
                Ok(resolved) => Ok(SignatureAlgorithm::Pss(resolved)),
                Err(e) => Err(AlgorithmError::Pss(e)),
            },
            _ => Err(AlgorithmError::Parameters),
        };
    }
    let Some((hash, absent_ok)) = pkcs1v15_hash_of(identifier.algorithm) else {
        return Err(AlgorithmError::UnknownAlgorithm);
    };
    match identifier.parameters {
        AlgorithmParameters::Null => Ok(SignatureAlgorithm::Pkcs1v15(hash)),
        AlgorithmParameters::Absent if absent_ok => Ok(SignatureAlgorithm::Pkcs1v15(hash)),
        _ => Err(AlgorithmError::Parameters),
    }
}

impl SignatureAlgorithm<'_> {
    pub fn verify<H: Hashes>(
        self,
        hashes: &H,
        key: &PublicKey<'_>,
        message: &[u8],
        signature: &[u8],
    ) -> Result<(), Refusal> {
        match self {
            Self::Pss(id) => match id.to_params(hashes) {
                Some(params) => verify_pss(hashes, &params, key, message, signature),
                None => Err(Refusal::UnsupportedHash),
            },
            Self::Pkcs1v15(hash) => verify_pkcs1v15(hashes, hash, key, message, signature),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UseError {
    PssKeyOnly,
    HashDiffers,
    MgfHashDiffers,
    SaltLengthShorter,
}

pub fn signature_allowed(
    key: &KeyAlgorithm<'_>,
    signature: &SignatureAlgorithm<'_>,
) -> Result<(), UseError> {
    match (*key, *signature) {
        (KeyAlgorithm::RsaEncryption, _)
        | (KeyAlgorithm::RsassaPss(None), SignatureAlgorithm::Pss(_)) => Ok(()),
        (KeyAlgorithm::RsassaPss(_), SignatureAlgorithm::Pkcs1v15(_)) => Err(UseError::PssKeyOnly),
        (KeyAlgorithm::RsassaPss(Some(k)), SignatureAlgorithm::Pss(s)) => {
            if s.hash != k.hash {
                return Err(UseError::HashDiffers);
            }
            if s.mgf_hash != k.mgf_hash {
                return Err(UseError::MgfHashDiffers);
            }
            if s.salt_length.less_than(k.salt_length) {
                return Err(UseError::SaltLengthShorter);
            }
            Ok(())
        }
    }
}
