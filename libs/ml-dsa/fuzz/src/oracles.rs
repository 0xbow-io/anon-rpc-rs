use ml_dsa::{EncodedSignature, EncodedVerifyingKey, MlDsaParams, Signature, VerifyingKey};
use ml_dsa_verify::{KeyError, ParameterSet, PreHash, Refusal};

use crate::encode;
use crate::input::Interface;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ours {
    Valid,
    Key(KeyError),
    Refused(Refusal),
}

impl Ours {
    pub fn accepted(self) -> bool {
        self == Self::Valid
    }
}

#[derive(Clone, Debug)]
pub struct Presented {
    pub set: ParameterSet,
    pub interface: Interface,
    pub public_key: Vec<u8>,
    pub message: Vec<u8>,
    pub context: Vec<u8>,
    pub signature: Vec<u8>,
}

pub fn ours(p: &Presented) -> Ours {
    let key = match ml_dsa_verify::VerifyingKey::decode(p.set, &p.public_key) {
        Ok(key) => key,
        Err(error) => return Ours::Key(error),
    };
    let result = match p.interface {
        Interface::Pure => key.verify(&p.message, &p.context, &p.signature),
        Interface::PreHash(ph) => key.verify_prehash(ph, &p.message, &p.context, &p.signature),
        Interface::Internal => ml_dsa_verify::kat::verify_internal(&key, &p.message, &p.signature),
        Interface::Mu => {
            ml_dsa_verify::kat::verify_mu(&key, &encode::mu_of(&p.message), &p.signature)
        }
    };
    match result {
        Ok(()) => Ours::Valid,
        Err(refusal) => Ours::Refused(refusal),
    }
}

pub fn libcrux_answers(p: &Presented) -> bool {
    full_length(p)
        && match p.interface {
            Interface::Pure | Interface::Internal => true,
            Interface::PreHash(ph) => ph == PreHash::Shake128,
            Interface::Mu => false,
        }
}

pub fn fips204_answers(p: &Presented) -> bool {
    full_length(p) && !matches!(p.interface, Interface::Internal | Interface::Mu)
}

fn full_length(p: &Presented) -> bool {
    let t = encode::Table1::of(p.set);
    p.public_key.len() == t.public_key && p.signature.len() == t.signature()
}

pub fn rustcrypto(p: &Presented) -> Option<bool> {
    match p.set {
        ParameterSet::MlDsa44 => rustcrypto_with::<ml_dsa::MlDsa44>(p),
        ParameterSet::MlDsa65 => rustcrypto_with::<ml_dsa::MlDsa65>(p),
        ParameterSet::MlDsa87 => rustcrypto_with::<ml_dsa::MlDsa87>(p),
    }
}

fn rustcrypto_with<P: MlDsaParams>(p: &Presented) -> Option<bool> {
    let encoded = EncodedVerifyingKey::<P>::try_from(&p.public_key[..]).ok()?;
    let key = VerifyingKey::<P>::decode(&encoded);
    let Some(sigma) = EncodedSignature::<P>::try_from(&p.signature[..])
        .ok()
        .and_then(|encoded| Signature::<P>::decode(&encoded))
    else {
        return Some(false);
    };
    Some(match p.interface {
        Interface::Pure => key.verify_with_context(&p.message, &p.context, &sigma),
        Interface::PreHash(ph) => {
            p.context.len() <= 255
                && key.verify_internal(
                    &encode::prehash_message(ph, &p.message, &p.context, true),
                    &sigma,
                )
        }
        Interface::Internal => key.verify_internal(&p.message, &sigma),
        Interface::Mu => {
            let mu = hybrid_array::Array::from(encode::mu_of(&p.message));
            key.verify_mu(&mu, &sigma)
        }
    })
}

pub fn rustcrypto_internal(
    set: ParameterSet,
    public_key: &[u8],
    m_prime: &[u8],
    sig: &[u8],
) -> bool {
    let presented = Presented {
        set,
        interface: Interface::Internal,
        public_key: public_key.to_vec(),
        message: m_prime.to_vec(),
        context: Vec::new(),
        signature: sig.to_vec(),
    };
    rustcrypto(&presented) == Some(true)
}

#[cfg(feature = "oracle")]
macro_rules! libcrux_set {
    ($name:ident, $module:ident) => {
        fn $name(p: &Presented) -> Option<bool> {
            use libcrux_ml_dsa::$module as m;
            let key =
                libcrux_ml_dsa::MLDSAVerificationKey::new(p.public_key.as_slice().try_into().ok()?);
            let sig = libcrux_ml_dsa::MLDSASignature::new(p.signature.as_slice().try_into().ok()?);
            let result = match p.interface {
                Interface::Pure => m::verify(&key, &p.message, &p.context, &sig),
                Interface::PreHash(PreHash::Shake128) => {
                    m::verify_pre_hashed_shake128(&key, &p.message, &p.context, &sig)
                }
                Interface::PreHash(_) | Interface::Mu => return None,
                Interface::Internal => m::verify_internal(&key, &p.message, &sig),
            };
            Some(result.is_ok())
        }
    };
}

#[cfg(feature = "oracle")]
libcrux_set!(libcrux_44, ml_dsa_44);
#[cfg(feature = "oracle")]
libcrux_set!(libcrux_65, ml_dsa_65);
#[cfg(feature = "oracle")]
libcrux_set!(libcrux_87, ml_dsa_87);

#[cfg(feature = "oracle")]
pub fn libcrux(p: &Presented) -> Option<bool> {
    match p.set {
        ParameterSet::MlDsa44 => libcrux_44(p),
        ParameterSet::MlDsa65 => libcrux_65(p),
        ParameterSet::MlDsa87 => libcrux_87(p),
    }
}

#[cfg(feature = "oracle")]
macro_rules! fips204_set {
    ($name:ident, $module:ident) => {
        fn $name(p: &Presented) -> Option<bool> {
            use fips204::pre_hash as oids;
            use fips204::traits::{SerDes as _, Verifier as _};
            use fips204::$module as m;
            let key = m::PublicKey::try_from_bytes(p.public_key.as_slice().try_into().ok()?);
            let sig: [u8; m::SIG_LEN] = p.signature.as_slice().try_into().ok()?;
            let Ok(key) = key else {
                return Some(false);
            };
            let ph = match p.interface {
                Interface::Pure => return Some(key.verify(&p.message, &sig, &p.context)),
                Interface::PreHash(ph) => ph,
                Interface::Internal | Interface::Mu => return None,
            };
            let oid = match ph {
                PreHash::Sha224 => oids::SHA2_224,
                PreHash::Sha256 => oids::SHA2_256,
                PreHash::Sha384 => oids::SHA2_384,
                PreHash::Sha512 => oids::SHA2_512,
                PreHash::Sha512_224 => oids::SHA2_512_224,
                PreHash::Sha512_256 => oids::SHA2_512_256,
                PreHash::Sha3_224 => oids::SHA3_224,
                PreHash::Sha3_256 => oids::SHA3_256,
                PreHash::Sha3_384 => oids::SHA3_384,
                PreHash::Sha3_512 => oids::SHA3_512,
                PreHash::Shake128 => oids::SHAKE_128,
                PreHash::Shake256 => oids::SHAKE_256,
            };
            let digest = encode::pre_hash(ph, &p.message);
            Some(key.hash_verify(&digest, &sig, &p.context, &oid))
        }
    };
}

#[cfg(feature = "oracle")]
fips204_set!(fips204_44, ml_dsa_44);
#[cfg(feature = "oracle")]
fips204_set!(fips204_65, ml_dsa_65);
#[cfg(feature = "oracle")]
fips204_set!(fips204_87, ml_dsa_87);

#[cfg(feature = "oracle")]
pub fn fips204(p: &Presented) -> Option<bool> {
    match p.set {
        ParameterSet::MlDsa44 => fips204_44(p),
        ParameterSet::MlDsa65 => fips204_65(p),
        ParameterSet::MlDsa87 => fips204_87(p),
    }
}

pub struct Signed {
    pub public_key: Vec<u8>,
    pub signature: Vec<u8>,
}

pub fn sign(set: ParameterSet, seed: &[u8; 32], m_prime: &[u8], rnd: &[u8; 32]) -> Signed {
    match set {
        ParameterSet::MlDsa44 => sign_with::<ml_dsa::MlDsa44>(seed, m_prime, rnd),
        ParameterSet::MlDsa65 => sign_with::<ml_dsa::MlDsa65>(seed, m_prime, rnd),
        ParameterSet::MlDsa87 => sign_with::<ml_dsa::MlDsa87>(seed, m_prime, rnd),
    }
}

fn sign_with<P: MlDsaParams>(seed: &[u8; 32], m_prime: &[u8], rnd: &[u8; 32]) -> Signed {
    let key = ml_dsa::SigningKey::<P>::from_seed(&ml_dsa::B32::from(*seed));
    let signature = key
        .expanded_key()
        .sign_internal(&[m_prime], &ml_dsa::B32::from(*rnd));
    let verifying = ml_dsa::Keypair::verifying_key(&key);
    Signed {
        public_key: verifying.encode().to_vec(),
        signature: signature.encode().to_vec(),
    }
}

pub fn sign_mu(set: ParameterSet, seed: &[u8; 32], mu: &[u8; 64]) -> Signed {
    fn with<P: MlDsaParams>(seed: &[u8; 32], mu: &[u8; 64]) -> Signed {
        let key = ml_dsa::SigningKey::<P>::from_seed(&ml_dsa::B32::from(*seed));
        let signature = key
            .expanded_key()
            .sign_mu_deterministic(&hybrid_array::Array::from(*mu));
        Signed {
            public_key: ml_dsa::Keypair::verifying_key(&key).encode().to_vec(),
            signature: signature.encode().to_vec(),
        }
    }
    match set {
        ParameterSet::MlDsa44 => with::<ml_dsa::MlDsa44>(seed, mu),
        ParameterSet::MlDsa65 => with::<ml_dsa::MlDsa65>(seed, mu),
        ParameterSet::MlDsa87 => with::<ml_dsa::MlDsa87>(seed, mu),
    }
}

#[cfg(feature = "oracle")]
macro_rules! libcrux_keygen {
    ($name:ident, $module:ident) => {
        fn $name(seed: &[u8; 32], message: &[u8], context: &[u8], rnd: &[u8; 32]) -> Signed {
            use libcrux_ml_dsa::$module as m;
            let pair = m::generate_key_pair(*seed);
            let signature = m::sign(&pair.signing_key, message, context, *rnd)
                .expect("libcrux signs with a context of at most 255 bytes");
            Signed {
                public_key: pair.verification_key.as_slice().to_vec(),
                signature: signature.as_slice().to_vec(),
            }
        }
    };
}

#[cfg(feature = "oracle")]
libcrux_keygen!(libcrux_sign_44, ml_dsa_44);
#[cfg(feature = "oracle")]
libcrux_keygen!(libcrux_sign_65, ml_dsa_65);
#[cfg(feature = "oracle")]
libcrux_keygen!(libcrux_sign_87, ml_dsa_87);

#[cfg(feature = "oracle")]
pub fn libcrux_sign(
    set: ParameterSet,
    seed: &[u8; 32],
    message: &[u8],
    context: &[u8],
    rnd: &[u8; 32],
) -> Signed {
    match set {
        ParameterSet::MlDsa44 => libcrux_sign_44(seed, message, context, rnd),
        ParameterSet::MlDsa65 => libcrux_sign_65(seed, message, context, rnd),
        ParameterSet::MlDsa87 => libcrux_sign_87(seed, message, context, rnd),
    }
}

#[cfg(feature = "oracle")]
pub fn libcrux_public_key(set: ParameterSet, seed: &[u8; 32]) -> Vec<u8> {
    match set {
        ParameterSet::MlDsa44 => libcrux_ml_dsa::ml_dsa_44::generate_key_pair(*seed)
            .verification_key
            .as_slice()
            .to_vec(),
        ParameterSet::MlDsa65 => libcrux_ml_dsa::ml_dsa_65::generate_key_pair(*seed)
            .verification_key
            .as_slice()
            .to_vec(),
        ParameterSet::MlDsa87 => libcrux_ml_dsa::ml_dsa_87::generate_key_pair(*seed)
            .verification_key
            .as_slice()
            .to_vec(),
    }
}

#[cfg(feature = "oracle")]
macro_rules! fips204_keygen {
    ($name:ident, $module:ident) => {
        fn $name(seed: &[u8; 32]) -> Vec<u8> {
            use fips204::traits::{KeyGen as _, SerDes as _};
            use fips204::$module as m;
            let (pk, _) = m::KG::keygen_from_seed(seed);
            pk.into_bytes().to_vec()
        }
    };
}

#[cfg(feature = "oracle")]
fips204_keygen!(fips204_keygen_44, ml_dsa_44);
#[cfg(feature = "oracle")]
fips204_keygen!(fips204_keygen_65, ml_dsa_65);
#[cfg(feature = "oracle")]
fips204_keygen!(fips204_keygen_87, ml_dsa_87);

#[cfg(feature = "oracle")]
pub fn fips204_public_key(set: ParameterSet, seed: &[u8; 32]) -> Vec<u8> {
    match set {
        ParameterSet::MlDsa44 => fips204_keygen_44(seed),
        ParameterSet::MlDsa65 => fips204_keygen_65(seed),
        ParameterSet::MlDsa87 => fips204_keygen_87(seed),
    }
}
