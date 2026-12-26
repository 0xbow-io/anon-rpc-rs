use crate::cert::{AlgorithmIdentifier, Spki};
use crate::der::{self, BitString, DerError, Tag};
use crate::error::Error;
use crate::generic;
use crate::reader::{Element, Reader, integer, oid};
use rsa_verify::HashId;
use rsa_verify::asn1::{
    self, AlgorithmParameters, HashAlgorithm, Integer, MaskGenAlgorithm, MaskGenParameters, Oid,
    RsassaPssParams, SimpleParameters,
};
use rsa_verify::x509::{self as rsa, KeyAlgorithm};

pub const ID_EC_PUBLIC_KEY: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01];
pub const SECP256R1: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07];
pub const SECP384R1: &[u8] = &[0x2b, 0x81, 0x04, 0x00, 0x22];
pub const ECDSA_WITH_SHA256: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x02];
pub const ECDSA_WITH_SHA384: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x03];
const RSA_ENCRYPTION: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01];
const ID_MGF1: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x08];
const ID_RSASSA_PSS: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0a];
const ID_SHA1: &[u8] = &[0x2b, 0x0e, 0x03, 0x02, 0x1a];
pub const ID_ED25519: &[u8] = &[0x2b, 0x65, 0x70];

const fn ml_dsa(n: u8) -> [u8; 9] {
    [0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, n]
}

pub const ID_ML_DSA_44: &[u8] = &ml_dsa(17);
pub const ID_ML_DSA_65: &[u8] = &ml_dsa(18);
pub const ID_ML_DSA_87: &[u8] = &ml_dsa(19);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Curve {
    P256,
    P384,
}

impl Curve {
    pub const fn field_len(self) -> usize {
        match self {
            Self::P256 => 32,
            Self::P384 => 48,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MlDsaSet {
    MlDsa44,
    MlDsa65,
    MlDsa87,
}

impl MlDsaSet {
    pub const fn public_key_len(self) -> usize {
        match self {
            Self::MlDsa44 => 1312,
            Self::MlDsa65 => 1952,
            Self::MlDsa87 => 2592,
        }
    }

    fn of(oid: &[u8]) -> Option<Self> {
        if oid == ID_ML_DSA_44 {
            Some(Self::MlDsa44)
        } else if oid == ID_ML_DSA_65 {
            Some(Self::MlDsa65)
        } else if oid == ID_ML_DSA_87 {
            Some(Self::MlDsa87)
        } else {
            None
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PublicKey<'a> {
    Ec(Curve, &'a [u8]),
    Ed25519(&'a [u8]),
    Rsa(KeyAlgorithm<'a>, &'a [u8]),
    MlDsa(MlDsaSet, &'a [u8]),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scheme {
    EcdsaP256Sha256,
    EcdsaP256Sha384,
    EcdsaP384Sha256,
    EcdsaP384Sha384,
    Ed25519,
    RsaPkcs1Sha256,
    RsaPkcs1Sha384,
    RsaPkcs1Sha512,
    RsaPssSha256,
    RsaPssSha384,
    RsaPssSha512,
    MlDsa44,
    MlDsa65,
    MlDsa87,
}

pub trait Verifier {
    fn verify(&self, scheme: Scheme, public_key: &[u8], message: &[u8], signature: &[u8]) -> bool;
}

fn hash_algorithm(contents: &[u8]) -> Result<HashAlgorithm<'_>, Error> {
    let mut r = Reader::new(contents);
    let algorithm = oid(&mut r)?;
    let parameters = if r.is_empty() {
        SimpleParameters::Absent
    } else {
        let p = r.any()?;
        if p.tag == der::NULL {
            der::decode_null(p.contents)?;
            SimpleParameters::Null
        } else {
            generic::decode_element(&p)?;
            SimpleParameters::Other(p.encoding)
        }
    };
    r.finish()?;
    Ok(HashAlgorithm {
        algorithm: Oid(algorithm),
        parameters,
    })
}

fn hash_algorithm_in(input: &[u8]) -> Result<HashAlgorithm<'_>, Error> {
    let mut r = Reader::new(input);
    let s = r.element(der::SEQUENCE)?;
    let h = hash_algorithm(s.contents)?;
    r.finish()?;
    Ok(h)
}

fn mask_gen(contents: &[u8]) -> Result<MaskGenAlgorithm<'_>, Error> {
    let mut r = Reader::new(contents);
    let algorithm = oid(&mut r)?;
    let parameters = if r.is_empty() {
        MaskGenParameters::Absent
    } else {
        let h = r.any()?;
        if algorithm == ID_MGF1 && h.tag == der::SEQUENCE {
            MaskGenParameters::HashAlgorithm(hash_algorithm(h.contents)?)
        } else {
            MaskGenParameters::Other(h.encoding)
        }
    };
    r.finish()?;
    Ok(MaskGenAlgorithm {
        algorithm: Oid(algorithm),
        parameters,
    })
}

fn mask_gen_in(input: &[u8]) -> Result<MaskGenAlgorithm<'_>, Error> {
    let mut r = Reader::new(input);
    let s = r.element(der::SEQUENCE)?;
    let m = mask_gen(s.contents)?;
    r.finish()?;
    Ok(m)
}

fn integer_in(input: &[u8]) -> Result<Integer<'_>, Error> {
    let mut r = Reader::new(input);
    let i = integer(&mut r)?;
    r.finish()?;
    Ok(Integer(i))
}

fn optional_hash_algorithm(field: Option<Element<'_>>) -> Result<Option<HashAlgorithm<'_>>, Error> {
    match field {
        Some(e) => Ok(Some(hash_algorithm_in(e.contents)?)),
        None => Ok(None),
    }
}

fn optional_mask_gen(field: Option<Element<'_>>) -> Result<Option<MaskGenAlgorithm<'_>>, Error> {
    match field {
        Some(e) => Ok(Some(mask_gen_in(e.contents)?)),
        None => Ok(None),
    }
}

fn optional_integer(field: Option<Element<'_>>) -> Result<Option<Integer<'_>>, Error> {
    match field {
        Some(e) => Ok(Some(integer_in(e.contents)?)),
        None => Ok(None),
    }
}

fn sha1_null(h: HashAlgorithm<'_>) -> bool {
    match h.parameters {
        SimpleParameters::Null => h.algorithm.0 == ID_SHA1,
        _ => false,
    }
}

fn mgf1_sha1(m: MaskGenAlgorithm<'_>) -> bool {
    match m.parameters {
        MaskGenParameters::HashAlgorithm(h) => m.algorithm.0 == ID_MGF1 && sha1_null(h),
        _ => false,
    }
}

fn default_hash(hash: Option<HashAlgorithm<'_>>) -> bool {
    match hash {
        Some(h) => sha1_null(h),
        None => false,
    }
}

fn default_mask_gen(mask_gen: Option<MaskGenAlgorithm<'_>>) -> bool {
    match mask_gen {
        Some(m) => mgf1_sha1(m),
        None => false,
    }
}

fn default_integer(i: Option<Integer<'_>>, v: u8) -> bool {
    match i {
        Some(i) => i.equals(Integer(&[v])),
        None => false,
    }
}

fn explicit_default(p: &RsassaPssParams<'_>) -> bool {
    default_hash(p.hash_algorithm)
        || default_mask_gen(p.mask_gen_algorithm)
        || default_integer(p.salt_length, 20)
        || default_integer(p.trailer_field, 1)
}

fn rsa_pss_params<'a>(params: &Element<'a>) -> Result<RsassaPssParams<'a>, Error> {
    if params.tag != der::SEQUENCE {
        return Err(Error::AlgorithmParameters);
    }
    let mut r = Reader::new(params.contents);
    let hash = r.optional(Tag::context_constructed(0))?;
    let mask = r.optional(Tag::context_constructed(1))?;
    let salt = r.optional(Tag::context_constructed(2))?;
    let trailer = r.optional(Tag::context_constructed(3))?;
    let hash_algorithm = optional_hash_algorithm(hash)?;
    let mask_gen_algorithm = optional_mask_gen(mask)?;
    let salt_length = optional_integer(salt)?;
    let trailer_field = optional_integer(trailer)?;
    let params = RsassaPssParams {
        hash_algorithm,
        mask_gen_algorithm,
        salt_length,
        trailer_field,
    };
    if explicit_default(&params) {
        return Err(Error::Der(DerError::ExplicitDefault));
    }
    r.finish()?;
    Ok(params)
}

fn present_parameters<'a>(
    algorithm: &[u8],
    p: &Element<'a>,
) -> Result<AlgorithmParameters<'a>, Error> {
    if p.tag == der::NULL {
        der::decode_null(p.contents)?;
        Ok(AlgorithmParameters::Null)
    } else if algorithm == ID_RSASSA_PSS {
        Ok(AlgorithmParameters::RsassaPss(rsa_pss_params(p)?))
    } else {
        Ok(AlgorithmParameters::Other(p.encoding))
    }
}

fn rsa_parameters<'a>(a: &AlgorithmIdentifier<'a>) -> Result<asn1::AlgorithmIdentifier<'a>, Error> {
    let parameters = a.parameters;
    let parameters = match parameters {
        None => AlgorithmParameters::Absent,
        Some(p) => present_parameters(a.algorithm, &p)?,
    };
    Ok(asn1::AlgorithmIdentifier {
        algorithm: Oid(a.algorithm),
        parameters,
    })
}

const MAX_RSA_EXPONENT: u128 = (1 << 33) - 1;
const MIN_RSA_MODULUS_BITS: usize = 2048;
const MAX_RSA_MODULUS_BITS: usize = 8192;

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `modulus_size_allowed_spec` proves every index in range"
)]
fn modulus_size_allowed(contents: &[u8]) -> bool {
    let mut i = 0;
    // Bound: one step per leading octet.
    while i < contents.len() && contents[i] == 0 {
        i += 1;
    }
    let octets = contents.len() - i;
    if octets == 0 || octets > MAX_RSA_MODULUS_BITS / 8 {
        return false;
    }
    8 * octets - contents[i].leading_zeros() as usize >= MIN_RSA_MODULUS_BITS
}

fn rsa_integers(contents: &[u8]) -> Result<(&[u8], &[u8]), Error> {
    let mut r = Reader::new(contents);
    let n = integer(&mut r)?;
    let e = integer(&mut r)?;
    r.finish()?;
    Ok((n, e))
}

fn rsa_public_key(key: &[u8]) -> Result<(), Error> {
    let mut r = Reader::new(key);
    let s = r.element(der::SEQUENCE)?;
    let (n, e) = rsa_integers(s.contents)?;
    r.finish()?;
    if der::integer_is_negative(n) || der::integer_is_negative(e) {
        return Err(Error::PublicKeyEncoding);
    }
    if !modulus_size_allowed(n) {
        return Err(Error::RsaKeyPolicy);
    }
    match der::integer_to_u128(e) {
        Some(exponent) if exponent <= MAX_RSA_EXPONENT => Ok(()),
        _ => Err(Error::RsaKeyPolicy),
    }
}

fn require_absent(a: &AlgorithmIdentifier<'_>) -> Result<(), Error> {
    if a.parameters.is_some() {
        Err(Error::AlgorithmParameters)
    } else {
        Ok(())
    }
}

fn named_curve(p: &Element<'_>) -> Result<Curve, Error> {
    if p.tag != der::OID {
        return Err(Error::AlgorithmParameters);
    }
    der::check_oid(p.contents)?;
    if p.contents == SECP256R1 {
        Ok(Curve::P256)
    } else if p.contents == SECP384R1 {
        Ok(Curve::P384)
    } else {
        Err(Error::UnsupportedAlgorithm)
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `ec_public_key_spec` proves every index in range"
)]
fn ec_public_key<'a>(a: &AlgorithmIdentifier<'a>, key: &'a [u8]) -> Result<PublicKey<'a>, Error> {
    let parameters = a.parameters;
    let Some(p) = parameters else {
        return Err(Error::AlgorithmParameters);
    };
    let curve = named_curve(&p)?;
    if key.len() != 2 * curve.field_len() + 1 || key[0] != 0x04 {
        return Err(Error::PublicKeyEncoding);
    }
    Ok(PublicKey::Ec(curve, key))
}

impl<'a> PublicKey<'a> {
    pub fn decode(s: &Spki<'a>) -> Result<Self, Error> {
        let a = &s.algorithm;
        let Some(key) = s.public_key.octets() else {
            return Err(Error::PublicKeyEncoding);
        };
        if a.is(ID_EC_PUBLIC_KEY) {
            return ec_public_key(a, key);
        }
        if a.is(ID_ED25519) {
            require_absent(a)?;
            if key.len() != 32 {
                return Err(Error::PublicKeyEncoding);
            }
            return Ok(Self::Ed25519(key));
        }
        if let Some(set) = MlDsaSet::of(a.algorithm) {
            require_absent(a)?;
            if key.len() != set.public_key_len() {
                return Err(Error::PublicKeyEncoding);
            }
            return Ok(Self::MlDsa(set, key));
        }
        if !a.is(RSA_ENCRYPTION) && !a.is(ID_RSASSA_PSS) {
            return Err(Error::UnsupportedAlgorithm);
        }
        let identifier = rsa_parameters(a)?;
        let usage = match rsa::key_algorithm(&identifier) {
            Ok(usage) => usage,
            Err(e) => return Err(Error::RsaAlgorithm(e)),
        };
        rsa_public_key(key)?;
        Ok(Self::Rsa(usage, key))
    }

    pub const fn octets(&self) -> &'a [u8] {
        let key = *self;
        match key {
            Self::Ec(_, k) | Self::Ed25519(k) | Self::Rsa(_, k) | Self::MlDsa(_, k) => k,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SignatureAlgorithm<'a> {
    Ecdsa(bool),
    Ed25519,
    Rsa(rsa::SignatureAlgorithm<'a>),
    MlDsa(MlDsaSet),
}

const fn rsa_hash_len(h: HashId) -> Option<u8> {
    match h {
        HashId::Sha256 => Some(32),
        HashId::Sha384 => Some(48),
        HashId::Sha512 => Some(64),
        _ => None,
    }
}

fn rsa_allowed(s: rsa::SignatureAlgorithm<'_>) -> bool {
    match s {
        rsa::SignatureAlgorithm::Pkcs1v15(h) => rsa_hash_len(h).is_some(),
        rsa::SignatureAlgorithm::Pss(p) => match rsa_hash_len(p.hash) {
            Some(len) => p.mgf_hash == p.hash && p.salt_length.equals(Integer(&[len])),
            None => false,
        },
    }
}

impl<'a> SignatureAlgorithm<'a> {
    pub fn decode(a: &AlgorithmIdentifier<'a>) -> Result<Self, Error> {
        if a.is(ECDSA_WITH_SHA256) {
            require_absent(a)?;
            return Ok(Self::Ecdsa(false));
        }
        if a.is(ECDSA_WITH_SHA384) {
            require_absent(a)?;
            return Ok(Self::Ecdsa(true));
        }
        if a.is(ID_ED25519) {
            require_absent(a)?;
            return Ok(Self::Ed25519);
        }
        if let Some(set) = MlDsaSet::of(a.algorithm) {
            require_absent(a)?;
            return Ok(Self::MlDsa(set));
        }
        if !a.is(ID_RSASSA_PSS) && rsa::pkcs1v15_hash_of(Oid(a.algorithm)).is_none() {
            return Err(Error::UnsupportedAlgorithm);
        }
        let identifier = rsa_parameters(a)?;
        let s = match rsa::signature_algorithm(&identifier) {
            Ok(s) => s,
            Err(e) => return Err(Error::RsaAlgorithm(e)),
        };
        if rsa_allowed(s) {
            Ok(Self::Rsa(s))
        } else {
            Err(Error::UnsupportedAlgorithm)
        }
    }
}

fn scheme(key: PublicKey<'_>, s: SignatureAlgorithm<'_>) -> Result<Scheme, Error> {
    match (key, s) {
        (PublicKey::Ec(Curve::P256, _), SignatureAlgorithm::Ecdsa(false)) => {
            Ok(Scheme::EcdsaP256Sha256)
        }
        (PublicKey::Ec(Curve::P256, _), SignatureAlgorithm::Ecdsa(true)) => {
            Ok(Scheme::EcdsaP256Sha384)
        }
        (PublicKey::Ec(Curve::P384, _), SignatureAlgorithm::Ecdsa(false)) => {
            Ok(Scheme::EcdsaP384Sha256)
        }
        (PublicKey::Ec(Curve::P384, _), SignatureAlgorithm::Ecdsa(true)) => {
            Ok(Scheme::EcdsaP384Sha384)
        }
        (PublicKey::Ed25519(_), SignatureAlgorithm::Ed25519) => Ok(Scheme::Ed25519),
        (PublicKey::MlDsa(MlDsaSet::MlDsa44, _), SignatureAlgorithm::MlDsa(MlDsaSet::MlDsa44)) => {
            Ok(Scheme::MlDsa44)
        }
        (PublicKey::MlDsa(MlDsaSet::MlDsa65, _), SignatureAlgorithm::MlDsa(MlDsaSet::MlDsa65)) => {
            Ok(Scheme::MlDsa65)
        }
        (PublicKey::MlDsa(MlDsaSet::MlDsa87, _), SignatureAlgorithm::MlDsa(MlDsaSet::MlDsa87)) => {
            Ok(Scheme::MlDsa87)
        }
        (PublicKey::Rsa(usage, _), SignatureAlgorithm::Rsa(sa)) => {
            match rsa::signature_allowed(&usage, &sa) {
                Ok(()) => Ok(rsa_scheme(sa)),
                Err(e) => Err(Error::RsaUse(e)),
            }
        }
        _ => Err(Error::AlgorithmMismatch),
    }
}

fn rsa_scheme(sa: rsa::SignatureAlgorithm<'_>) -> Scheme {
    match sa {
        rsa::SignatureAlgorithm::Pkcs1v15(HashId::Sha256) => Scheme::RsaPkcs1Sha256,
        rsa::SignatureAlgorithm::Pkcs1v15(HashId::Sha384) => Scheme::RsaPkcs1Sha384,
        rsa::SignatureAlgorithm::Pkcs1v15(_) => Scheme::RsaPkcs1Sha512,
        rsa::SignatureAlgorithm::Pss(p) => match p.hash {
            HashId::Sha256 => Scheme::RsaPssSha256,
            HashId::Sha384 => Scheme::RsaPssSha384,
            _ => Scheme::RsaPssSha512,
        },
    }
}

pub fn verify_signature<V: Verifier + ?Sized>(
    verifier: &V,
    key: &PublicKey<'_>,
    algorithm: &AlgorithmIdentifier<'_>,
    message: &[u8],
    value: &BitString<'_>,
) -> Result<(), Error> {
    let s = SignatureAlgorithm::decode(algorithm)?;
    let Some(octets) = value.octets() else {
        return Err(Error::BadSignature);
    };
    let scheme = scheme(*key, s)?;
    if verifier.verify(scheme, key.octets(), message, octets) {
        Ok(())
    } else {
        Err(Error::BadSignature)
    }
}
