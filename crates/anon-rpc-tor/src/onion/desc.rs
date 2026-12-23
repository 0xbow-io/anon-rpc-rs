use alloc::string::String;
use alloc::vec::Vec;

use ct_base64::Alphabet;
use ct_choice::CtEq;
use keccak_kmac::{Sha3_256, Shake256};

use crate::cert::{CertType, ED25519_SIGNATURE_LEN, EdCert};
use crate::onion::inner::{Inner, IntroPoint, certified, point};
use crate::onion::keys::{Blinded, KEY_LEN};
pub use crate::onion::rules::NetdocError;
use crate::onion::rules::{Items, ObjectRule, Rule, Section, b64_array, parse_unsigned};

pub const DESC_LEN_MAX_DEFAULT: usize = 50_000;
pub const DESC_LEN_PARAM: &str = "HSV3MaxDescriptorSize";
pub const LIFETIME_MINUTES_MIN: u64 = 30;
pub const LIFETIME_MINUTES_MAX: u64 = 720;
pub const SENDME_INC_TOLERANCE: u8 = 1;
pub const FETCH_PATH_PREFIX: &str = "/tor/hs/3/";

const VERSION: &str = "3";
const AUTH_TYPE: &str = "x25519";
const MESSAGE_TAG: &str = "MESSAGE";
const CERT_TAG: &str = "ED25519 CERT";
const SIGNATURE_PREFIX: &[u8] = b"Tor onion service descriptor sig v3";
const SUPERENCRYPTED_CONSTANT: &[u8] = b"hsdir-superencrypted-data";
const ENCRYPTED_CONSTANT: &[u8] = b"hsdir-encrypted-data";
const SALT_LEN: usize = 16;
const MAC_LEN: usize = 32;
const MAC_KEY_LEN: usize = 32;
const MAC_KEY_LEN_U64: u64 = 32;
const SALT_LEN_U64: u64 = 16;
const IV_LEN: usize = 16;
const _: () = assert!(SALT_LEN as u64 == SALT_LEN_U64);
const _: () = assert!(MAC_KEY_LEN as u64 == MAC_KEY_LEN_U64);
const CLIENT_ID_LEN: usize = 8;
const CLIENT_IV_LEN: usize = 16;
const COOKIE_LEN: usize = 16;

const OUTER_DOCUMENT: &[&str] = &[];
const HS_DESCRIPTOR: usize = 0;
const DESCRIPTOR_LIFETIME: usize = 1;
const SIGNING_KEY_CERT: usize = 2;
const REVISION_COUNTER: usize = 3;
const SUPERENCRYPTED: usize = 4;
const SIGNATURE: usize = 5;
static OUTER_RULES: [Rule; 6] = [
    Rule::new("hs-descriptor").required().args_min(1),
    Rule::new("descriptor-lifetime").required().args_min(1),
    Rule::new("descriptor-signing-key-cert")
        .required()
        .object(ObjectRule::Required),
    Rule::new("revision-counter").required().args_min(1),
    Rule::new("superencrypted")
        .required()
        .object(ObjectRule::Required),
    Rule::new("signature").required().args_min(1),
];

const MIDDLE_DOCUMENT: &[&str] = &[];
const DESC_AUTH_TYPE: usize = 0;
const DESC_AUTH_EPHEMERAL_KEY: usize = 1;
const AUTH_CLIENT: usize = 2;
const ENCRYPTED: usize = 3;
static MIDDLE_RULES: [Rule; 4] = [
    Rule::new("desc-auth-type").required().args_min(1),
    Rule::new("desc-auth-ephemeral-key").required().args_min(1),
    Rule::new("auth-client").required().repeat().args_min(3),
    Rule::new("encrypted")
        .required()
        .object(ObjectRule::Required),
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DescError {
    TooLong,
    NotUtf8,
    OuterParsing(NetdocError),
    WrongBlindedKey,
    OuterValidation,
    DecryptionFailed,
    InnerParsing(NetdocError),
    MissingClientAuth,
    InnerValidation,
    OutsideValidityPeriod,
    ParameterMismatch,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Outer<'a> {
    pub lifetime_minutes: u16,
    pub revision: u64,
    pub blinded_key: [u8; KEY_LEN],
    pub signing_key: [u8; KEY_LEN],
    pub expires_s: u64,
    pub superencrypted: Vec<u8>,
    cert: Vec<u8>,
    signed: &'a str,
    signature: [u8; ED25519_SIGNATURE_LEN],
}

#[derive(Clone, Copy, Debug)]
pub struct VerifiedOuter<'o, 'a> {
    outer: &'o Outer<'a>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Middle {
    pub ephemeral_key: [u8; KEY_LEN],
    pub encrypted: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Descriptor {
    pub lifetime_minutes: u16,
    pub revision: u64,
    pub expires_s: u64,
    pub single_onion_service: bool,
    pub sendme_inc: Option<u8>,
    pub intro_points: Vec<IntroPoint>,
}

pub fn fetch_path(blinded_key: &[u8; KEY_LEN]) -> String {
    let mut path = String::from(FETCH_PATH_PREFIX);
    path.push_str(&ct_base64::encode(blinded_key, Alphabet::StandardUnpadded));
    path
}

impl<'a> Outer<'a> {
    pub fn parse(text: &'a str) -> Result<Self, NetdocError> {
        let mut section = Section::new(&OUTER_RULES, OUTER_DOCUMENT);
        let mut first = None;
        let mut last = None;
        for item in Items::new(text)? {
            let item = item?;
            first = first.or(Some(item));
            last = Some(item);
            section.add(item)?;
        }
        section.finish()?;
        let (Some(first), Some(last)) = (first, last) else {
            return Err(NetdocError::MissingItem);
        };
        if first.keyword != OUTER_RULES[HS_DESCRIPTOR].keyword {
            return Err(NetdocError::WrongFirstItem);
        }
        if last.keyword != OUTER_RULES[SIGNATURE].keyword {
            return Err(NetdocError::WrongLastItem);
        }
        let last_text = text
            .get(last.keyword_offset..=last.args_end)
            .ok_or(NetdocError::ExtraneousSpace)?;
        let doubled = last_text
            .as_bytes()
            .windows(2)
            .any(|pair| pair.iter().all(|&byte| byte == b' ' || byte == b'\t'));
        if doubled {
            return Err(NetdocError::ExtraneousSpace);
        }
        let signed = text
            .get(first.keyword_offset..last.keyword_offset)
            .ok_or(NetdocError::WrongLastItem)?;
        Self::fields(&section, signed)
    }

    fn fields(section: &Section<'a, 6>, signed: &'a str) -> Result<Self, NetdocError> {
        if section.required(HS_DESCRIPTOR)?.required_arg(0)? != VERSION {
            return Err(NetdocError::BadVersion);
        }
        let lifetime = parse_unsigned(section.required(DESCRIPTOR_LIFETIME)?.required_arg(0)?)
            .and_then(|minutes| u16::try_from(minutes).ok())
            .ok_or(NetdocError::BadArgument)?;
        if !(LIFETIME_MINUTES_MIN..=LIFETIME_MINUTES_MAX).contains(&u64::from(lifetime)) {
            return Err(NetdocError::BadArgument);
        }
        let cert = section.required(SIGNING_KEY_CERT)?.object_bytes(CERT_TAG)?;
        let certified = certified(&cert, CertType::BlindedIdVSigning)?;
        point(&certified.signer)?;
        let revision = parse_unsigned(section.required(REVISION_COUNTER)?.required_arg(0)?)
            .ok_or(NetdocError::BadArgument)?;
        let superencrypted = section
            .required(SUPERENCRYPTED)?
            .object_bytes(MESSAGE_TAG)?;
        let signature = b64_array(section.required(SIGNATURE)?.required_arg(0)?)?;
        Ok(Self {
            lifetime_minutes: lifetime,
            revision,
            blinded_key: certified.signer,
            signing_key: certified.subject,
            expires_s: certified.expires_s,
            superencrypted,
            cert,
            signed,
            signature,
        })
    }

    pub fn verify(&self) -> Option<VerifiedOuter<'_, 'a>> {
        let cert_ok = EdCert::parse(&self.cert)
            .is_ok_and(|cert| cert.verify(&self.blinded_key, cert.expires_s()).is_ok());
        let mut message = Vec::new();
        message.extend_from_slice(SIGNATURE_PREFIX);
        message.extend_from_slice(self.signed.as_bytes());
        let signature_ok =
            ed25519::verify_strict(&self.signing_key, &message, &self.signature).is_ok();
        let signature_ok = signature_ok || sim_canary!("client-onion-skip-desc-signature");
        (cert_ok && signature_ok).then_some(VerifiedOuter { outer: self })
    }
}

impl<'a> VerifiedOuter<'_, 'a> {
    pub fn outer(&self) -> &Outer<'a> {
        self.outer
    }

    pub fn decrypt(&self, subcredential: &[u8; KEY_LEN]) -> Option<Vec<u8>> {
        let layer = Layer {
            blinded_key: &self.outer.blinded_key,
            subcredential,
            revision: self.outer.revision,
        };
        let mut body = layer.decrypt(&self.outer.superencrypted, SUPERENCRYPTED_CONSTANT)?;
        let padding = body.iter().rev().take_while(|&&byte| byte == 0).count();
        body.truncate(body.len() - padding);
        if !body.ends_with(b"\n") {
            body.push(b'\n');
        }
        Some(body)
    }
}

impl Middle {
    pub fn parse(text: &str) -> Result<Self, NetdocError> {
        let mut section = Section::new(&MIDDLE_RULES, MIDDLE_DOCUMENT);
        for item in Items::new(text)? {
            section.add(item?)?;
        }
        section.finish()?;
        if section.required(DESC_AUTH_TYPE)?.required_arg(0)? != AUTH_TYPE {
            return Err(NetdocError::BadVersion);
        }
        let ephemeral_key = b64_array(section.required(DESC_AUTH_EPHEMERAL_KEY)?.required_arg(0)?)?;
        for item in section.all(AUTH_CLIENT) {
            b64_array::<CLIENT_ID_LEN>(item.required_arg(0)?)?;
            b64_array::<CLIENT_IV_LEN>(item.required_arg(1)?)?;
            b64_array::<COOKIE_LEN>(item.required_arg(2)?)?;
        }
        let encrypted = section.required(ENCRYPTED)?.object_bytes(MESSAGE_TAG)?;
        Ok(Self {
            ephemeral_key,
            encrypted,
        })
    }

    pub fn decrypt(
        &self,
        outer: VerifiedOuter<'_, '_>,
        subcredential: &[u8; KEY_LEN],
    ) -> Option<Vec<u8>> {
        let layer = Layer {
            blinded_key: &outer.outer.blinded_key,
            subcredential,
            revision: outer.outer.revision,
        };
        let mut body = layer.decrypt(&self.encrypted, ENCRYPTED_CONSTANT)?;
        if !body.ends_with(b"\n") {
            body.push(b'\n');
        }
        Some(body)
    }
}

struct Layer<'a> {
    blinded_key: &'a [u8; KEY_LEN],
    subcredential: &'a [u8; KEY_LEN],
    revision: u64,
}

impl Layer<'_> {
    fn decrypt(&self, data: &[u8], constant: &[u8]) -> Option<Vec<u8>> {
        let (salt, rest) = data.split_first_chunk::<SALT_LEN>()?;
        let (ciphertext, mac) = rest.split_last_chunk::<MAC_LEN>()?;
        let mut kdf = Shake256::new();
        kdf.update(self.blinded_key);
        kdf.update(self.subcredential);
        kdf.update(&self.revision.to_be_bytes());
        kdf.update(salt);
        kdf.update(constant);
        let mut stream = kdf.finalize();
        let mut key = [0u8; 32];
        let mut iv = [0u8; IV_LEN];
        let mut mac_key = [0u8; MAC_KEY_LEN];
        stream.squeeze(&mut key);
        stream.squeeze(&mut iv);
        stream.squeeze(&mut mac_key);
        let mut hash = Sha3_256::new();
        hash.update(&MAC_KEY_LEN_U64.to_be_bytes());
        hash.update(&mac_key);
        hash.update(&SALT_LEN_U64.to_be_bytes());
        hash.update(salt);
        hash.update(ciphertext);
        let expected = hash.finalize();
        mac_key.fill(0);
        if !expected.ct_eq(mac).to_bool() {
            key.fill(0);
            return None;
        }
        let mut body = ciphertext.to_vec();
        aes_gcm::ctr::Aes256Ctr::new(&key, &iv).apply(&mut body);
        key.fill(0);
        Some(body)
    }
}

pub fn decode(
    text: &[u8],
    blinded: &Blinded,
    now_s: u64,
    cc_sendme_inc: u8,
) -> Result<Descriptor, DescError> {
    decode_within(text, blinded, now_s, cc_sendme_inc, DESC_LEN_MAX_DEFAULT)
}

pub fn desc_len_max(param: Option<i32>) -> usize {
    param.map_or(DESC_LEN_MAX_DEFAULT, |value| {
        usize::try_from(value.max(1)).unwrap_or(DESC_LEN_MAX_DEFAULT)
    })
}

pub fn decode_within(
    text: &[u8],
    blinded: &Blinded,
    now_s: u64,
    cc_sendme_inc: u8,
    len_max: usize,
) -> Result<Descriptor, DescError> {
    assert!(len_max > 0);
    if text.len() > len_max {
        return Err(DescError::TooLong);
    }
    let text = core::str::from_utf8(text).map_err(|_| DescError::NotUtf8)?;
    let outer = Outer::parse(text).map_err(DescError::OuterParsing)?;
    if outer.blinded_key != blinded.key {
        return Err(DescError::WrongBlindedKey);
    }
    let verified = outer.verify().ok_or(DescError::OuterValidation)?;
    let inner = decrypt_inner(verified, &blinded.subcredential)?;
    if inner.signing_key != outer.signing_key {
        return Err(DescError::InnerValidation);
    }
    if !inner.certs_verify() {
        return Err(DescError::InnerValidation);
    }
    if now_s > outer.expires_s.min(inner.expires_s) {
        return Err(DescError::OutsideValidityPeriod);
    }
    if let Some(inc) = inner.sendme_inc
        && inc.abs_diff(cc_sendme_inc) > SENDME_INC_TOLERANCE
    {
        return Err(DescError::ParameterMismatch);
    }
    Ok(Descriptor {
        lifetime_minutes: outer.lifetime_minutes,
        revision: outer.revision,
        expires_s: outer.expires_s.min(inner.expires_s),
        single_onion_service: inner.single_onion_service,
        sendme_inc: inner.sendme_inc,
        intro_points: inner.intro_points,
    })
}

fn decrypt_inner(
    outer: VerifiedOuter<'_, '_>,
    subcredential: &[u8; KEY_LEN],
) -> Result<Inner, DescError> {
    let middle = outer
        .decrypt(subcredential)
        .ok_or(DescError::DecryptionFailed)?;
    let middle = core::str::from_utf8(&middle)
        .map_err(|_| DescError::InnerParsing(NetdocError::BadObjectValue))?;
    let middle = Middle::parse(middle).map_err(DescError::InnerParsing)?;
    let inner = middle
        .decrypt(outer, subcredential)
        .ok_or(DescError::MissingClientAuth)?;
    let inner = core::str::from_utf8(&inner)
        .map_err(|_| DescError::InnerParsing(NetdocError::BadObjectValue))?;
    Inner::parse(inner).map_err(DescError::InnerParsing)
}
