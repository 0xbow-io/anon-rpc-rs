use alloc::string::String;
use alloc::vec::Vec;

use ct_base64::Alphabet;
use ct_choice::CtEq;
use keccak_kmac::{Sha3_256, Shake256};

use crate::cert::{CertType, ED25519_SIGNATURE_LEN, EdCert};
use crate::onion::inner::{Inner, IntroPoint, certified, point};
use crate::onion::keys::{Blinded, KEY_LEN};
pub use crate::onion::rules::NetdocError;
use crate::onion::rules::{Item, Items, ObjectRule, Rule, Section, b64_array, parse_unsigned};

pub const DESC_LEN_MAX_DEFAULT: usize = 50_000;
pub const DESC_LEN_PARAM: &str = "HSV3MaxDescriptorSize";
pub const LIFETIME_MINUTES_MIN: u64 = 30;
pub const LIFETIME_MINUTES_MAX: u64 = 720;
pub const SENDME_INC_TOLERANCE: u8 = 1;
pub const FETCH_PATH_PREFIX: &str = "/tor/hs/3/";
const FETCH_PATH_LEN: usize = FETCH_PATH_PREFIX.len() + KEY_LEN.div_ceil(3) * 4 - 1;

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

const HS_DESCRIPTOR: usize = 0;
const DESCRIPTOR_LIFETIME: usize = 1;
const SIGNING_KEY_CERT: usize = 2;
const REVISION_COUNTER: usize = 3;
const SUPERENCRYPTED: usize = 4;
const SIGNATURE: usize = 5;
const HS_DESCRIPTOR_KEYWORD: &str = "hs-descriptor";
const SIGNATURE_KEYWORD: &str = "signature";
const OUTER_RULES: [Rule; 6] = [
    Rule::new().required().args_min(1),
    Rule::new().required().args_min(1),
    Rule::new().required().object(ObjectRule::Required),
    Rule::new().required().args_min(1),
    Rule::new().required().object(ObjectRule::Required),
    Rule::new().required().args_min(1),
];

fn outer_index(keyword: &str) -> Option<usize> {
    match keyword {
        HS_DESCRIPTOR_KEYWORD => Some(HS_DESCRIPTOR),
        "descriptor-lifetime" => Some(DESCRIPTOR_LIFETIME),
        "descriptor-signing-key-cert" => Some(SIGNING_KEY_CERT),
        "revision-counter" => Some(REVISION_COUNTER),
        "superencrypted" => Some(SUPERENCRYPTED),
        SIGNATURE_KEYWORD => Some(SIGNATURE),
        _ => None,
    }
}

const DESC_AUTH_TYPE: usize = 0;
const DESC_AUTH_EPHEMERAL_KEY: usize = 1;
const AUTH_CLIENT: usize = 2;
const ENCRYPTED: usize = 3;
const MIDDLE_RULES: [Rule; 4] = [
    Rule::new().required().args_min(1),
    Rule::new().required().args_min(1),
    Rule::new().required().repeat().args_min(3),
    Rule::new().required().object(ObjectRule::Required),
];

fn middle_index(keyword: &str) -> Option<usize> {
    match keyword {
        "desc-auth-type" => Some(DESC_AUTH_TYPE),
        "desc-auth-ephemeral-key" => Some(DESC_AUTH_EPHEMERAL_KEY),
        "auth-client" => Some(AUTH_CLIENT),
        "encrypted" => Some(ENCRYPTED),
        _ => None,
    }
}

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
    let mut path = String::with_capacity(FETCH_PATH_LEN);
    path.push_str(FETCH_PATH_PREFIX);
    path.push_str(&base64_unpadded(blinded_key));
    path
}

impl<'a> Outer<'a> {
    pub fn parse(text: &'a str) -> Result<Self, NetdocError> {
        let mut section = Section::new(OUTER_RULES);
        let Some((first, last)) = read_outer(text, &mut section)? else {
            return Err(NetdocError::MissingItem);
        };
        if *first.keyword(text) != *HS_DESCRIPTOR_KEYWORD {
            return Err(NetdocError::WrongFirstItem);
        }
        if *last.keyword(text) != *SIGNATURE_KEYWORD {
            return Err(NetdocError::WrongLastItem);
        }
        let last_text = text
            .get(last.keyword.start..=last.args.end)
            .ok_or(NetdocError::ExtraneousSpace)?;
        if doubled_space(last_text.as_bytes()) {
            return Err(NetdocError::ExtraneousSpace);
        }
        let signed = text
            .get(first.keyword.start..last.keyword.start)
            .ok_or(NetdocError::WrongLastItem)?;
        Self::fields(text, &section, signed)
    }

    fn fields(text: &str, section: &Section<6>, signed: &'a str) -> Result<Self, NetdocError> {
        if *section.required(HS_DESCRIPTOR)?.required_arg(text, 0)? != *VERSION {
            return Err(NetdocError::BadVersion);
        }
        let minutes = parse_unsigned(
            section
                .required(DESCRIPTOR_LIFETIME)?
                .required_arg(text, 0)?,
        );
        let Some(minutes) = minutes else {
            return Err(NetdocError::BadArgument);
        };
        let Ok(lifetime) = u16::try_from(minutes) else {
            return Err(NetdocError::BadArgument);
        };
        if !(LIFETIME_MINUTES_MIN..=LIFETIME_MINUTES_MAX).contains(&u64::from(lifetime)) {
            return Err(NetdocError::BadArgument);
        }
        let cert = section
            .required(SIGNING_KEY_CERT)?
            .object_bytes(text, CERT_TAG)?;
        let certified = certified(&cert, CertType::BlindedIdVSigning)?;
        point(&certified.signer)?;
        let revision = parse_unsigned(section.required(REVISION_COUNTER)?.required_arg(text, 0)?)
            .ok_or(NetdocError::BadArgument)?;
        let superencrypted = section
            .required(SUPERENCRYPTED)?
            .object_bytes(text, MESSAGE_TAG)?;
        let signature = b64_array(section.required(SIGNATURE)?.required_arg(text, 0)?)?;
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
        let len = zero_padding_start(&body);
        body.truncate(len);
        if !body.ends_with(b"\n") {
            body.push(b'\n');
        }
        Some(body)
    }
}

impl Middle {
    pub fn parse(text: &str) -> Result<Self, NetdocError> {
        let mut section = Section::new(MIDDLE_RULES);
        let auth_client = read_middle(text, &mut section)?;
        if *section.required(DESC_AUTH_TYPE)?.required_arg(text, 0)? != *AUTH_TYPE {
            return Err(NetdocError::BadVersion);
        }
        let ephemeral_key = b64_array(
            section
                .required(DESC_AUTH_EPHEMERAL_KEY)?
                .required_arg(text, 0)?,
        )?;
        if let Some(error) = auth_client {
            return Err(error);
        }
        let encrypted = section
            .required(ENCRYPTED)?
            .object_bytes(text, MESSAGE_TAG)?;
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

fn read_outer(text: &str, section: &mut Section<6>) -> Result<Option<(Item, Item)>, NetdocError> {
    let mut items = Items::new(text)?;
    let mut ends: Option<(Item, Item)> = None;
    // Bound: each pass consumes one item, and the text holds finitely many.
    loop {
        let Some(item) = items.next_item() else {
            section.finish()?;
            return Ok(ends);
        };
        let item = item?;
        ends = match ends {
            Some((first, _)) => Some((first, item)),
            None => Some((item, item)),
        };
        section.add(text, outer_index(item.keyword(text)), false, item)?;
    }
}

fn read_middle(text: &str, section: &mut Section<4>) -> Result<Option<NetdocError>, NetdocError> {
    let mut items = Items::new(text)?;
    let mut auth_client = None;
    // Bound: each pass consumes one item, and the text holds finitely many.
    loop {
        let Some(item) = items.next_item() else {
            section.finish()?;
            return Ok(auth_client);
        };
        let item = item?;
        let index = middle_index(item.keyword(text));
        section.add(text, index, false, item)?;
        if index == Some(AUTH_CLIENT) && auth_client.is_none() {
            auth_client = auth_client_check(text, item).err();
        }
    }
}

fn auth_client_check(text: &str, item: Item) -> Result<(), NetdocError> {
    b64_array::<CLIENT_ID_LEN>(item.required_arg(text, 0)?)?;
    b64_array::<CLIENT_IV_LEN>(item.required_arg(text, 1)?)?;
    b64_array::<COOKIE_LEN>(item.required_arg(text, 2)?)?;
    Ok(())
}

fn zero_padding_start(bytes: &[u8]) -> usize {
    let mut len = bytes.len();
    // Bound: each pass moves back one byte of `bytes`.
    while len > 0 && bytes.get(len - 1).copied() == Some(0) {
        len -= 1;
    }
    len
}

fn doubled_space(bytes: &[u8]) -> bool {
    let mut doubled = false;
    let mut at = 1;
    // Bound: each pass moves past one byte of `bytes`.
    while at < bytes.len() && !doubled {
        let first = bytes.get(at - 1).copied().unwrap_or(0);
        let second = bytes.get(at).copied().unwrap_or(0);
        doubled = is_space(first) && is_space(second);
        at += 1;
    }
    doubled
}

fn is_space(byte: u8) -> bool {
    byte == b' ' || byte == b'\t'
}

fn base64_unpadded(bytes: &[u8]) -> String {
    ct_base64::encode(bytes, Alphabet::StandardUnpadded)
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
        if !expected.as_slice().ct_eq(mac.as_slice()).to_bool() {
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
    let Ok(text) = core::str::from_utf8(text) else {
        return Err(DescError::NotUtf8);
    };
    let outer = match Outer::parse(text) {
        Ok(outer) => outer,
        Err(error) => return Err(DescError::OuterParsing(error)),
    };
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
    let Ok(middle) = core::str::from_utf8(&middle) else {
        return Err(DescError::InnerParsing(NetdocError::BadObjectValue));
    };
    let middle = match Middle::parse(middle) {
        Ok(middle) => middle,
        Err(error) => return Err(DescError::InnerParsing(error)),
    };
    let inner = middle
        .decrypt(outer, subcredential)
        .ok_or(DescError::MissingClientAuth)?;
    let Ok(inner) = core::str::from_utf8(&inner) else {
        return Err(DescError::InnerParsing(NetdocError::BadObjectValue));
    };
    match Inner::parse(inner) {
        Ok(inner) => Ok(inner),
        Err(error) => Err(DescError::InnerParsing(error)),
    }
}
