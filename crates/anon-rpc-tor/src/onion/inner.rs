use alloc::vec::Vec;

use curve25519::{EdwardsPoint, FieldElement};

use crate::cert::{CertType, EdCert};
use crate::onion::keys::KEY_LEN;
use crate::onion::rules::{
    Item, Items, NetdocError, ObjectRule, Rule, Section, b64_array, parse_unsigned,
};

pub const INTRO_POINTS_MAX: usize = 20;
pub const PROTO_VERSION_MAX: u64 = 63;
pub const PROTO_NAME_CHARS_MAX: usize = 100;

const ED25519_KEY_TYPE: u8 = 1;
const CERT_TAG: &str = "ED25519 CERT";
const NTOR: &str = "ntor";
const CREATE2_NTOR: &str = "2";
const INTRO_AUTH_ED25519: &str = "ed25519";
const POW_V1: &str = "v1";
const KNOWN_PROTOCOLS: [&str; 13] = [
    "Link",
    "LinkAuth",
    "Relay",
    "DirCache",
    "HSDir",
    "HSIntro",
    "HSRend",
    "Desc",
    "Microdesc",
    "Cons",
    "Padding",
    "FlowCtrl",
    "Conflux",
];

const INTRODUCTION_POINT_KEYWORD: &str = "introduction-point";
const DOCUMENT: &[&str] = &[
    "create2-formats",
    "intro-auth-required",
    "single-onion-service",
    INTRODUCTION_POINT_KEYWORD,
    "onion-key",
    "auth-key",
    "enc-key",
    "enc-key-cert",
    "legacy-key",
    "legacy-key-cert",
    "pow-params",
    "flow-control",
    "proto",
];

const CREATE2_FORMATS: usize = 0;
const INTRO_AUTH_REQUIRED: usize = 1;
const SINGLE_ONION_SERVICE: usize = 2;
const POW_PARAMS: usize = 3;
const PROTO: usize = 4;
const FLOW_CONTROL: usize = 5;
static HEADER_RULES: [Rule; 6] = [
    Rule::new("create2-formats").required().args_min(1),
    Rule::new("intro-auth-required").args_min(1),
    Rule::new("single-onion-service"),
    Rule::new("pow-params")
        .args_min(1)
        .repeat()
        .object(ObjectRule::Optional),
    Rule::new("proto"),
    Rule::new("flow-control").args_min(2),
];

const INTRODUCTION_POINT: usize = 0;
const ONION_KEY: usize = 1;
const AUTH_KEY: usize = 2;
const ENC_KEY: usize = 3;
const ENC_KEY_CERT: usize = 4;
static INTRO_RULES: [Rule; 5] = [
    Rule::new(INTRODUCTION_POINT_KEYWORD).required().args_min(1),
    Rule::new("onion-key").required().repeat().args_min(2),
    Rule::new("auth-key")
        .required()
        .object(ObjectRule::Required),
    Rule::new("enc-key").required().repeat().args_min(2),
    Rule::new("enc-key-cert")
        .required()
        .object(ObjectRule::Required),
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntroPoint {
    pub link_specifiers: Vec<u8>,
    pub onion_key: [u8; KEY_LEN],
    pub auth_key: [u8; KEY_LEN],
    pub enc_key: [u8; KEY_LEN],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Inner {
    pub signing_key: [u8; KEY_LEN],
    pub expires_s: u64,
    pub single_onion_service: bool,
    pub sendme_inc: Option<u8>,
    pub intro_points: Vec<IntroPoint>,
    certs: Vec<Vec<u8>>,
}

struct Header {
    single_onion_service: bool,
    sendme_inc: Option<u8>,
}

pub(crate) struct Certified {
    pub(crate) subject: [u8; KEY_LEN],
    pub(crate) signer: [u8; KEY_LEN],
    pub(crate) expires_s: u64,
}

struct Collected {
    signing_key: Option<[u8; KEY_LEN]>,
    expires_s: Option<u64>,
    intro_points: Vec<IntroPoint>,
    certs: Vec<Vec<u8>>,
}

impl Inner {
    pub fn parse(text: &str) -> Result<Self, NetdocError> {
        let mut items = Items::new(text)?.peekable();
        let mut header = Section::new(&HEADER_RULES, DOCUMENT);
        // Bound: each pass consumes one item, and the text holds finitely many.
        while let Some(item) = items.next_if(|item| !starts_intro(item)) {
            header.add(item?)?;
        }
        header.finish()?;
        let header = Header::check(&header)?;
        let mut collected = Collected {
            signing_key: None,
            expires_s: None,
            intro_points: Vec::new(),
            certs: Vec::new(),
        };
        // Bound: each pass consumes at least the introduction-point item.
        while let Some(first) = items.next() {
            let mut section = Section::new(&INTRO_RULES, DOCUMENT);
            section.add(first?)?;
            // Bound: each pass consumes one item, and the text holds finitely many.
            while let Some(item) = items.next_if(|item| !starts_intro(item)) {
                section.add(item?)?;
            }
            section.finish()?;
            collected.intro_point(&section)?;
        }
        let signing_key = collected.signing_key.ok_or(NetdocError::MissingItem)?;
        let expires_s = collected.expires_s.ok_or(NetdocError::MissingItem)?;
        if collected.intro_points.is_empty() {
            return Err(NetdocError::MissingItem);
        }
        Ok(Self {
            signing_key,
            expires_s,
            single_onion_service: header.single_onion_service,
            sendme_inc: header.sendme_inc,
            intro_points: collected.intro_points,
            certs: collected.certs,
        })
    }

    pub fn certs_verify(&self) -> bool {
        self.certs.iter().all(|bytes| {
            EdCert::parse(bytes).is_ok_and(|cert| {
                cert.signed_with
                    .is_some_and(|signer| cert.verify(&signer, cert.expires_s()).is_ok())
            })
        })
    }
}

fn starts_intro(item: &Result<Item<'_>, NetdocError>) -> bool {
    item.as_ref()
        .is_ok_and(|item| item.keyword == INTRODUCTION_POINT_KEYWORD)
}

impl Header {
    fn check(header: &Section<'_, 6>) -> Result<Self, NetdocError> {
        if !header
            .required(CREATE2_FORMATS)?
            .args()
            .any(|arg| arg == CREATE2_NTOR)
        {
            return Err(NetdocError::BadArgument);
        }
        if let Some(item) = header.get(INTRO_AUTH_REQUIRED)
            && !item.args().any(|arg| arg == INTRO_AUTH_ED25519)
        {
            return Err(NetdocError::BadArgument);
        }
        let mut pow_v1 = false;
        for item in header.all(POW_PARAMS) {
            if item.required_arg(0)? == POW_V1 {
                if pow_v1 {
                    return Err(NetdocError::DuplicateItem);
                }
                pow_v1 = true;
            }
        }
        if let Some(item) = header.get(PROTO) {
            protocols_check(item.args).ok_or(NetdocError::BadArgument)?;
        }
        let sendme_inc = match header.get(FLOW_CONTROL) {
            None => None,
            Some(item) => {
                let inc = parse_unsigned(item.required_arg(1)?)
                    .and_then(|inc| u8::try_from(inc).ok())
                    .filter(|&inc| inc != 0)
                    .ok_or(NetdocError::BadArgument)?;
                version_mask(item.required_arg(0)?).ok_or(NetdocError::BadArgument)?;
                Some(inc)
            }
        };
        Ok(Self {
            single_onion_service: header.get(SINGLE_ONION_SERVICE).is_some(),
            sendme_inc,
        })
    }
}

impl Collected {
    fn intro_point(&mut self, section: &Section<'_, 5>) -> Result<(), NetdocError> {
        let link_specifiers = link_specifiers(section.required(INTRODUCTION_POINT)?)?;
        let onion_key = ntor_key(section, ONION_KEY)?;
        let auth_cert = section.required(AUTH_KEY)?.object_bytes(CERT_TAG)?;
        let auth = certified(&auth_cert, CertType::HsIpVSigning)?;
        self.signer(&auth)?;
        let enc_key = ntor_key(section, ENC_KEY)?;
        let enc_cert = section.required(ENC_KEY_CERT)?.object_bytes(CERT_TAG)?;
        let enc = certified(&enc_cert, CertType::HsIpCcSigning)?;
        if edwards_y(&enc_key) != Some(enc.subject) {
            return Err(NetdocError::BadObjectValue);
        }
        self.signer(&enc)?;
        self.certs.push(auth_cert);
        self.certs.push(enc_cert);
        if self.intro_points.len() < INTRO_POINTS_MAX {
            self.intro_points.push(IntroPoint {
                link_specifiers,
                onion_key,
                auth_key: auth.subject,
                enc_key,
            });
        }
        Ok(())
    }

    fn signer(&mut self, cert: &Certified) -> Result<(), NetdocError> {
        let expires_s = self
            .expires_s
            .map_or(cert.expires_s, |s| s.min(cert.expires_s));
        self.expires_s = Some(expires_s);
        match self.signing_key {
            Some(key) if key == cert.signer => Ok(()),
            Some(_) => Err(NetdocError::BadObjectValue),
            None => {
                point(&cert.signer)?;
                self.signing_key = Some(cert.signer);
                Ok(())
            }
        }
    }
}

fn link_specifiers(item: &Item<'_>) -> Result<Vec<u8>, NetdocError> {
    let bytes = ct_base64::decode_padding_optional(item.required_arg(0)?.as_bytes())
        .map_err(|_| NetdocError::BadArgument)?;
    let (&count, mut rest) = bytes.split_first().ok_or(NetdocError::BadArgument)?;
    for _ in 0..count {
        let [_, len, body @ ..] = rest else {
            return Err(NetdocError::BadArgument);
        };
        rest = body
            .get(usize::from(*len)..)
            .ok_or(NetdocError::BadArgument)?;
    }
    if !rest.is_empty() {
        return Err(NetdocError::BadArgument);
    }
    Ok(bytes)
}

fn ntor_key(section: &Section<'_, 5>, index: usize) -> Result<[u8; KEY_LEN], NetdocError> {
    let mut ntor = section.all(index).filter(|item| item.arg(0) == Some(NTOR));
    let (Some(item), None) = (ntor.next(), ntor.next()) else {
        return Err(NetdocError::MissingItem);
    };
    b64_array(item.required_arg(1)?)
}

pub(crate) fn certified(bytes: &[u8], cert_type: CertType) -> Result<Certified, NetdocError> {
    let cert = EdCert::parse(bytes)
        .and_then(|cert| cert.of_type(cert_type))
        .map_err(|_| NetdocError::BadObjectValue)?;
    let signer = cert.signed_with.ok_or(NetdocError::BadObjectValue)?;
    if cert.key_type != ED25519_KEY_TYPE {
        return Err(NetdocError::BadObjectValue);
    }
    point(&cert.certified)?;
    Ok(Certified {
        subject: cert.certified,
        signer,
        expires_s: cert.expires_s(),
    })
}

pub(crate) fn point(key: &[u8; KEY_LEN]) -> Result<(), NetdocError> {
    EdwardsPoint::decompress(key, false)
        .map(|_| ())
        .ok_or(NetdocError::BadObjectValue)
}

fn edwards_y(u: &[u8; KEY_LEN]) -> Option<[u8; KEY_LEN]> {
    let u = FieldElement::from_bytes(u);
    let denominator = u.add(&FieldElement::ONE);
    if denominator.is_zero().to_bool() {
        return None;
    }
    Some(
        u.sub(&FieldElement::ONE)
            .mul(&denominator.invert())
            .to_bytes(),
    )
}

fn protocols_check(text: &str) -> Option<()> {
    let mut known_seen = 0u16;
    let mut unknown: Vec<&str> = Vec::new();
    for entry in text.split(' ').filter(|entry| !entry.is_empty()) {
        let (name, versions) = entry.split_once('=')?;
        let mask = version_mask(versions)?;
        if let Some(index) = KNOWN_PROTOCOLS.iter().position(|known| *known == name) {
            let bit = 1u16 << index;
            if known_seen & bit != 0 {
                return None;
            }
            known_seen |= bit;
        } else {
            let valid = (1..=PROTO_NAME_CHARS_MAX).contains(&name.len())
                && name
                    .bytes()
                    .all(|byte| byte.is_ascii_alphanumeric() || byte == b'-');
            if !valid {
                return None;
            }
            if mask != 0 {
                unknown.push(name);
            }
        }
    }
    crate::order::sort_by_key(&mut unknown, |&name| name);
    if unknown.windows(2).any(|pair| pair.first() == pair.get(1)) {
        return None;
    }
    Some(())
}

fn version_mask(versions: &str) -> Option<u64> {
    if versions.is_empty() {
        return Some(0);
    }
    let mut supported = 0u64;
    for range in versions.split(',') {
        let (low, high) = range.split_once('-').unwrap_or((range, range));
        let low = strict_number(low)?;
        let high = strict_number(high)?;
        if low > PROTO_VERSION_MAX || high > PROTO_VERSION_MAX || low > high {
            return None;
        }
        let mask = (u64::MAX >> (PROTO_VERSION_MAX - high)) & (u64::MAX << low);
        if supported & mask != 0 {
            return None;
        }
        supported |= mask & !1;
    }
    Some(supported)
}

fn strict_number(text: &str) -> Option<u64> {
    if text.starts_with('0') || text.starts_with('+') {
        return None;
    }
    parse_unsigned(text)
}
