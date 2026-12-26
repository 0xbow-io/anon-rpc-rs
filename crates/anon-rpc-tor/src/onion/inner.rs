use alloc::vec::Vec;

use curve25519::{EdwardsPoint, FieldElement};

use crate::cert::{CertType, EdCert};
use crate::onion::keys::KEY_LEN;
use crate::onion::rules::{
    Item, Items, NetdocError, ObjectRule, Rule, Section, Span, b64_array, byte_at, parse_unsigned,
    word_span,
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
const INTRODUCTION_POINT_KEYWORD: &str = "introduction-point";

fn listed(keyword: &str) -> bool {
    matches!(
        keyword,
        "create2-formats"
            | "intro-auth-required"
            | "single-onion-service"
            | INTRODUCTION_POINT_KEYWORD
            | "onion-key"
            | "auth-key"
            | "enc-key"
            | "enc-key-cert"
            | "legacy-key"
            | "legacy-key-cert"
            | "pow-params"
            | "flow-control"
            | "proto"
    )
}

fn known_protocol(name: &str) -> Option<u16> {
    match name {
        "Link" => Some(0),
        "LinkAuth" => Some(1),
        "Relay" => Some(2),
        "DirCache" => Some(3),
        "HSDir" => Some(4),
        "HSIntro" => Some(5),
        "HSRend" => Some(6),
        "Desc" => Some(7),
        "Microdesc" => Some(8),
        "Cons" => Some(9),
        "Padding" => Some(10),
        "FlowCtrl" => Some(11),
        "Conflux" => Some(12),
        _ => None,
    }
}

const CREATE2_FORMATS: usize = 0;
const INTRO_AUTH_REQUIRED: usize = 1;
const SINGLE_ONION_SERVICE: usize = 2;
const POW_PARAMS: usize = 3;
const PROTO: usize = 4;
const FLOW_CONTROL: usize = 5;
const HEADER_RULES: [Rule; 6] = [
    Rule::new().required().args_min(1),
    Rule::new().args_min(1),
    Rule::new(),
    Rule::new()
        .args_min(1)
        .repeat()
        .object(ObjectRule::Optional),
    Rule::new(),
    Rule::new().args_min(2),
];

fn header_index(keyword: &str) -> Option<usize> {
    match keyword {
        "create2-formats" => Some(CREATE2_FORMATS),
        "intro-auth-required" => Some(INTRO_AUTH_REQUIRED),
        "single-onion-service" => Some(SINGLE_ONION_SERVICE),
        "pow-params" => Some(POW_PARAMS),
        "proto" => Some(PROTO),
        "flow-control" => Some(FLOW_CONTROL),
        _ => None,
    }
}

const INTRODUCTION_POINT: usize = 0;
const ONION_KEY: usize = 1;
const AUTH_KEY: usize = 2;
const ENC_KEY: usize = 3;
const ENC_KEY_CERT: usize = 4;
const INTRO_RULES: [Rule; 5] = [
    Rule::new().required().args_min(1),
    Rule::new().required().repeat().args_min(2),
    Rule::new().required().object(ObjectRule::Required),
    Rule::new().required().repeat().args_min(2),
    Rule::new().required().object(ObjectRule::Required),
];

fn intro_index(keyword: &str) -> Option<usize> {
    match keyword {
        INTRODUCTION_POINT_KEYWORD => Some(INTRODUCTION_POINT),
        "onion-key" => Some(ONION_KEY),
        "auth-key" => Some(AUTH_KEY),
        "enc-key" => Some(ENC_KEY),
        "enc-key-cert" => Some(ENC_KEY_CERT),
        _ => None,
    }
}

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

struct Pow {
    v1: bool,
    error: Option<NetdocError>,
}

#[derive(Clone, Copy)]
struct Ntor {
    first: Option<Item>,
    many: bool,
}

impl Ntor {
    fn see(&mut self, text: &str, item: Item) {
        if item.arg_is(text, 0, NTOR) {
            if self.first.is_some() {
                self.many = true;
            } else {
                self.first = Some(item);
            }
        }
    }

    fn key(&self, text: &str) -> Result<[u8; KEY_LEN], NetdocError> {
        if self.many {
            return Err(NetdocError::MissingItem);
        }
        match self.first {
            Some(item) => b64_array(item.required_arg(text, 1)?),
            None => Err(NetdocError::MissingItem),
        }
    }
}

struct Intro {
    section: Section<5>,
    onion_key: Ntor,
    enc: Ntor,
}

impl Intro {
    fn add(&mut self, text: &str, item: Item) -> Result<(), NetdocError> {
        let keyword = item.keyword(text);
        let index = intro_index(keyword);
        self.section.add(text, index, listed(keyword), item)?;
        if index == Some(ONION_KEY) {
            self.onion_key.see(text, item);
        }
        if index == Some(ENC_KEY) {
            self.enc.see(text, item);
        }
        Ok(())
    }
}

struct Parser {
    header: Section<6>,
    pow: Pow,
    checked: Option<Header>,
    intro: Option<Intro>,
    collected: Collected,
}

impl Parser {
    fn item(&mut self, text: &str, item: Item) -> Result<(), NetdocError> {
        if *item.keyword(text) != *INTRODUCTION_POINT_KEYWORD {
            return match &mut self.intro {
                None => self.header_item(text, item),
                Some(intro) => intro.add(text, item),
            };
        }
        self.close(text)?;
        let empty = Ntor {
            first: None,
            many: false,
        };
        let mut intro = Intro {
            section: Section::new(INTRO_RULES),
            onion_key: empty,
            enc: empty,
        };
        intro.add(text, item)?;
        self.intro = Some(intro);
        Ok(())
    }

    fn header_item(&mut self, text: &str, item: Item) -> Result<(), NetdocError> {
        let keyword = item.keyword(text);
        let index = header_index(keyword);
        self.header.add(text, index, listed(keyword), item)?;
        if index == Some(POW_PARAMS) && self.pow.error.is_none() {
            match item.required_arg(text, 0) {
                Err(error) => self.pow.error = Some(error),
                Ok(arg) => {
                    if *arg == *POW_V1 {
                        if self.pow.v1 {
                            self.pow.error = Some(NetdocError::DuplicateItem);
                        }
                        self.pow.v1 = true;
                    }
                }
            }
        }
        Ok(())
    }

    fn close(&mut self, text: &str) -> Result<(), NetdocError> {
        match self.intro.take() {
            None => {
                self.header.finish()?;
                self.checked = Some(Header::check(text, &self.header, self.pow.error)?);
                Ok(())
            }
            Some(intro) => {
                intro.section.finish()?;
                self.collected.intro_point(text, &intro)
            }
        }
    }

    fn finish(mut self, text: &str) -> Result<Inner, NetdocError> {
        self.close(text)?;
        let header = self.checked.ok_or(NetdocError::MissingItem)?;
        let collected = self.collected;
        let signing_key = collected.signing_key.ok_or(NetdocError::MissingItem)?;
        let expires_s = collected.expires_s.ok_or(NetdocError::MissingItem)?;
        if collected.intro_points.is_empty() {
            return Err(NetdocError::MissingItem);
        }
        Ok(Inner {
            signing_key,
            expires_s,
            single_onion_service: header.single_onion_service,
            sendme_inc: header.sendme_inc,
            intro_points: collected.intro_points,
            certs: collected.certs,
        })
    }
}

impl Inner {
    pub fn parse(text: &str) -> Result<Self, NetdocError> {
        let mut items = Items::new(text)?;
        let mut parser = Parser {
            header: Section::new(HEADER_RULES),
            pow: Pow {
                v1: false,
                error: None,
            },
            checked: None,
            intro: None,
            collected: Collected {
                signing_key: None,
                expires_s: None,
                intro_points: Vec::new(),
                certs: Vec::new(),
            },
        };
        // Bound: each pass consumes one item, and the text holds finitely many.
        loop {
            match items.next_item() {
                None => return parser.finish(text),
                Some(item) => parser.item(text, item?)?,
            }
        }
    }

    pub fn certs_verify(&self) -> bool {
        let mut index = 0;
        // Bound: each pass checks one of `certs`.
        loop {
            let Some(bytes) = self.certs.get(index) else {
                return true;
            };
            if !cert_verifies(bytes) {
                return false;
            }
            index += 1;
        }
    }
}

fn cert_verifies(bytes: &[u8]) -> bool {
    match EdCert::parse(bytes) {
        Ok(cert) => match cert.signed_with {
            Some(signer) => cert.verify(&signer, cert.expires_s()).is_ok(),
            None => false,
        },
        Err(_) => false,
    }
}

impl Header {
    fn check(
        text: &str,
        header: &Section<6>,
        pow: Option<NetdocError>,
    ) -> Result<Self, NetdocError> {
        if !header
            .required(CREATE2_FORMATS)?
            .has_arg(text, CREATE2_NTOR)
        {
            return Err(NetdocError::BadArgument);
        }
        if let Some(item) = header.get(INTRO_AUTH_REQUIRED)
            && !item.has_arg(text, INTRO_AUTH_ED25519)
        {
            return Err(NetdocError::BadArgument);
        }
        if let Some(error) = pow {
            return Err(error);
        }
        if let Some(item) = header.get(PROTO) {
            protocols_check(item.args.of(text)).ok_or(NetdocError::BadArgument)?;
        }
        let sendme_inc = match header.get(FLOW_CONTROL) {
            None => None,
            Some(item) => Some(flow_control(text, item)?),
        };
        Ok(Self {
            single_onion_service: header.get(SINGLE_ONION_SERVICE).is_some(),
            sendme_inc,
        })
    }
}

fn flow_control(text: &str, item: Item) -> Result<u8, NetdocError> {
    let inc = parse_unsigned(item.required_arg(text, 1)?)
        .and_then(|inc| u8::try_from(inc).ok())
        .filter(|&inc| inc != 0)
        .ok_or(NetdocError::BadArgument)?;
    version_mask(item.required_arg(text, 0)?).ok_or(NetdocError::BadArgument)?;
    Ok(inc)
}

impl Collected {
    fn intro_point(&mut self, text: &str, intro: &Intro) -> Result<(), NetdocError> {
        let section = &intro.section;
        let link_specifiers = link_specifiers(text, section.required(INTRODUCTION_POINT)?)?;
        let onion_key = intro.onion_key.key(text)?;
        let auth_cert = section.required(AUTH_KEY)?.object_bytes(text, CERT_TAG)?;
        let auth = certified(&auth_cert, CertType::HsIpVSigning)?;
        self.signer(&auth)?;
        let enc_key = intro.enc.key(text)?;
        let enc_cert = section
            .required(ENC_KEY_CERT)?
            .object_bytes(text, CERT_TAG)?;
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

fn link_specifiers(text: &str, item: Item) -> Result<Vec<u8>, NetdocError> {
    let bytes = ct_base64::decode_padding_optional(item.required_arg(text, 0)?.as_bytes())
        .map_err(|_| NetdocError::BadArgument)?;
    if link_specifiers_ok(&bytes) {
        Ok(bytes)
    } else {
        Err(NetdocError::BadArgument)
    }
}

fn link_specifiers_ok(bytes: &[u8]) -> bool {
    let Some(&count) = bytes.first() else {
        return false;
    };
    let mut at = 1;
    let mut left = count;
    // Bound: each pass reads one of the `count` link specifiers, at most 255.
    while left > 0 && at < bytes.len() {
        at += 2 + usize::from(byte_at(bytes, at + 1));
        left -= 1;
    }
    left == 0 && at == bytes.len()
}

pub(crate) fn certified(bytes: &[u8], cert_type: CertType) -> Result<Certified, NetdocError> {
    let Ok(cert) = EdCert::parse(bytes) else {
        return Err(NetdocError::BadObjectValue);
    };
    let Ok(cert) = cert.of_type(cert_type) else {
        return Err(NetdocError::BadObjectValue);
    };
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

fn byte_from(bytes: &[u8], from: usize, wanted: u8) -> usize {
    let mut at = from;
    // Bound: each pass moves past one byte of `bytes`.
    while at < bytes.len() && byte_at(bytes, at) != wanted {
        at += 1;
    }
    at
}

fn protocol_name_ok(name: &[u8]) -> bool {
    let mut at = 0;
    // Bound: each pass moves past one byte of `name`.
    while at < name.len()
        && (byte_at(name, at).is_ascii_alphanumeric() || byte_at(name, at) == b'-')
    {
        at += 1;
    }
    !name.is_empty() && name.len() <= PROTO_NAME_CHARS_MAX && at == name.len()
}

fn protocols_check(text: &str) -> Option<()> {
    let bytes = text.as_bytes();
    let mut at = 0;
    let mut known_seen = 0u16;
    let mut unknown: Vec<Span> = Vec::new();
    // Bound: each pass takes one word of `text`.
    loop {
        let entry = word_span(bytes, at, false);
        if entry.start == entry.end {
            return if names_distinct(text, &unknown) {
                Some(())
            } else {
                None
            };
        }
        at = entry.end;
        let (seen, unknown_len) = protocol_entry(entry.of(text), known_seen)?;
        known_seen = seen;
        if let Some(len) = unknown_len {
            unknown.push(Span {
                start: entry.start,
                end: entry.start + len,
            });
        }
    }
}

fn protocol_entry(entry: &str, known_seen: u16) -> Option<(u16, Option<usize>)> {
    let equals = byte_from(entry.as_bytes(), 0, b'=');
    let name = entry.get(..equals)?;
    let versions = entry.get(equals + 1..)?;
    let mask = version_mask(versions)?;
    if let Some(index) = known_protocol(name) {
        let bit = 1u16 << index;
        if known_seen & bit != 0 {
            return None;
        }
        return Some((known_seen | bit, None));
    }
    if !protocol_name_ok(name.as_bytes()) {
        return None;
    }
    Some((known_seen, if mask != 0 { Some(name.len()) } else { None }))
}

fn names_distinct(text: &str, spans: &[Span]) -> bool {
    let mut names: Vec<&str> = spans.iter().map(|span| span.of(text)).collect();
    crate::order::sort_by_key(&mut names, |&name| name);
    !names.windows(2).any(|pair| pair.first() == pair.get(1))
}

fn version_mask(versions: &str) -> Option<u64> {
    if versions.is_empty() {
        return Some(0);
    }
    let bytes = versions.as_bytes();
    let mut supported = 0u64;
    let mut start = 0;
    // Bound: each pass reads one comma-separated range of `versions`.
    loop {
        let end = byte_from(bytes, start, b',');
        supported = range_mask(versions.get(start..end)?, supported)?;
        if end >= bytes.len() {
            return Some(supported);
        }
        start = end + 1;
    }
}

fn range_mask(range: &str, supported: u64) -> Option<u64> {
    let dash = byte_from(range.as_bytes(), 0, b'-');
    let (low, high) = if dash < range.len() {
        (range.get(..dash)?, range.get(dash + 1..)?)
    } else {
        (range, range)
    };
    let low = strict_number(low)?;
    let high = strict_number(high)?;
    if low > PROTO_VERSION_MAX || high > PROTO_VERSION_MAX || low > high {
        return None;
    }
    let mask = (u64::MAX >> (PROTO_VERSION_MAX - high)) & (u64::MAX << low);
    if supported & mask != 0 {
        return None;
    }
    Some(supported | (mask & !1))
}

fn strict_number(text: &str) -> Option<u64> {
    if matches!(text.as_bytes().first().copied(), Some(b'0' | b'+')) {
        return None;
    }
    parse_unsigned(text)
}
