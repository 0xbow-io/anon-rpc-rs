use alloc::vec::Vec;

use super::args::{
    Arguments, Pieces, b64_fixed, b64_unpadded_fixed, byte_from, each_arg, next, no_object, split,
};
use super::der::RsaPublicKey;
use super::lex::{
    Args, Documents, Item, Lexer, Netdoc, Section, has_prefix, parse_single, section,
};
use super::{DOCUMENTS_LEN_MAX, FAMILY_IDS_MAX, PORT_RANGES_MAX, ParseError};

const INTRO: &str = "onion-key";
const KEY_LABEL: &str = "RSA PUBLIC KEY";
const ED25519_PREFIX: &str = "ed25519:";
const KEY_LEN: usize = 32;
pub const MD_DIGEST_LEN: usize = 32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FamilyId<'a> {
    Ed25519([u8; KEY_LEN]),
    Unrecognized(&'a str),
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PortPolicy {
    allowed: Vec<(u16, u16)>,
}

impl PortPolicy {
    pub fn allows(&self, port: u16) -> bool {
        self.allowed
            .binary_search_by(|(low, high)| {
                if *high < port {
                    core::cmp::Ordering::Less
                } else if *low > port {
                    core::cmp::Ordering::Greater
                } else {
                    core::cmp::Ordering::Equal
                }
            })
            .is_ok()
    }

    pub fn allowed(&self) -> &[(u16, u16)] {
        &self.allowed
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Microdesc<'a> {
    pub has_tap_onion_key: bool,
    pub ntor_onion_key: [u8; KEY_LEN],
    pub family_ids: Vec<FamilyId<'a>>,
    pub ipv4_policy: PortPolicy,
    pub ipv6_policy: PortPolicy,
    pub ed25519_id: [u8; KEY_LEN],
}

impl<'a> Microdesc<'a> {
    pub fn parse(text: &'a str) -> Result<Self, ParseError> {
        parse_single(text, DOCUMENTS_LEN_MAX)
    }
}

impl<'a> Netdoc<'a> for Microdesc<'a> {
    fn is_intro(keyword: &str) -> bool {
        keyword == INTRO
    }

    fn parse_document(lexer: &mut Lexer<'a>) -> Result<Self, ParseError> {
        parse_document(lexer)
    }
}

pub fn microdescs(text: &str) -> Documents<'_, Microdesc<'_>> {
    Documents::new(text)
}

pub fn microdesc_digest(text: &str) -> [u8; MD_DIGEST_LEN] {
    sha2_hmac::sha256(text.as_bytes())
}

#[derive(Default)]
struct Fields<'a> {
    ntor_onion_key: Option<[u8; KEY_LEN]>,
    family_ids: Option<Vec<FamilyId<'a>>>,
    ipv4_policy: Option<PortPolicy>,
    ipv6_policy: Option<PortPolicy>,
    ed25519_id: Option<[u8; KEY_LEN]>,
}

fn once<T>(slot: &mut Option<T>, value: T, keyword: &'static str) -> Result<(), ParseError> {
    if slot.is_some() {
        return Err(ParseError::RepeatedItem(keyword));
    }
    *slot = Some(value);
    Ok(())
}

fn parse_document<'a>(lexer: &mut Lexer<'a>) -> Result<Microdesc<'a>, ParseError> {
    let intro = lexer.next_item()?.ok_or(ParseError::EmptyDocument)?;
    if intro.keyword != INTRO {
        return Err(ParseError::WrongDocumentType);
    }
    let has_tap_onion_key = match intro.object {
        None => false,
        Some(object) => {
            if object.label != KEY_LABEL {
                return Err(ParseError::ObjectLabel("onion-key"));
            }
            if RsaPublicKey::from_object(object.data).is_none() {
                return Err(ParseError::ObjectData("onion-key"));
            }
            true
        }
    };
    let mut fields = Fields::default();
    section(lexer, &mut fields)?;
    let Some(ntor_onion_key) = fields.ntor_onion_key else {
        return Err(ParseError::MissingItem("ntor-onion-key"));
    };
    let Some(ed25519_id) = fields.ed25519_id else {
        return Err(ParseError::MissingItem("id"));
    };
    Ok(Microdesc {
        has_tap_onion_key,
        ntor_onion_key,
        family_ids: or_default(fields.family_ids),
        ipv4_policy: or_default(fields.ipv4_policy),
        ipv6_policy: or_default(fields.ipv6_policy),
        ed25519_id,
    })
}

#[expect(
    clippy::manual_unwrap_or_default,
    reason = "Aeneas takes a match, not a combinator"
)]
fn or_default<T: Default>(slot: Option<T>) -> T {
    match slot {
        Some(value) => value,
        None => T::default(),
    }
}

impl<'a> Section<'a> for Fields<'a> {
    fn stops_at(&self, keyword: &str) -> bool {
        keyword == INTRO
    }

    fn item(&mut self, item: Item<'a>) -> Result<(), ParseError> {
        let mut values = item.args();
        match item.keyword {
            "ntor-onion-key" => {
                let key = b64_fixed(next(&mut values, "ntor-onion-key")?)
                    .ok_or(ParseError::InvalidArgument("ntor-onion-key"))?;
                once(&mut self.ntor_onion_key, key, "ntor-onion-key")?;
            }
            "family-ids" => {
                let ids = family_ids(&mut values)?;
                once(&mut self.family_ids, ids, "family-ids")?;
            }
            "p" => once(&mut self.ipv4_policy, port_policy(&mut values, "p")?, "p")?,
            "p6" => once(&mut self.ipv6_policy, port_policy(&mut values, "p6")?, "p6")?,
            "id" => {
                if next(&mut values, "id")? != "ed25519" {
                    return Err(ParseError::InvalidArgument("id"));
                }
                let key =
                    b64_fixed(next(&mut values, "id")?).ok_or(ParseError::InvalidArgument("id"))?;
                once(&mut self.ed25519_id, key, "id")?;
            }
            _ => return Ok(()),
        }
        no_object(item, "microdescriptor")
    }
}

struct FamilyIds<'a> {
    ids: Vec<FamilyId<'a>>,
}

impl<'a> Arguments<'a> for FamilyIds<'a> {
    fn argument(&mut self, text: &'a str) -> Result<(), ParseError> {
        if self.ids.len() >= FAMILY_IDS_MAX {
            return Err(ParseError::TooMany("family-ids"));
        }
        if !has_prefix(text, ED25519_PREFIX) {
            self.ids.push(FamilyId::Unrecognized(text));
            return Ok(());
        }
        match b64_unpadded_fixed(text.get(ED25519_PREFIX.len()..).unwrap_or("")) {
            Some(key) => {
                self.ids.push(FamilyId::Ed25519(key));
                Ok(())
            }
            None => Err(ParseError::InvalidArgument("family-ids")),
        }
    }
}

fn family_ids<'a>(values: &mut Args<'a>) -> Result<Vec<FamilyId<'a>>, ParseError> {
    let mut family = FamilyIds { ids: Vec::new() };
    each_arg(values, &mut family)?;
    Ok(family.ids)
}

struct Ranges {
    allowed: Vec<(u16, u16)>,
    field: &'static str,
}

impl Pieces<'_> for Ranges {
    type Error = ParseError;

    fn piece(&mut self, text: &str, start: usize, end: usize) -> Result<(), ParseError> {
        let Some((low, high)) = port_range(text.get(start..end).unwrap_or("")) else {
            return Err(ParseError::InvalidArgument(self.field));
        };
        let held = self.allowed.len();
        if let Some(last) = self.allowed.last_mut() {
            if last.1 >= low {
                return Err(ParseError::InvalidArgument(self.field));
            }
            if u32::from(last.1) + 1 == u32::from(low) {
                last.1 = high;
                return Ok(());
            }
        }
        if held >= PORT_RANGES_MAX {
            return Err(ParseError::TooMany(self.field));
        }
        self.allowed.push((low, high));
        Ok(())
    }
}

fn port_policy(values: &mut Args<'_>, field: &'static str) -> Result<PortPolicy, ParseError> {
    let accept = match next(values, field)? {
        "accept" => true,
        "reject" => false,
        _ => return Err(ParseError::InvalidArgument(field)),
    };
    let ranges = next(values, field)?;
    let mut parsed = Ranges {
        allowed: Vec::new(),
        field,
    };
    split(ranges, b',', false, &mut parsed)?;
    let allowed = if accept {
        parsed.allowed
    } else {
        inverted(&parsed.allowed)
    };
    Ok(PortPolicy { allowed })
}

#[expect(
    clippy::manual_ok_err,
    reason = "Aeneas takes a match, not a combinator"
)]
fn port(text: &str) -> Option<u16> {
    match text.parse() {
        Ok(port) => Some(port),
        Err(_) => None,
    }
}

fn port_range(text: &str) -> Option<(u16, u16)> {
    let bytes = text.as_bytes();
    let dash = byte_from(bytes, 0, b'-');
    let (low, high) = if dash == bytes.len() {
        (text, text)
    } else {
        (
            text.get(..dash).unwrap_or(""),
            text.get(dash + 1..).unwrap_or(""),
        )
    };
    let low = port(low)?;
    let high = port(high)?;
    if low != 0 && low <= high {
        Some((low, high))
    } else {
        None
    }
}

fn inverted(allowed: &[(u16, u16)]) -> Vec<(u16, u16)> {
    let mut out = Vec::new();
    let mut previous_high: u32 = 0;
    let mut index = 0;
    // Bound: `allowed.len()` passes.
    while index < allowed.len() {
        if let Some(&(low, high)) = allowed.get(index) {
            if u32::from(low) > previous_high + 1 {
                out.push((
                    u16::try_from(previous_high + 1).unwrap_or(u16::MAX),
                    low - 1,
                ));
            }
            previous_high = u32::from(high);
        }
        index += 1;
    }
    if previous_high < u32::from(u16::MAX) {
        out.push((
            u16::try_from(previous_high + 1).unwrap_or(u16::MAX),
            u16::MAX,
        ));
    }
    out
}
