use alloc::vec::Vec;

use super::args::{b64_fixed, b64_unpadded_fixed, next, no_object};
use super::der::RsaPublicKey;
use super::lex::{Args, Documents, Item, Lexer, parse_single};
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
        parse_single(text, DOCUMENTS_LEN_MAX, parse_document)
    }
}

pub fn microdescs(text: &str) -> Documents<'_, Microdesc<'_>> {
    Documents::new(text, INTRO, parse_document)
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
        Some(object) if object.label != KEY_LABEL => return Err(ParseError::ObjectLabel(INTRO)),
        Some(object) => {
            RsaPublicKey::from_object(object.data).ok_or(ParseError::ObjectData(INTRO))?;
            true
        }
    };
    let mut fields = Fields::default();
    // Bound: each pass consumes one item of the input, which is finite.
    while let Some(keyword) = lexer.peek_keyword()? {
        if keyword == INTRO {
            break;
        }
        let item = lexer.next_item()?.ok_or(ParseError::Keyword)?;
        fields.item(&item)?;
    }
    Ok(Microdesc {
        has_tap_onion_key,
        ntor_onion_key: fields
            .ntor_onion_key
            .ok_or(ParseError::MissingItem("ntor-onion-key"))?,
        family_ids: fields.family_ids.unwrap_or_default(),
        ipv4_policy: fields.ipv4_policy.unwrap_or_default(),
        ipv6_policy: fields.ipv6_policy.unwrap_or_default(),
        ed25519_id: fields.ed25519_id.ok_or(ParseError::MissingItem("id"))?,
    })
}

impl<'a> Fields<'a> {
    fn item(&mut self, item: &Item<'a>) -> Result<(), ParseError> {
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

fn family_ids<'a>(values: &mut Args<'a>) -> Result<Vec<FamilyId<'a>>, ParseError> {
    let mut ids = Vec::new();
    // Bound: FAMILY_IDS_MAX identifiers, then a typed error.
    while let Some(text) = values.next_arg() {
        if ids.len() >= FAMILY_IDS_MAX {
            return Err(ParseError::TooMany("family-ids"));
        }
        let id = match text.strip_prefix(ED25519_PREFIX) {
            Some(key) => FamilyId::Ed25519(
                b64_unpadded_fixed(key).ok_or(ParseError::InvalidArgument("family-ids"))?,
            ),
            None => FamilyId::Unrecognized(text),
        };
        ids.push(id);
    }
    Ok(ids)
}

fn port_policy(values: &mut Args<'_>, field: &'static str) -> Result<PortPolicy, ParseError> {
    let accept = match next(values, field)? {
        "accept" => true,
        "reject" => false,
        _ => return Err(ParseError::InvalidArgument(field)),
    };
    let ranges = next(values, field)?;
    let mut allowed: Vec<(u16, u16)> = Vec::new();
    for range in ranges.split(',') {
        let (low, high) = port_range(range).ok_or(ParseError::InvalidArgument(field))?;
        match allowed.last_mut() {
            Some((_, previous_high)) if *previous_high >= low => {
                return Err(ParseError::InvalidArgument(field));
            }
            Some((_, previous_high)) if u32::from(*previous_high) + 1 == u32::from(low) => {
                *previous_high = high;
            }
            _ => {
                if allowed.len() >= PORT_RANGES_MAX {
                    return Err(ParseError::TooMany(field));
                }
                allowed.push((low, high));
            }
        }
    }
    if !accept {
        allowed = inverted(&allowed);
    }
    Ok(PortPolicy { allowed })
}

fn port_range(text: &str) -> Option<(u16, u16)> {
    let (low, high) = text.split_once('-').unwrap_or((text, text));
    let (low, high): (u16, u16) = (low.parse().ok()?, high.parse().ok()?);
    (low != 0 && low <= high).then_some((low, high))
}

fn inverted(allowed: &[(u16, u16)]) -> Vec<(u16, u16)> {
    let mut out = Vec::new();
    let mut previous_high: u32 = 0;
    for (low, high) in allowed {
        if u32::from(*low) > previous_high + 1 {
            out.push((
                u16::try_from(previous_high + 1).unwrap_or(u16::MAX),
                low - 1,
            ));
        }
        previous_high = u32::from(*high);
    }
    if previous_high < u32::from(u16::MAX) {
        out.push((
            u16::try_from(previous_high + 1).unwrap_or(u16::MAX),
            u16::MAX,
        ));
    }
    out
}
