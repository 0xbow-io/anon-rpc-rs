use crate::cert::{Extension, Extensions, Name, TbsCertificate, checked_extension, name};
use crate::der::{self, BitString, Class, DerError, Tag};
use crate::error::Error;
use crate::generic;
use crate::reader::{Element, Reader, oid};
use crate::scan::{Component, ElementStep, components, each_element, holds_contents};

pub const ID_CE_KEY_USAGE: &[u8] = &[0x55, 0x1d, 0x0f];
pub const ID_CE_SUBJECT_ALT_NAME: &[u8] = &[0x55, 0x1d, 0x11];
pub const ID_CE_BASIC_CONSTRAINTS: &[u8] = &[0x55, 0x1d, 0x13];
pub const ID_CE_NAME_CONSTRAINTS: &[u8] = &[0x55, 0x1d, 0x1e];
pub const ID_CE_EXT_KEY_USAGE: &[u8] = &[0x55, 0x1d, 0x25];
pub const ID_KP_SERVER_AUTH: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x01];

// The last arc of each `ID_CE_*` identifier: each is id-ce (`2.5.29`, octets `55 1d`) and one arc
// below 64, so its contents octets are `55 1d` and the arc.
const ARC_KEY_USAGE: u8 = 0x0f;
const ARC_SUBJECT_ALT_NAME: u8 = 0x11;
const ARC_BASIC_CONSTRAINTS: u8 = 0x13;
const ARC_NAME_CONSTRAINTS: u8 = 0x1e;
const ARC_EXT_KEY_USAGE: u8 = 0x25;
/// The first arc `id_ce_arc` doesn't return, which `Values::add` reads for an identifier it
/// returns none for.
const ARC_NONE: u8 = 0x40;

/// The last arc of an identifier whose contents octets are `55 1d` and one octet below `0x40`:
/// id-ce (`2.5.29`) and an arc below 64. The arcs this profile processes, and those of the other
/// id-ce extensions RFC 5280 defines, are below 64; `cert::extensions` keeps one bit of a `u64`
/// for each.
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `id_ce_arc_spec` proves every index in range"
)]
pub(crate) fn id_ce_arc(id: &[u8]) -> Option<u8> {
    if id.len() == 3 && id[0] == 0x55 && id[1] == 0x1d && id[2] < ARC_NONE {
        Some(id[2])
    } else {
        None
    }
}

pub const KEY_USAGE_DIGITAL_SIGNATURE: usize = 0;
pub const KEY_USAGE_KEY_CERT_SIGN: usize = 5;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BasicConstraints {
    pub ca: bool,
    pub path_len: Option<u64>,
}

fn u64_saturating(contents: &[u8]) -> u64 {
    match der::integer_to_u128(contents) {
        Some(v) => u64::try_from(v).unwrap_or(u64::MAX),
        None => u64::MAX,
    }
}

fn basic_constraints(v: &[u8]) -> Result<BasicConstraints, Error> {
    let e = Reader::only(v, der::SEQUENCE)?;
    let mut r = Reader::new(e.contents);
    let ca = match r.optional(der::BOOLEAN)? {
        None => false,
        Some(b) => {
            if !der::decode_boolean(b.contents)? {
                return Err(Error::Der(DerError::ExplicitDefault));
            }
            true
        }
    };
    let path_len = match r.optional(der::INTEGER)? {
        None => None,
        Some(i) => {
            der::check_integer(i.contents)?;
            if der::integer_is_negative(i.contents) {
                return Err(Error::PathLenNegative);
            }
            Some(u64_saturating(i.contents))
        }
    };
    r.finish()?;
    Ok(BasicConstraints { ca, path_len })
}

fn key_usage(v: &[u8]) -> Result<BitString<'_>, Error> {
    let e = Reader::only(v, der::BIT_STRING)?;
    let b = der::decode_bit_string(e.contents)?;
    if b.bytes.is_empty() {
        return Err(Error::KeyUsageEmpty);
    }
    if !b.named_bits_minimal() {
        return Err(Error::Der(DerError::NamedBitsTrailingZero));
    }
    Ok(b)
}

struct KeyPurpose;

impl Component<'_, ()> for KeyPurpose {
    fn read(&self, r: &mut Reader<'_>, _count: usize, (): &mut ()) -> Result<(), Error> {
        oid(r)?;
        Ok(())
    }
}

fn ext_key_usage(v: &[u8]) -> Result<&[u8], Error> {
    let e = Reader::only(v, der::SEQUENCE)?;
    if components(e.contents, &KeyPurpose, &mut ())? == 0 {
        return Err(Error::EmptyList);
    }
    Ok(e.contents)
}

pub fn allows_server_auth(eku: &[u8]) -> bool {
    holds_contents(eku, ID_KP_SERVER_AUTH)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GeneralName<'a> {
    Rfc822(&'a [u8]),
    Dns(&'a [u8]),
    Directory(Name<'a>),
    Uri(&'a [u8]),
    Ip(&'a [u8]),
    Other(u32, &'a [u8]),
}

impl GeneralName<'_> {
    pub const fn form(&self) -> u32 {
        match self {
            Self::Rfc822(_) => 1,
            Self::Dns(_) => 2,
            Self::Directory(_) => 4,
            Self::Uri(_) => 6,
            Self::Ip(_) => 7,
            Self::Other(n, _) => *n,
        }
    }
}

fn ia5(contents: &[u8]) -> Result<&[u8], Error> {
    if contents.is_ascii() {
        Ok(contents)
    } else {
        Err(Error::Ia5String)
    }
}

pub fn general_name<'a>(r: &mut Reader<'a>) -> Result<GeneralName<'a>, Error> {
    let e = r.any()?;
    let t = e.tag;
    if t.class != Class::ContextSpecific {
        return Err(Error::Der(DerError::UnexpectedTag));
    }
    match (t.number, t.constructed) {
        (1, false) => Ok(GeneralName::Rfc822(ia5(e.contents)?)),
        (2, false) => Ok(GeneralName::Dns(ia5(e.contents)?)),
        (4, true) => {
            let mut inner = Reader::new(e.contents);
            let n = name(&mut inner)?;
            inner.finish()?;
            Ok(GeneralName::Directory(n))
        }
        (6, false) => Ok(GeneralName::Uri(ia5(e.contents)?)),
        (7, false) => Ok(GeneralName::Ip(e.contents)),
        (0 | 3 | 5, true) => {
            generic::decode(e.encoding)?;
            Ok(GeneralName::Other(t.number, e.encoding))
        }
        (8, false) => {
            der::check_oid(e.contents)?;
            Ok(GeneralName::Other(8, e.encoding))
        }
        _ => Err(Error::Der(DerError::UnexpectedTag)),
    }
}

pub(crate) fn checked_general_name<'a>(e: &Element<'a>) -> Result<GeneralName<'a>, Error> {
    match e.tag.number {
        1 => Ok(GeneralName::Rfc822(e.contents)),
        2 => Ok(GeneralName::Dns(e.contents)),
        4 => {
            let n = Reader::new(e.contents).any()?;
            Ok(GeneralName::Directory(Name {
                rdns: n.contents,
                encoding: n.encoding,
            }))
        }
        6 => Ok(GeneralName::Uri(e.contents)),
        7 => Ok(GeneralName::Ip(e.contents)),
        number => Ok(GeneralName::Other(number, e.encoding)),
    }
}

fn address_length(g: GeneralName<'_>) -> bool {
    match g {
        GeneralName::Ip(b) => b.len() == 4 || b.len() == 16,
        _ => true,
    }
}

struct AltName;

impl Component<'_, bool> for AltName {
    fn read(&self, r: &mut Reader<'_>, _count: usize, lengths: &mut bool) -> Result<(), Error> {
        if !address_length(general_name(r)?) {
            *lengths = false;
        }
        Ok(())
    }
}

fn subject_alt_name(v: &[u8]) -> Result<&[u8], Error> {
    let e = Reader::only(v, der::SEQUENCE)?;
    let mut ip_lengths = true;
    if components(e.contents, &AltName, &mut ip_lengths)? == 0 {
        return Err(Error::EmptyList);
    }
    if !ip_lengths {
        return Err(Error::IpAddressLength);
    }
    Ok(e.contents)
}

const fn prefix_octet(b: u8) -> bool {
    matches!(b, 0 | 0x80 | 0xc0 | 0xe0 | 0xf0 | 0xf8 | 0xfc | 0xfe | 0xff)
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `prefix_mask_spec` proves every index in range"
)]
pub fn prefix_mask(mask: &[u8]) -> bool {
    let mut i = 0;
    // Bound: one step per mask octet.
    while i < mask.len() && mask[i] == 0xff {
        i += 1;
    }
    if i == mask.len() {
        return true;
    }
    if !prefix_octet(mask[i]) {
        return false;
    }
    i += 1;
    // Bound: one step per mask octet.
    while i < mask.len() {
        if mask[i] != 0 {
            return false;
        }
        i += 1;
    }
    true
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `general_subtree_spec` proves every index in range"
)]
pub fn general_subtree<'a>(r: &mut Reader<'a>) -> Result<GeneralName<'a>, Error> {
    let e = r.element(der::SEQUENCE)?;
    let mut inner = Reader::new(e.contents);
    let base = general_name(&mut inner)?;
    if let Some(m) = inner.optional(Tag::context(0))? {
        der::check_integer(m.contents)?;
        if m.contents.len() == 1 && m.contents[0] == 0 {
            return Err(Error::Der(DerError::ExplicitDefault));
        }
        return Err(Error::NameConstraintsMinMax);
    }
    if inner.optional(Tag::context(1))?.is_some() {
        return Err(Error::NameConstraintsMinMax);
    }
    if let GeneralName::Ip(b) = base {
        if b.len() != 8 && b.len() != 32 {
            return Err(Error::IpAddressLength);
        }
        if !prefix_mask(&b[b.len() / 2..]) {
            return Err(Error::IpMask);
        }
    }
    inner.finish()?;
    Ok(base)
}

pub(crate) fn checked_base<'a>(e: &Element<'a>) -> Result<GeneralName<'a>, Error> {
    checked_general_name(&Reader::new(e.contents).any()?)
}

struct Subtree;

impl Component<'_, ()> for Subtree {
    fn read(&self, r: &mut Reader<'_>, _count: usize, (): &mut ()) -> Result<(), Error> {
        general_subtree(r)?;
        Ok(())
    }
}

fn general_subtrees(e: Option<Element<'_>>) -> Result<Option<&[u8]>, Error> {
    let Some(e) = e else {
        return Ok(None);
    };
    if components(e.contents, &Subtree, &mut ())? == 0 {
        return Err(Error::EmptyList);
    }
    Ok(Some(e.contents))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NameConstraints<'a> {
    pub permitted: Option<&'a [u8]>,
    pub excluded: Option<&'a [u8]>,
}

fn name_constraints(v: &[u8]) -> Result<NameConstraints<'_>, Error> {
    let e = Reader::only(v, der::SEQUENCE)?;
    let mut r = Reader::new(e.contents);
    let permitted = r.optional(Tag::context_constructed(0))?;
    let excluded = r.optional(Tag::context_constructed(1))?;
    r.finish()?;
    if permitted.is_none() && excluded.is_none() {
        return Err(Error::NameConstraintsEmpty);
    }
    let permitted = general_subtrees(permitted)?;
    let excluded = general_subtrees(excluded)?;
    Ok(NameConstraints {
        permitted,
        excluded,
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Decoded<'a> {
    pub basic_constraints: Option<BasicConstraints>,
    pub key_usage: Option<BitString<'a>>,
    pub ext_key_usage: Option<&'a [u8]>,
    pub subject_alt_name: Option<&'a [u8]>,
    pub name_constraints: Option<NameConstraints<'a>>,
    pub unknown_critical: bool,
}

/// The values of the extensions this profile processes, which `cert::extensions` collects as it
/// reads the list, so that `Decoded::decode` doesn't read the list again.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Values<'a> {
    basic_constraints: Option<&'a [u8]>,
    key_usage: Option<&'a [u8]>,
    ext_key_usage: Option<&'a [u8]>,
    subject_alt_name: Option<&'a [u8]>,
    name_constraints: Option<&'a [u8]>,
    unknown_critical: bool,
}

impl<'a> Values<'a> {
    pub(crate) const fn empty() -> Self {
        Self {
            basic_constraints: None,
            key_usage: None,
            ext_key_usage: None,
            subject_alt_name: None,
            name_constraints: None,
            unknown_critical: false,
        }
    }

    /// Adds the extension `e`, whose identifier's id-ce arc is `arc` (`id_ce_arc`).
    pub(crate) fn add(&mut self, e: &Extension<'a>, arc: Option<u8>) {
        let a = match arc {
            Some(a) => a,
            None => ARC_NONE,
        };
        if a == ARC_BASIC_CONSTRAINTS {
            self.basic_constraints = Some(e.value);
        } else if a == ARC_KEY_USAGE {
            self.key_usage = Some(e.value);
        } else if a == ARC_EXT_KEY_USAGE {
            self.ext_key_usage = Some(e.value);
        } else if a == ARC_SUBJECT_ALT_NAME {
            self.subject_alt_name = Some(e.value);
        } else if a == ARC_NAME_CONSTRAINTS {
            self.name_constraints = Some(e.value);
        } else if e.critical {
            self.unknown_critical = true;
        }
    }
}

impl<'a> Values<'a> {
    fn of(list: Extensions<'a>) -> Result<Self, Error> {
        let mut v = Self::empty();
        each_element(list.0, &Collect, &mut v)?;
        Ok(v)
    }
}

struct Collect;

impl<'a> ElementStep<'a, Values<'a>> for Collect {
    fn element(&self, e: &Element<'a>, values: &mut Values<'a>) -> Result<(), Error> {
        let extension = checked_extension(e.contents)?;
        values.add(&extension, id_ce_arc(extension.id));
        Ok(())
    }
}

impl<'a> Decoded<'a> {
    pub fn decode(t: &TbsCertificate<'a>) -> Result<Self, Error> {
        Self::of(&Values::of(t.extensions)?)
    }

    /// The extensions of a certificate whose list holds `v`.
    pub(crate) fn of(v: &Values<'a>) -> Result<Self, Error> {
        let v = *v;
        let basic_constraints = match v.basic_constraints {
            Some(b) => Some(basic_constraints(b)?),
            None => None,
        };
        let key_usage = match v.key_usage {
            Some(b) => Some(key_usage(b)?),
            None => None,
        };
        let ext_key_usage = match v.ext_key_usage {
            Some(b) => Some(ext_key_usage(b)?),
            None => None,
        };
        let subject_alt_name = match v.subject_alt_name {
            Some(b) => Some(subject_alt_name(b)?),
            None => None,
        };
        let name_constraints = match v.name_constraints {
            Some(b) => Some(name_constraints(b)?),
            None => None,
        };
        Ok(Self {
            basic_constraints,
            key_usage,
            ext_key_usage,
            subject_alt_name,
            name_constraints,
            unknown_critical: v.unknown_critical,
        })
    }
}
