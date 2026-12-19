use alloc::vec::Vec;

use super::UNKNOWN_PROTOCOLS_MAX;
use ProtocolsError::Invalid as InvalidProtocols;

const VERSION_MAX: u64 = 63;
const NAME_LEN_MAX: usize = 100;
const KNOWN: usize = 13;

const _: () = assert!(VERSION_MAX < u64::BITS as u64);
const _: () = assert!(KNOWN <= u32::BITS as usize);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ProtoKind {
    Link,
    LinkAuth,
    Relay,
    DirCache,
    HSDir,
    HSIntro,
    HSRend,
    Desc,
    Microdesc,
    Cons,
    Padding,
    FlowCtrl,
    Conflux,
}

const NAMES: [(&str, ProtoKind); KNOWN] = [
    ("Link", ProtoKind::Link),
    ("LinkAuth", ProtoKind::LinkAuth),
    ("Relay", ProtoKind::Relay),
    ("DirCache", ProtoKind::DirCache),
    ("HSDir", ProtoKind::HSDir),
    ("HSIntro", ProtoKind::HSIntro),
    ("HSRend", ProtoKind::HSRend),
    ("Desc", ProtoKind::Desc),
    ("Microdesc", ProtoKind::Microdesc),
    ("Cons", ProtoKind::Cons),
    ("Padding", ProtoKind::Padding),
    ("FlowCtrl", ProtoKind::FlowCtrl),
    ("Conflux", ProtoKind::Conflux),
];

impl ProtoKind {
    fn from_name(name: &str) -> Option<Self> {
        NAMES
            .iter()
            .find(|(known, _)| *known == name)
            .map(|(_, kind)| *kind)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Strictness {
    Strict,
    TorCompatible,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ProtocolsError {
    Invalid,
    TooMany,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Protocols<'a> {
    known: [u64; KNOWN],
    unknown: Vec<(&'a str, u64)>,
}

impl<'a> Protocols<'a> {
    pub fn supports(&self, kind: ProtoKind, version: u8) -> bool {
        let mask = self.known.get(kind as usize).copied().unwrap_or(0);
        u64::from(version) <= VERSION_MAX && mask & (1 << version) != 0
    }

    pub fn known_mask(&self, kind: ProtoKind) -> u64 {
        self.known.get(kind as usize).copied().unwrap_or(0)
    }

    pub fn unknown(&self) -> &[(&'a str, u64)] {
        &self.unknown
    }

    pub(crate) fn parse(text: &'a str, strictness: Strictness) -> Result<Self, ProtocolsError> {
        let mut protocols = Self::default();
        let mut found: u32 = 0;
        for entry in text.split(' ').filter(|entry| !entry.is_empty()) {
            let (name, versions) = entry.split_once('=').ok_or(InvalidProtocols)?;
            let kind = ProtoKind::from_name(name);
            if kind.is_none() && !valid_name(name) {
                return Err(InvalidProtocols);
            }
            let mask = version_mask(versions, strictness)?;
            match kind {
                Some(kind) => {
                    let bit = 1 << (kind as u32);
                    if found & bit != 0 {
                        if strictness == Strictness::Strict {
                            return Err(InvalidProtocols);
                        }
                        continue;
                    }
                    found |= bit;
                    if let Some(slot) = protocols.known.get_mut(kind as usize) {
                        *slot = mask;
                    }
                }
                None if mask != 0 => protocols.push_unknown(name, mask)?,
                None => {}
            }
        }
        protocols.finish_unknown(strictness)?;
        Ok(protocols)
    }

    fn push_unknown(&mut self, name: &'a str, mask: u64) -> Result<(), ProtocolsError> {
        if self.unknown.len() >= UNKNOWN_PROTOCOLS_MAX {
            return Err(ProtocolsError::TooMany);
        }
        self.unknown.push((name, mask));
        Ok(())
    }

    fn finish_unknown(&mut self, strictness: Strictness) -> Result<(), ProtocolsError> {
        self.unknown.sort_by(|a, b| a.0.cmp(b.0));
        let before = self.unknown.len();
        self.unknown.dedup_by(|later, earlier| later.0 == earlier.0);
        if strictness == Strictness::Strict && self.unknown.len() != before {
            return Err(InvalidProtocols);
        }
        Ok(())
    }
}

fn valid_name(name: &str) -> bool {
    (1..=NAME_LEN_MAX).contains(&name.len())
        && name
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'-')
}

fn number(text: &str, strictness: Strictness) -> Result<u64, ProtocolsError> {
    if strictness == Strictness::Strict && text.starts_with('0') {
        return Err(InvalidProtocols);
    }
    if !text.bytes().all(|byte| byte.is_ascii_digit()) {
        return Err(InvalidProtocols);
    }
    text.parse().map_err(|_| InvalidProtocols)
}

fn version_mask(versions: &str, strictness: Strictness) -> Result<u64, ProtocolsError> {
    if versions.is_empty() {
        return Ok(0);
    }
    let mut supported: u64 = 0;
    for range in versions.split(',') {
        let (low, high) = range.split_once('-').unwrap_or((range, range));
        let low = number(low, strictness)?;
        let high = number(high, strictness)?;
        if low > VERSION_MAX || high > VERSION_MAX || low > high {
            return Err(InvalidProtocols);
        }
        let mask = (u64::MAX >> (VERSION_MAX - high)) & (u64::MAX << low);
        if strictness == Strictness::Strict && supported & mask != 0 {
            return Err(InvalidProtocols);
        }
        supported |= mask & !1;
    }
    Ok(supported)
}
