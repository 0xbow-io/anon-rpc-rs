use alloc::vec::Vec;

use super::UNKNOWN_PROTOCOLS_MAX;
use super::args::{
    Class, Entry, Pieces, all_in, byte_at, byte_from, entry_key, insert_at, search, split,
};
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

impl ProtoKind {
    fn from_name(name: &str) -> Option<Self> {
        match name {
            "Link" => Some(ProtoKind::Link),
            "LinkAuth" => Some(ProtoKind::LinkAuth),
            "Relay" => Some(ProtoKind::Relay),
            "DirCache" => Some(ProtoKind::DirCache),
            "HSDir" => Some(ProtoKind::HSDir),
            "HSIntro" => Some(ProtoKind::HSIntro),
            "HSRend" => Some(ProtoKind::HSRend),
            "Desc" => Some(ProtoKind::Desc),
            "Microdesc" => Some(ProtoKind::Microdesc),
            "Cons" => Some(ProtoKind::Cons),
            "Padding" => Some(ProtoKind::Padding),
            "FlowCtrl" => Some(ProtoKind::FlowCtrl),
            "Conflux" => Some(ProtoKind::Conflux),
            _ => None,
        }
    }

    fn index(self) -> usize {
        match self {
            ProtoKind::Link => 0,
            ProtoKind::LinkAuth => 1,
            ProtoKind::Relay => 2,
            ProtoKind::DirCache => 3,
            ProtoKind::HSDir => 4,
            ProtoKind::HSIntro => 5,
            ProtoKind::HSRend => 6,
            ProtoKind::Desc => 7,
            ProtoKind::Microdesc => 8,
            ProtoKind::Cons => 9,
            ProtoKind::Padding => 10,
            ProtoKind::FlowCtrl => 11,
            ProtoKind::Conflux => 12,
        }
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
        let mask = self.known.get(kind.index()).copied().unwrap_or(0);
        u64::from(version) <= VERSION_MAX && mask & (1 << version) != 0
    }

    pub fn known_mask(&self, kind: ProtoKind) -> u64 {
        self.known.get(kind.index()).copied().unwrap_or(0)
    }

    pub fn unknown(&self) -> &[(&'a str, u64)] {
        &self.unknown
    }

    pub(crate) fn parse(text: &'a str, strictness: Strictness) -> Result<Self, ProtocolsError> {
        let mut entries = Entries {
            known: [0; KNOWN],
            spans: Vec::new(),
            unknown: Vec::new(),
            strictness,
            found: 0,
            pushed: 0,
            duplicate: false,
        };
        split(text, b' ', true, &mut entries)?;
        if strictness == Strictness::Strict && entries.duplicate {
            return Err(InvalidProtocols);
        }
        Ok(Self {
            known: entries.known,
            unknown: entries.unknown,
        })
    }
}

struct Entries<'a> {
    known: [u64; KNOWN],
    spans: Vec<Entry<()>>,
    unknown: Vec<(&'a str, u64)>,
    strictness: Strictness,
    found: u32,
    pushed: usize,
    duplicate: bool,
}

impl<'a> Entries<'a> {
    fn push_unknown(
        &mut self,
        text: &'a str,
        span: Entry<()>,
        mask: u64,
    ) -> Result<(), ProtocolsError> {
        if self.pushed >= UNKNOWN_PROTOCOLS_MAX {
            return Err(ProtocolsError::TooMany);
        }
        self.pushed += 1;
        let name = entry_key(text, &span);
        match search(text, &self.spans, name) {
            (true, _) => self.duplicate = true,
            (false, index) => {
                insert_at(&mut self.spans, index, span);
                insert_at(&mut self.unknown, index, (name, mask));
            }
        }
        Ok(())
    }
}

impl<'a> Pieces<'a> for Entries<'a> {
    type Error = ProtocolsError;

    fn piece(&mut self, text: &'a str, start: usize, end: usize) -> Result<(), ProtocolsError> {
        let entry = text.get(start..end).unwrap_or("");
        let equals = byte_from(entry.as_bytes(), 0, b'=');
        if equals == entry.len() {
            return Err(InvalidProtocols);
        }
        let name = entry.get(..equals).unwrap_or("");
        let versions = entry.get(equals + 1..).unwrap_or("");
        let kind = ProtoKind::from_name(name);
        if kind.is_none() && !valid_name(name) {
            return Err(InvalidProtocols);
        }
        let mask = version_mask(versions, self.strictness)?;
        let Some(kind) = kind else {
            if mask == 0 {
                return Ok(());
            }
            let span = Entry {
                start,
                end: start + equals,
                value: (),
            };
            return self.push_unknown(text, span, mask);
        };
        let bit = 1 << kind.index();
        if self.found & bit != 0 {
            if self.strictness == Strictness::Strict {
                return Err(InvalidProtocols);
            }
            return Ok(());
        }
        self.found |= bit;
        if let Some(slot) = self.known.get_mut(kind.index()) {
            *slot = mask;
        }
        Ok(())
    }
}

fn valid_name(name: &str) -> bool {
    matches!(name.len(), 1..=NAME_LEN_MAX) && all_in(name, Class::AlnumDash)
}

fn number(text: &str, strictness: Strictness) -> Result<u64, ProtocolsError> {
    if strictness == Strictness::Strict && byte_at(text.as_bytes(), 0) == Some(b'0') {
        return Err(InvalidProtocols);
    }
    if !all_in(text, Class::Digit) {
        return Err(InvalidProtocols);
    }
    match text.parse() {
        Ok(value) => Ok(value),
        Err(_) => Err(InvalidProtocols),
    }
}

struct Ranges {
    strictness: Strictness,
    supported: u64,
}

impl Pieces<'_> for Ranges {
    type Error = ProtocolsError;

    fn piece(&mut self, text: &str, start: usize, end: usize) -> Result<(), ProtocolsError> {
        let range = text.get(start..end).unwrap_or("");
        let bytes = range.as_bytes();
        let dash = byte_from(bytes, 0, b'-');
        let (low, high) = if dash == bytes.len() {
            (range, range)
        } else {
            (
                range.get(..dash).unwrap_or(""),
                range.get(dash + 1..).unwrap_or(""),
            )
        };
        let low = number(low, self.strictness)?;
        let high = number(high, self.strictness)?;
        if low > VERSION_MAX || high > VERSION_MAX || low > high {
            return Err(InvalidProtocols);
        }
        let mask = (u64::MAX >> (VERSION_MAX - high)) & (u64::MAX << low);
        if self.strictness == Strictness::Strict && self.supported & mask != 0 {
            return Err(InvalidProtocols);
        }
        self.supported |= mask & !1;
        Ok(())
    }
}

fn version_mask(versions: &str, strictness: Strictness) -> Result<u64, ProtocolsError> {
    if versions.is_empty() {
        return Ok(0);
    }
    let mut ranges = Ranges {
        strictness,
        supported: 0,
    };
    split(versions, b',', false, &mut ranges)?;
    Ok(ranges.supported)
}
