use std::collections::{BTreeMap, BTreeSet};
use std::string::{String, ToString};
use std::vec::Vec;

use anon_rpc_tor::rng::Drbg;

use super::{Draw, Fixture, Held};
use crate::dirstore::{self, CERTS_KEY, CONSENSUS_KEY, MD_KEYS, NO_SEGMENT, SEGMENT_HEADER_LEN};

use crate::driver::CACHE_KEY;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Hostile {
    Garbage,
    OldTag,
    Truncated,
    ForgedLink,
}

pub const HOSTILES: [Hostile; 4] = [
    Hostile::Garbage,
    Hostile::OldTag,
    Hostile::Truncated,
    Hostile::ForgedLink,
];

pub struct Store {
    pub values: BTreeMap<String, Vec<u8>>,
    pub quota_bytes: Option<usize>,
    pub failed_replied: BTreeSet<u64>,
    pub attempted: BTreeMap<String, u64>,
    pub failed_beside: [bool; 2],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Oracle {
    pub ids: Vec<u64>,
    pub first_body: Vec<u8>,
    pub len_bytes: usize,
}

impl Store {
    pub fn new() -> Self {
        Self {
            values: BTreeMap::new(),
            quota_bytes: None,
            failed_replied: BTreeSet::new(),
            attempted: BTreeMap::new(),
            failed_beside: [false; 2],
        }
    }

    pub fn total_bytes(&self) -> usize {
        self.values.values().map(Vec::len).sum()
    }

    pub fn set(&mut self, key: &str, bytes: Vec<u8>) -> bool {
        let old = self.values.get(key).map_or(0, Vec::len);
        let after = self.total_bytes() - old + bytes.len();
        if self.quota_bytes.is_some_and(|quota| after > quota) {
            return false;
        }
        self.values.insert(key.to_string(), bytes);
        true
    }

    pub fn chain(&self) -> Option<Oracle> {
        let first = self.values.get(MD_KEYS[0])?;
        let (id, prev, offset) = read_header(first)?;
        if prev != NO_SEGMENT || offset != 0 {
            return None;
        }
        let first_body = first[SEGMENT_HEADER_LEN..].to_vec();
        let mut oracle = Oracle {
            ids: std::vec![id],
            len_bytes: first_body.len(),
            first_body,
        };
        for key in &MD_KEYS[1..] {
            let Some(value) = self.values.get(*key) else {
                break;
            };
            let Some((id, prev, offset)) = read_header(value) else {
                break;
            };
            if prev != *oracle.ids.last().expect("a chain has a first segment")
                || offset != oracle.len_bytes as u64
            {
                break;
            }
            oracle.ids.push(id);
            oracle.len_bytes += value.len() - SEGMENT_HEADER_LEN;
        }
        Some(oracle)
    }

    pub fn judge_documents(&self, fixture: &Fixture) -> Held {
        let honest = |key: &str, bytes: &[u8]| self.values.get(key).is_some_and(|v| v == bytes);
        if !honest(CONSENSUS_KEY, &fixture.consensus) {
            return Held::Bad;
        }
        let first_honest = self
            .chain()
            .is_some_and(|oracle| oracle.first_body == fixture.microdescs);
        if first_honest && honest(CERTS_KEY, &fixture.certs) {
            Held::Good
        } else {
            Held::Spoiled
        }
    }

    pub fn holds_legacy(&self) -> bool {
        self.values.contains_key(CACHE_KEY)
    }

    pub fn spoil(&mut self, hostile: Hostile, drbg: &mut Drbg) {
        let keys: Vec<String> = self
            .values
            .keys()
            .filter(|key| dirstore::is_document_key(key))
            .cloned()
            .collect();
        if keys.is_empty() {
            return;
        }
        let key = keys[usize::try_from(drbg.draw(keys.len() as u64)).unwrap_or(0)].clone();
        let value = self.values.get_mut(&key).expect("a drawn key is held");
        match hostile {
            Hostile::Garbage => {
                let len = 1 + usize::try_from(drbg.draw(256)).unwrap_or(0);
                *value = (0..len)
                    .map(|_| u8::try_from(drbg.draw(256)).unwrap_or(0))
                    .collect();
            }
            Hostile::OldTag => {
                if let Some(byte) = value.get_mut(2) {
                    *byte = b'0';
                }
            }
            Hostile::Truncated => {
                let keep = usize::try_from(drbg.draw(value.len() as u64 + 1)).unwrap_or(0);
                value.truncate(keep);
            }
            Hostile::ForgedLink => {
                if let Some(prev) = value.get_mut(12..20) {
                    prev[0] ^= 0x80;
                }
            }
        }
    }
}

pub fn read_header(value: &[u8]) -> Option<(u64, u64, u64)> {
    let (tag, rest) = value.split_first_chunk::<4>()?;
    let (id, rest) = rest.split_first_chunk::<8>()?;
    let (prev, rest) = rest.split_first_chunk::<8>()?;
    let (offset, _) = rest.split_first_chunk::<8>()?;
    let id = u64::from_le_bytes(*id);
    (tag == b"md1\n" && id != 0)
        .then(|| (id, u64::from_le_bytes(*prev), u64::from_le_bytes(*offset)))
}
