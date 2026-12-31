use alloc::boxed::Box;
use alloc::vec::Vec;

use super::error::{DirError, Part};
use super::hash::{LTHASH_BYTES, blake3_32};
use super::json::{Cursor, Malformed, Str, quoted_u64};
use super::lthash::LtHash16;
use super::text::base58_32;

pub const PAGE_ROWS: u64 = 500;

pub const PAGES_MAX: u64 = 64;

pub const RECORDS_MAX: u64 = PAGE_ROWS * PAGES_MAX;

pub const PAGE_BODY_BYTES_MAX: usize = 4 * 1024 * 1024;

pub const RECORD_DATA_BYTES_MAX: usize = 128 * 1024;

pub const KEPT_BYTES_MAX: usize = 8 * 1024 * 1024;

pub const IDENTITIES_MAX: usize = 16 * 1024;

pub const IDENTITIES_BODY_BYTES_MAX: usize = 4 * 1024 * 1024;

const RECORD_MEMBERS_MAX: usize = 8;

const NODE_TAG: u8 = 1;

const CURATED_TAG: u8 = 2;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Label {
    SphinxKeys,
    NodeInformation,
    ServiceProviders,
}

impl Label {
    fn of(name: &[u8]) -> Option<Self> {
        match name {
            b"sphinx_key" => Some(Self::SphinxKeys),
            b"node_information" => Some(Self::NodeInformation),
            b"mixnet_service_providers" => Some(Self::ServiceProviders),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Kept {
    pub node_id: u32,
    pub label: Label,
    start: usize,
    end: usize,
}

struct Scratch {
    leaf: Vec<u8>,
    text: Vec<u8>,
    data: Vec<u8>,
    signature: Vec<u8>,
    label: Vec<u8>,
    expanded: Box<[u8; LTHASH_BYTES]>,
}

pub struct RecordSet {
    height: u64,
    total: Option<u64>,
    pages_seen: u64,
    count: u64,
    accumulator: LtHash16,
    arena: Vec<u8>,
    kept: Vec<Kept>,
    scratch: Scratch,
}

pub struct Records {
    pub arena: Vec<u8>,
    pub kept: Vec<Kept>,
}

impl Records {
    pub fn data(&self, kept: &Kept) -> &[u8] {
        self.arena.get(kept.start..kept.end).unwrap_or(&[])
    }

    pub fn find(&self, node_id: u32, label: Label) -> Option<&[u8]> {
        let at = self
            .kept
            .binary_search_by(|k| (k.node_id, k.label).cmp(&(node_id, label)))
            .ok()?;
        self.kept.get(at).map(|k| self.data(k))
    }
}

fn base64_into(text: Str<'_>, scratch: &mut Vec<u8>, out: &mut Vec<u8>) -> Result<(), Malformed> {
    let plain = text.plain()?;
    if plain.len() > RECORD_DATA_BYTES_MAX * 4 / 3 + 4 {
        return Err(Malformed);
    }
    scratch.clear();
    scratch.extend_from_slice(plain);
    let decoded =
        ct_base64::vartime_decode_in_place(core::mem::take(scratch), ct_base64::Alphabet::Standard)
            .map_err(|_| Malformed)?;
    out.clear();
    out.extend_from_slice(&decoded);
    *scratch = decoded;
    Ok(())
}

fn push_len_prefixed(buf: &mut Vec<u8>, bytes: &[u8]) {
    let len = u32::try_from(bytes.len()).unwrap_or(u32::MAX);
    buf.extend_from_slice(&len.to_le_bytes());
    buf.extend_from_slice(bytes);
}

struct NodeFields {
    node_id: Option<u32>,
    sequence: Option<u64>,
    has_entry: bool,
    has_label: bool,
}

fn node_entry(
    cursor: &mut Cursor<'_>,
    s: &mut Scratch,
    fields: &mut NodeFields,
) -> Result<(), Malformed> {
    let (mut data, mut signature) = (false, false);
    cursor.members(RECORD_MEMBERS_MAX, |key, cursor| {
        match key.plain()? {
            b"data" => {
                base64_into(cursor.string()?, &mut s.text, &mut s.data)?;
                data = true;
            }
            b"signature" => {
                base64_into(cursor.string()?, &mut s.text, &mut s.signature)?;
                signature = true;
            }
            b"sequence" => fields.sequence = Some(cursor.u64()?),
            _ => cursor.skip()?,
        }
        Ok(())
    })?;
    if data && signature {
        Ok(())
    } else {
        Err(Malformed)
    }
}

fn node_record(cursor: &mut Cursor<'_>, s: &mut Scratch) -> Result<NodeFields, Malformed> {
    let mut fields = NodeFields {
        node_id: None,
        sequence: None,
        has_entry: false,
        has_label: false,
    };
    cursor.members(RECORD_MEMBERS_MAX, |key, cursor| {
        match key.plain()? {
            b"node_id" => {
                fields.node_id = Some(u32::try_from(cursor.u64()?).map_err(|_| Malformed)?);
            }
            b"label" => {
                cursor.string()?.unescape_into(&mut s.label)?;
                fields.has_label = true;
            }
            b"entry" => {
                node_entry(cursor, s, &mut fields)?;
                fields.has_entry = true;
            }
            _ => cursor.skip()?,
        }
        Ok(())
    })?;
    Ok(fields)
}

fn curated_record(cursor: &mut Cursor<'_>, s: &mut Scratch) -> Result<(), Malformed> {
    let (mut key_seen, mut data_seen) = (false, false);
    cursor.members(RECORD_MEMBERS_MAX, |key, cursor| {
        match key.plain()? {
            b"key" => {
                cursor.string()?.unescape_into(&mut s.label)?;
                key_seen = true;
            }
            b"entry" => {
                cursor.members(RECORD_MEMBERS_MAX, |key, cursor| {
                    if key.plain()? == b"data" {
                        base64_into(cursor.string()?, &mut s.text, &mut s.data)?;
                        data_seen = true;
                        Ok(())
                    } else {
                        cursor.skip()
                    }
                })?;
            }
            _ => cursor.skip()?,
        }
        Ok(())
    })?;
    if key_seen && data_seen {
        Ok(())
    } else {
        Err(Malformed)
    }
}

impl RecordSet {
    pub fn new(height: u64) -> Self {
        Self {
            height,
            total: None,
            pages_seen: 0,
            count: 0,
            accumulator: LtHash16::new(),
            arena: Vec::new(),
            kept: Vec::new(),
            scratch: Scratch {
                leaf: Vec::new(),
                text: Vec::new(),
                data: Vec::new(),
                signature: Vec::new(),
                label: Vec::new(),
                expanded: Box::new([0; LTHASH_BYTES]),
            },
        }
    }

    pub fn total(&self) -> Option<u64> {
        self.total
    }

    pub fn pages(&self) -> Option<u64> {
        self.total.map(|total| total.div_ceil(PAGE_ROWS).max(1))
    }

    fn record(&mut self, cursor: &mut Cursor<'_>) -> Result<(), Malformed> {
        let mut done = false;
        cursor.members(1, |key, cursor| {
            done = true;
            match key.plain()? {
                b"node" => self.node(cursor),
                b"curated" => self.curated(cursor),
                _ => Err(Malformed),
            }
        })?;
        if done { Ok(()) } else { Err(Malformed) }
    }

    fn node(&mut self, cursor: &mut Cursor<'_>) -> Result<(), Malformed> {
        let fields = node_record(cursor, &mut self.scratch)?;
        let (Some(node_id), Some(sequence), true, true) = (
            fields.node_id,
            fields.sequence,
            fields.has_entry,
            fields.has_label,
        ) else {
            return Err(Malformed);
        };
        let s = &mut self.scratch;
        s.leaf.clear();
        s.leaf.push(NODE_TAG);
        s.leaf.extend_from_slice(&node_id.to_be_bytes());
        push_len_prefixed(&mut s.leaf, &s.label);
        push_len_prefixed(&mut s.leaf, &s.data);
        push_len_prefixed(&mut s.leaf, &s.signature);
        s.leaf.extend_from_slice(&sequence.to_le_bytes());
        self.accumulator.add(&s.leaf, &mut s.expanded);
        if let Some(label) = Label::of(&s.label) {
            if self.arena.len() + s.data.len() > KEPT_BYTES_MAX {
                return Err(Malformed);
            }
            let start = self.arena.len();
            self.arena.extend_from_slice(&s.data);
            self.kept.push(Kept {
                node_id,
                label,
                start,
                end: self.arena.len(),
            });
        }
        Ok(())
    }

    fn curated(&mut self, cursor: &mut Cursor<'_>) -> Result<(), Malformed> {
        curated_record(cursor, &mut self.scratch)?;
        let s = &mut self.scratch;
        s.leaf.clear();
        s.leaf.push(CURATED_TAG);
        push_len_prefixed(&mut s.leaf, &s.label);
        push_len_prefixed(&mut s.leaf, &s.data);
        self.accumulator.add(&s.leaf, &mut s.expanded);
        Ok(())
    }

    fn rows(&mut self, cursor: &mut Cursor<'_>) -> Result<u64, Malformed> {
        let rows_max = usize::try_from(PAGE_ROWS).map_err(|_| Malformed)?;
        let rows = cursor.elements(rows_max, |cursor| self.record(cursor))?;
        u64::try_from(rows).map_err(|_| Malformed)
    }

    fn entries(&mut self, cursor: &mut Cursor<'_>) -> Result<PageHead, Malformed> {
        let mut head = PageHead::default();
        cursor.members(RECORD_MEMBERS_MAX, |key, cursor| {
            match key.plain()? {
                b"pagination" => head.pagination = Some(pagination(cursor)?),
                b"data" => head.rows = Some(self.rows(cursor)?),
                _ => cursor.skip()?,
            }
            Ok(())
        })?;
        Ok(head)
    }

    pub fn feed_page(&mut self, page: u64, body: &[u8]) -> Result<(), DirError> {
        let part = Part::Records;
        if body.len() > PAGE_BODY_BYTES_MAX {
            return Err(DirError::TooLarge(part));
        }
        if page >= PAGES_MAX || self.pages_seen & (1 << page) != 0 {
            return Err(DirError::UnknownResponse);
        }
        let saved = (
            self.accumulator.clone(),
            self.arena.len(),
            self.kept.len(),
            self.total,
        );
        let fed = self.feed_unchecked(page, body);
        if fed.is_err() {
            let (accumulator, arena, kept, total) = saved;
            self.accumulator = accumulator;
            self.arena.truncate(arena);
            self.kept.truncate(kept);
            self.total = total;
        }
        fed
    }

    fn feed_unchecked(&mut self, page: u64, body: &[u8]) -> Result<(), DirError> {
        let part = Part::Records;
        let mut cursor = Cursor::new(body);
        let mut height = None;
        let mut head = None;
        cursor
            .members(RECORD_MEMBERS_MAX, |key, cursor| {
                match key.plain()? {
                    b"height" => height = Some(quoted_u64(cursor)?),
                    b"entries" => head = Some(self.entries(cursor)?),
                    _ => cursor.skip()?,
                }
                Ok(())
            })
            .and_then(|_| cursor.end())
            .map_err(|_| DirError::Malformed(part))?;
        if height != Some(self.height) {
            return Err(DirError::HeightMismatch(part));
        }
        let head = head.ok_or(DirError::Malformed(part))?;
        self.check_page(page, &head)?;
        if self.pages().is_some_and(|pages| page < pages) || dir_canary!("dir-counts-absent-pages")
        {
            self.pages_seen |= 1 << page;
        }
        Ok(())
    }

    fn check_page(&mut self, page: u64, head: &PageHead) -> Result<(), DirError> {
        let part = Part::Records;
        let (Some(pagination), Some(rows)) = (head.pagination, head.rows) else {
            return Err(DirError::Malformed(part));
        };
        if pagination.total > RECORDS_MAX {
            return Err(DirError::TooLarge(part));
        }
        if *self.total.get_or_insert(pagination.total) != pagination.total
            || pagination.page != page
        {
            return Err(DirError::Incomplete(part));
        }
        let expected = pagination
            .total
            .saturating_sub(page * PAGE_ROWS)
            .min(PAGE_ROWS);
        if rows != expected {
            return Err(DirError::Incomplete(part));
        }
        self.count += rows;
        Ok(())
    }

    pub fn is_complete(&self) -> bool {
        self.pages()
            .is_some_and(|pages| self.pages_seen == (1u64 << pages) - 1)
    }

    pub fn finish(mut self, signed: &[u8; LTHASH_BYTES]) -> Result<Records, DirError> {
        if !self.is_complete() || Some(self.count) != self.total {
            return Err(DirError::Incomplete(Part::Records));
        }
        if self.accumulator.to_bytes() != *signed && !dir_canary!("dir-skip-record-accumulator") {
            return Err(DirError::Accumulator(Part::Records));
        }
        self.kept.sort_unstable_by_key(|k| (k.node_id, k.label));
        Ok(Records {
            arena: self.arena,
            kept: self.kept,
        })
    }
}

#[derive(Clone, Copy, Default)]
struct Pagination {
    total: u64,
    page: u64,
}

#[derive(Default)]
struct PageHead {
    pagination: Option<Pagination>,
    rows: Option<u64>,
}

fn pagination(cursor: &mut Cursor<'_>) -> Result<Pagination, Malformed> {
    let (mut total, mut page) = (None, None);
    cursor.members(RECORD_MEMBERS_MAX, |key, cursor| {
        match key.plain()? {
            b"total" => total = Some(cursor.u64()?),
            b"page" => page = Some(cursor.u64()?),
            _ => cursor.skip()?,
        }
        Ok(())
    })?;
    Ok(Pagination {
        total: total.ok_or(Malformed)?,
        page: page.ok_or(Malformed)?,
    })
}

pub struct Identities {
    pub pairs: Vec<(u32, [u8; 32])>,
}

impl Identities {
    pub fn get(&self, node_id: u32) -> Option<&[u8; 32]> {
        let at = self
            .pairs
            .binary_search_by_key(&node_id, |(id, _)| *id)
            .ok()?;
        self.pairs.get(at).map(|(_, key)| key)
    }
}

pub fn parse_identities(height: u64, body: &[u8]) -> Result<Identities, DirError> {
    let part = Part::NodeIdentities;
    if body.len() > IDENTITIES_BODY_BYTES_MAX {
        return Err(DirError::TooLarge(part));
    }
    let mut cursor = Cursor::new(body);
    let mut label = None;
    let mut listed = false;
    let mut pairs = Vec::new();
    cursor
        .members(RECORD_MEMBERS_MAX, |key, cursor| {
            match key.plain()? {
                b"height" => label = Some(quoted_u64(cursor)?),
                b"node_identities" => {
                    listed = true;
                    cursor.members(IDENTITIES_MAX, |id, cursor| {
                        let id = super::json::digits_u64(id.plain()?)?;
                        let key = base58_32(cursor.string()?.plain()?).ok_or(Malformed)?;
                        pairs.push((u32::try_from(id).map_err(|_| Malformed)?, key));
                        Ok(())
                    })?;
                }
                _ => cursor.skip()?,
            }
            Ok(())
        })
        .and_then(|_| cursor.end())
        .map_err(|_| DirError::Malformed(part))?;
    if !listed {
        return Err(DirError::Malformed(part));
    }
    if label != Some(height) {
        return Err(DirError::HeightMismatch(part));
    }
    if !pairs.is_sorted_by_key(|(id, _)| *id) {
        pairs.sort_unstable_by_key(|(id, _)| *id);
    }
    if pairs
        .windows(2)
        .any(|w| w.first().map(|p| p.0) == w.get(1).map(|p| p.0))
    {
        return Err(DirError::Malformed(part));
    }
    Ok(Identities { pairs })
}

pub fn identities_hash(identities: &Identities) -> [u8; 32] {
    let mut buf = Vec::new();
    buf.reserve_exact(identities.pairs.len().min(IDENTITIES_MAX) * 36);
    for (id, key) in &identities.pairs {
        buf.extend_from_slice(&id.to_be_bytes());
        buf.extend_from_slice(key);
    }
    blake3_32(&buf)
}
