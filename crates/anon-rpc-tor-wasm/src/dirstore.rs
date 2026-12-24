use alloc::vec::Vec;

pub const CONSENSUS_KEY: &str = "tor/dir/consensus";
pub const CERTS_KEY: &str = "tor/dir/certs";
pub const SEGMENTS_MAX: usize = 8;
pub const MD_KEYS: [&str; SEGMENTS_MAX] = [
    "tor/dir/md.0",
    "tor/dir/md.1",
    "tor/dir/md.2",
    "tor/dir/md.3",
    "tor/dir/md.4",
    "tor/dir/md.5",
    "tor/dir/md.6",
    "tor/dir/md.7",
];
pub const FOLD_AT: usize = 4;
pub const SEGMENT_TAG: [u8; 4] = *b"md1\n";
pub const SEGMENT_HEADER_LEN: usize = 28;
#[cfg(any(not(feature = "fuzz"), feature = "sim"))]
pub const MD_TEXT_LEN_MAX: usize = anon_rpc_tor::dir::DOCUMENTS_LEN_MAX;
#[cfg(all(feature = "fuzz", not(feature = "sim")))]
pub const MD_TEXT_LEN_MAX: usize = 1 << 10;
pub const NO_SEGMENT: u64 = 0;

const _: () = assert!(FOLD_AT < SEGMENTS_MAX);
const _: () = assert!(SEGMENT_HEADER_LEN == SEGMENT_TAG.len() + 3 * 8);

#[derive(Debug, Default)]
pub enum Read {
    #[default]
    Pending,
    Done(Option<Vec<u8>>),
}

impl Read {
    pub fn answer(&mut self, value: Option<Vec<u8>>) {
        if matches!(self, Self::Pending) {
            *self = Self::Done(value);
        }
    }

    pub fn is_done(&self) -> bool {
        matches!(self, Self::Done(_))
    }

    pub fn into_value(self) -> Option<Vec<u8>> {
        match self {
            Self::Pending => None,
            Self::Done(value) => value,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
    pub id: u64,
    pub prev: u64,
    pub offset: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Chain {
    pub last_id: u64,
    pub len_bytes: u64,
    pub count: usize,
}

impl Chain {
    pub fn first(id: u64, len_bytes: u64) -> Self {
        Self {
            last_id: id,
            len_bytes,
            count: 1,
        }
    }

    pub fn next(&self) -> Option<usize> {
        let index = self.count;
        let bound = if sim_canary!("wasm-dir-appends-past-bound") {
            SEGMENTS_MAX + 1
        } else {
            SEGMENTS_MAX
        };
        (index < bound).then_some(index.min(SEGMENTS_MAX - 1))
    }

    pub fn follows(&self, header: &Header) -> bool {
        let linked = header.prev == self.last_id || sim_canary!("wasm-dir-trusts-mixed-segment");
        linked && header.offset == self.len_bytes
    }
}

#[derive(Debug)]
pub struct Assembled {
    pub text: Vec<u8>,
    pub chain: Chain,
    pub ids: Vec<u64>,
}

pub fn head(header: Header) -> [u8; SEGMENT_HEADER_LEN] {
    let mut head = [0; SEGMENT_HEADER_LEN];
    let (tag, fields) = head.split_at_mut(SEGMENT_TAG.len());
    tag.copy_from_slice(&SEGMENT_TAG);
    for (slot, field) in
        fields
            .as_chunks_mut::<8>()
            .0
            .iter_mut()
            .zip([header.id, header.prev, header.offset])
    {
        slot.copy_from_slice(&field.to_le_bytes());
    }
    head
}

pub fn segment(header: Header, body: &[u8]) -> Vec<u8> {
    [&head(header)[..], body].concat()
}

fn field(value: &[u8], at: usize) -> Option<u64> {
    let bytes: [u8; 8] = value.get(at..at + 8)?.try_into().ok()?;
    Some(u64::from_le_bytes(bytes))
}

pub fn header(value: &[u8]) -> Option<Header> {
    if value.get(..SEGMENT_TAG.len())? != SEGMENT_TAG {
        return None;
    }
    let header = Header {
        id: field(value, SEGMENT_TAG.len())?,
        prev: field(value, SEGMENT_TAG.len() + 8)?,
        offset: field(value, SEGMENT_TAG.len() + 16)?,
    };
    (header.id != NO_SEGMENT).then_some(header)
}

fn body_len(value: &[u8]) -> u64 {
    u64::try_from(value.len().saturating_sub(SEGMENT_HEADER_LEN)).unwrap_or(u64::MAX)
}

pub fn assemble(segments: [Option<Vec<u8>>; SEGMENTS_MAX]) -> Option<Assembled> {
    let [first, rest @ ..] = segments;
    let mut text = first?;
    let head = header(&text)?;
    if head.prev != NO_SEGMENT
        || head.offset != 0
        || text.len() > SEGMENT_HEADER_LEN + MD_TEXT_LEN_MAX
    {
        return None;
    }
    let mut chain = Chain::first(head.id, body_len(&text));
    let mut ids = Vec::new();
    ids.push(head.id);
    text.drain(..SEGMENT_HEADER_LEN);
    for value in rest {
        let Some(value) = value else {
            break;
        };
        let Some(next) = header(&value).filter(|next| chain.follows(next)) else {
            break;
        };
        let body = value.get(SEGMENT_HEADER_LEN..).unwrap_or_default();
        if text.len() + body.len() > MD_TEXT_LEN_MAX {
            break;
        }
        text.extend_from_slice(body);
        chain = Chain {
            last_id: next.id,
            len_bytes: chain.len_bytes + body_len(&value),
            count: chain.count + 1,
        };
        ids.push(next.id);
    }
    assert!(
        u64::try_from(text.len()).is_ok_and(|len| len == chain.len_bytes),
        "a chain's length is the text it assembled"
    );
    assert!(chain.count <= SEGMENTS_MAX, "a chain fits the segment keys");
    Some(Assembled { text, chain, ids })
}

pub fn md_index(key: &str) -> Option<usize> {
    MD_KEYS.iter().position(|name| *name == key)
}

pub fn is_document_key(key: &str) -> bool {
    key == CONSENSUS_KEY || key == CERTS_KEY || md_index(key).is_some()
}
