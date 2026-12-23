use alloc::collections::VecDeque;
use alloc::vec::Vec;

pub(crate) const ENTRY_OVERHEAD_BYTES: usize = 32;
const FIRST_BYTES: usize = 256;
const FIRST_ENTRIES: usize = 8;

pub(crate) const STATIC: [(&[u8], &[u8]); 61] = [
    (b":authority", b""),
    (b":method", b"GET"),
    (b":method", b"POST"),
    (b":path", b"/"),
    (b":path", b"/index.html"),
    (b":scheme", b"http"),
    (b":scheme", b"https"),
    (b":status", b"200"),
    (b":status", b"204"),
    (b":status", b"206"),
    (b":status", b"304"),
    (b":status", b"400"),
    (b":status", b"404"),
    (b":status", b"500"),
    (b"accept-charset", b""),
    (b"accept-encoding", b"gzip, deflate"),
    (b"accept-language", b""),
    (b"accept-ranges", b""),
    (b"accept", b""),
    (b"access-control-allow-origin", b""),
    (b"age", b""),
    (b"allow", b""),
    (b"authorization", b""),
    (b"cache-control", b""),
    (b"content-disposition", b""),
    (b"content-encoding", b""),
    (b"content-language", b""),
    (b"content-length", b""),
    (b"content-location", b""),
    (b"content-range", b""),
    (b"content-type", b""),
    (b"cookie", b""),
    (b"date", b""),
    (b"etag", b""),
    (b"expect", b""),
    (b"expires", b""),
    (b"from", b""),
    (b"host", b""),
    (b"if-match", b""),
    (b"if-modified-since", b""),
    (b"if-none-match", b""),
    (b"if-range", b""),
    (b"if-unmodified-since", b""),
    (b"last-modified", b""),
    (b"link", b""),
    (b"location", b""),
    (b"max-forwards", b""),
    (b"proxy-authenticate", b""),
    (b"proxy-authorization", b""),
    (b"range", b""),
    (b"referer", b""),
    (b"refresh", b""),
    (b"retry-after", b""),
    (b"server", b""),
    (b"set-cookie", b""),
    (b"strict-transport-security", b""),
    (b"transfer-encoding", b""),
    (b"user-agent", b""),
    (b"vary", b""),
    (b"via", b""),
    (b"www-authenticate", b""),
];

pub(crate) const STATIC_LEN: usize = STATIC.len();

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Match {
    Field(usize),
    Name(usize),
    None,
}

#[derive(Clone, Copy, Debug)]
struct Entry {
    start: usize,
    name_bytes: usize,
    value_bytes: usize,
}

impl Entry {
    fn size(&self) -> usize {
        self.name_bytes + self.value_bytes + ENTRY_OVERHEAD_BYTES
    }

    fn end(&self) -> usize {
        self.start + self.name_bytes + self.value_bytes
    }
}

#[derive(Debug)]
pub(crate) struct Table {
    bytes: Vec<u8>,
    entries: VecDeque<Entry>,
    size: usize,
    max: usize,
}

impl Table {
    pub(crate) fn new(max: usize) -> Table {
        Table {
            bytes: Vec::new(),
            entries: VecDeque::new(),
            size: 0,
            max,
        }
    }

    pub(crate) fn max(&self) -> usize {
        self.max
    }

    pub(crate) fn size(&self) -> usize {
        self.size
    }

    pub(crate) fn len(&self) -> usize {
        self.entries.len()
    }

    pub(crate) fn get(&self, index: usize) -> Option<(&[u8], &[u8])> {
        if index == 0 {
            return None;
        }
        if index <= STATIC_LEN {
            return STATIC.get(index - 1).copied();
        }
        let back = index - STATIC_LEN;
        let at = self.entries.len().checked_sub(back)?;
        let entry = self.entries.get(at)?;
        let name = self
            .bytes
            .get(entry.start..entry.start + entry.name_bytes)?;
        let value = self
            .bytes
            .get(entry.start + entry.name_bytes..entry.end())?;
        Some((name, value))
    }

    pub(crate) fn set_max(&mut self, max: usize) {
        self.max = max;
        self.evict_to(max);
    }

    pub(crate) fn insert(&mut self, name: &[u8], value: &[u8]) {
        let size = name.len() + value.len() + ENTRY_OVERHEAD_BYTES;
        if size > self.max {
            self.evict_to(0);
            return;
        }
        self.evict_to(self.max - size);
        self.compact();
        if self.bytes.capacity() == 0 {
            self.bytes.reserve(FIRST_BYTES.min(self.max));
            self.entries.reserve(FIRST_ENTRIES);
        }
        let start = self.bytes.len();
        self.bytes.extend_from_slice(name);
        self.bytes.extend_from_slice(value);
        self.entries.push_back(Entry {
            start,
            name_bytes: name.len(),
            value_bytes: value.len(),
        });
        self.size += size;
        assert!(self.size <= self.max, "a table holds at most its maximum");
    }

    fn evict_to(&mut self, target: usize) {
        // Bound: each turn removes one of the table's entries.
        while self.size > target {
            let Some(oldest) = self.entries.pop_front() else {
                break;
            };
            self.size -= oldest.size();
        }
        if self.entries.is_empty() {
            assert!(self.size == 0, "an empty table has no size");
            self.bytes.clear();
        }
    }

    fn compact(&mut self) {
        let Some(oldest) = self.entries.front() else {
            return;
        };
        let dead = oldest.start;
        if dead < self.max {
            return;
        }
        self.bytes.drain(..dead);
        for entry in &mut self.entries {
            entry.start -= dead;
        }
    }

    pub(crate) fn find(&self, name: &[u8], value: &[u8]) -> Match {
        let mut found = Match::None;
        for (at, (known_name, known_value)) in STATIC.iter().enumerate() {
            if *known_name != name {
                continue;
            }
            if *known_value == value {
                return Match::Field(at + 1);
            }
            if found == Match::None {
                found = Match::Name(at + 1);
            }
        }
        for back in 1..=self.entries.len() {
            let Some((known_name, known_value)) = self.get(STATIC_LEN + back) else {
                break;
            };
            if known_name != name {
                continue;
            }
            if known_value == value {
                return Match::Field(STATIC_LEN + back);
            }
            if found == Match::None {
                found = Match::Name(STATIC_LEN + back);
            }
        }
        found
    }
}
