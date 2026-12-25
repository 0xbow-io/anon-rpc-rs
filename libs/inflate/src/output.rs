use alloc::vec::Vec;

pub(crate) const MATCH_MAX_BYTES: usize = 258;
pub(crate) const SLACK_BYTES: usize = 16;
const AHEAD_MAX_BYTES: usize = 4096;
const WORD_BYTES: usize = 8;
pub(crate) const CHUNK_BYTES: usize = 16;
pub(crate) const CHUNKED_MATCH_MAX_BYTES: usize = MATCH_MAX_BYTES.next_multiple_of(CHUNK_BYTES);
const _: () = assert!(2 * WORD_BYTES == SLACK_BYTES);
const _: () = assert!(CHUNK_BYTES <= SLACK_BYTES);
const _: () = assert!(CHUNKED_MATCH_MAX_BYTES.is_multiple_of(CHUNK_BYTES));
const _: () = assert!(CHUNKED_MATCH_MAX_BYTES >= MATCH_MAX_BYTES);
const _: () = assert!(CHUNKED_MATCH_MAX_BYTES - MATCH_MAX_BYTES < CHUNK_BYTES);
const _: () = assert!(AHEAD_MAX_BYTES >= CHUNKED_MATCH_MAX_BYTES);

pub(crate) struct Output<'a> {
    pub(crate) bytes: &'a mut Vec<u8>,
    pub(crate) start: usize,
    pub(crate) at: usize,
    pub(crate) end: usize,
}

impl Output<'_> {
    pub(crate) fn room(&self) -> usize {
        self.end - self.at
    }

    pub(crate) fn ready(&mut self, count: usize) {
        if self.bytes.len() < self.at + count + SLACK_BYTES {
            let ahead = (self.at - self.start).min(AHEAD_MAX_BYTES);
            let length = self.at + count + SLACK_BYTES + ahead;
            self.bytes.resize(length.min(self.bytes.capacity()), 0);
        }
    }

    pub(crate) fn push(&mut self, byte: u8) {
        if let Some(slot) = self.bytes.get_mut(self.at) {
            *slot = byte;
        }
        self.at += 1;
        assert!(
            self.at <= self.bytes.len(),
            "a push lands on a readied byte"
        );
    }

    pub(crate) fn extend(&mut self, bytes: &[u8]) {
        self.ready(bytes.len());
        let end = self.at + bytes.len();
        if let Some(slots) = self.bytes.get_mut(self.at..end) {
            slots.copy_from_slice(bytes);
        }
        self.at = end;
        assert!(
            self.at <= self.bytes.len(),
            "an extend lands on readied bytes"
        );
    }

    pub(crate) fn copy_back(&mut self, distance: usize, count: usize) {
        self.at = copy_back(self.bytes, self.at, distance, count);
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "the caller checked the distance against the output and readied `count` bytes"
)]
pub(crate) fn copy_back(bytes: &mut [u8], to: usize, distance: usize, count: usize) -> usize {
    assert!(distance >= 1, "a match reaches back at least one byte");
    assert!(distance <= to, "a match reaches back within the output");
    assert!(to + count <= bytes.len(), "a match lands on readied bytes");
    let (mut from, mut to, end) = (to - distance, to, to + count);
    if distance < WORD_BYTES && count > WORD_BYTES && end + WORD_BYTES <= bytes.len() {
        for at in to..to + WORD_BYTES {
            bytes[at] = bytes[at - distance];
        }
        to += WORD_BYTES;
        from = to - WORD_BYTES.next_multiple_of(distance);
    }
    if to - from >= SLACK_BYTES && end + SLACK_BYTES <= bytes.len() {
        copy_words::<SLACK_BYTES>(bytes, from, to, end);
    } else if to - from >= WORD_BYTES && end + WORD_BYTES <= bytes.len() {
        copy_words::<WORD_BYTES>(bytes, from, to, end);
    } else {
        // Bound: `to` rises by one each pass up to `end`.
        while to < end {
            bytes[to] = bytes[from];
            (from, to) = (from + 1, to + 1);
        }
    }
    end
}

pub(crate) fn copy_chunks(bytes: &mut [u8], to: usize, distance: usize, count: usize) -> usize {
    assert!(
        distance >= CHUNK_BYTES,
        "a chunked match reaches a whole chunk back"
    );
    assert!(
        distance <= to,
        "a chunked match reaches back within the output"
    );
    assert!(
        count <= MATCH_MAX_BYTES,
        "a chunked match is at most 258 bytes"
    );
    let window = bytes.get_mut(to - distance..to + CHUNKED_MATCH_MAX_BYTES);
    assert!(window.is_some(), "a chunked match lands on readied bytes");
    let Some(window) = window else {
        return to + count;
    };
    let mut at = 0;
    // Bound: `at` rises by a chunk each pass up to `count`, at most 258.
    while at < count {
        window.copy_within(at..at + CHUNK_BYTES, distance + at);
        at += CHUNK_BYTES;
    }
    to + count
}

#[expect(
    clippy::indexing_slicing,
    reason = "each word starts below `end`, and `N` bytes past `end` are readied"
)]
fn copy_words<const N: usize>(bytes: &mut [u8], mut from: usize, mut to: usize, end: usize) {
    // Bound: `to` rises by `N` each pass up to `end`.
    while to < end {
        let word: [u8; N] = bytes[from..from + N].try_into().unwrap_or([0; N]);
        bytes[to..to + N].copy_from_slice(&word);
        (from, to) = (from + N, to + N);
    }
}
