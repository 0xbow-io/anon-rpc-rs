use alloc::vec::Vec;

const FIRST_BYTES: usize = 128;
const FIRST_LINES: usize = 8;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Line {
    start: u32,
    name_end: u32,
    value_end: u32,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Fields {
    bytes: Vec<u8>,
    lines: Vec<Line>,
}

fn at(offset: u32) -> usize {
    usize::try_from(offset).unwrap_or(usize::MAX)
}

fn offset(length: usize) -> u32 {
    let offset = u32::try_from(length);
    assert!(
        offset.is_ok(),
        "a field list stays under HEADER_LIST_BYTES_MAX"
    );
    offset.unwrap_or(u32::MAX)
}

impl Fields {
    pub fn new() -> Fields {
        Fields::default()
    }

    pub fn len(&self) -> usize {
        self.lines.len()
    }

    pub fn is_empty(&self) -> bool {
        self.lines.is_empty()
    }

    pub fn byte_count(&self) -> usize {
        self.bytes.len()
    }

    pub fn capacity_bytes(&self) -> usize {
        self.bytes.capacity() + self.lines.capacity() * size_of::<Line>()
    }

    pub fn get(&self, index: usize) -> Option<(&[u8], &[u8])> {
        let line = self.lines.get(index)?;
        let name = self.bytes.get(at(line.start)..at(line.name_end))?;
        let value = self.bytes.get(at(line.name_end)..at(line.value_end))?;
        Some((name, value))
    }

    pub fn iter(&self) -> impl Iterator<Item = (&[u8], &[u8])> {
        (0..self.lines.len()).filter_map(|index| self.get(index))
    }

    pub(crate) fn reserve(&mut self, block_bytes: usize, bytes_max: usize) {
        let bytes = block_bytes
            .saturating_mul(2)
            .clamp(FIRST_BYTES, bytes_max.max(FIRST_BYTES));
        self.bytes.reserve(bytes.saturating_sub(self.bytes.len()));
        self.lines
            .reserve(FIRST_LINES.saturating_sub(self.lines.len()));
    }

    pub fn clear(&mut self) {
        self.bytes.clear();
        self.lines.clear();
    }

    pub(crate) fn mark(&self) -> usize {
        self.bytes.len()
    }

    pub(crate) fn bytes_from(&self, mark: usize) -> &[u8] {
        self.bytes.get(mark..).unwrap_or_default()
    }

    pub(crate) fn scratch(&mut self) -> &mut Vec<u8> {
        &mut self.bytes
    }

    pub(crate) fn truncate(&mut self, mark: usize) {
        assert!(mark <= self.bytes.len(), "a mark lies within the bytes");
        self.bytes.truncate(mark);
    }

    pub(crate) fn push_split(&mut self, start: usize, name_end: usize) {
        assert!(
            start <= name_end && name_end <= self.bytes.len(),
            "a written field lies in the bytes"
        );
        self.lines.push(Line {
            start: offset(start),
            name_end: offset(name_end),
            value_end: offset(self.bytes.len()),
        });
    }

    pub(crate) fn remove_first(&mut self) {
        let Some(first) = self.lines.first().copied() else {
            return;
        };
        self.lines.remove(0);
        if first.start == 0 {
            let removed = first.value_end;
            self.bytes.drain(..at(removed));
            for line in &mut self.lines {
                line.start -= removed;
                line.name_end -= removed;
                line.value_end -= removed;
            }
        }
    }
}
