use alloc::boxed::Box;
use alloc::collections::VecDeque;
use alloc::vec::Vec;

pub const PAGE_BYTES: usize = 4096;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RingFull;

type Page = Box<[u8]>;

#[derive(Debug, Default)]
pub struct Ring {
    pages: VecDeque<Option<Page>>,
    spare: Option<Page>,
    head: usize,
    len: usize,
    limit: usize,
}

fn page() -> Result<Page, RingFull> {
    let mut page = Vec::new();
    page.try_reserve_exact(PAGE_BYTES).map_err(|_| RingFull)?;
    page.resize(PAGE_BYTES, 0);
    Ok(page.into_boxed_slice())
}

impl Ring {
    pub fn new(limit: usize) -> Ring {
        Ring {
            limit,
            ..Ring::default()
        }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn limit(&self) -> usize {
        self.limit
    }

    pub fn free(&self) -> usize {
        self.limit - self.len
    }

    pub fn allocated(&self) -> usize {
        let held = self.pages.iter().chain([&self.spare]).flatten().count();
        held * PAGE_BYTES + self.pages.capacity() * size_of::<Option<Page>>()
    }

    fn page_at(&mut self, index: usize) -> Result<&mut Page, RingFull> {
        // Bound: one pass per page up to the limit, which `write_at` checks.
        while self.pages.len() <= index {
            self.pages.push_back(None);
        }
        let slot = self.pages.get_mut(index).ok_or(RingFull)?;
        if slot.is_none() {
            *slot = Some(match self.spare.take() {
                Some(spare) => spare,
                None => page()?,
            });
        }
        slot.as_mut().ok_or(RingFull)
    }

    pub fn write_at(&mut self, offset: usize, data: &[u8]) -> Result<(), RingFull> {
        let end = offset.checked_add(data.len()).ok_or(RingFull)?;
        if end > self.limit {
            return Err(RingFull);
        }
        let mut at = self.head + offset;
        let mut rest = data;
        // Bound: one pass per page the data touches.
        while !rest.is_empty() {
            let within = at % PAGE_BYTES;
            let count = rest.len().min(PAGE_BYTES - within);
            let (now, later) = rest.split_at(count);
            let into = self.page_at(at / PAGE_BYTES)?;
            into.get_mut(within..within + count)
                .ok_or(RingFull)?
                .copy_from_slice(now);
            at += count;
            rest = later;
        }
        Ok(())
    }

    pub fn commit(&mut self, count: usize) {
        assert!(self.len + count <= self.limit, "commit within the ring");
        self.len += count;
    }

    pub fn push(&mut self, data: &[u8]) -> usize {
        let count = data.len().min(self.free());
        let Some(accepted) = data.get(..count) else {
            return 0;
        };
        if self.write_at(self.len, accepted).is_err() {
            return 0;
        }
        self.len += count;
        count
    }

    fn slice(&self, at: usize, count: usize) -> &[u8] {
        let within = at % PAGE_BYTES;
        let count = count.min(PAGE_BYTES - within);
        let page = self.pages.get(at / PAGE_BYTES).and_then(Option::as_ref);
        page.and_then(|page| page.get(within..within + count))
            .unwrap_or(&[])
    }

    pub fn slices(&self, offset: usize, count: usize) -> (&[u8], &[u8]) {
        let count = count.min(self.len.saturating_sub(offset));
        let first = self.slice(self.head + offset, count);
        let second = self.slice(self.head + offset + first.len(), count - first.len());
        (first, second)
    }

    pub fn consume(&mut self, count: usize) {
        let count = count.min(self.len);
        self.len -= count;
        self.head += count;
        // Bound: one pass per page that the count leaves behind.
        while self.head >= PAGE_BYTES {
            self.head -= PAGE_BYTES;
            let left = self.pages.pop_front().flatten();
            self.spare = self.spare.take().or(left);
        }
    }
}
