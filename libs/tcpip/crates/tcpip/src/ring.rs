use alloc::vec::Vec;

pub const RING_BYTES_MIN: usize = 4096;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RingFull;

#[derive(Debug, Default)]
pub struct Ring {
    buffer: Vec<u8>,
    head: usize,
    len: usize,
    span: usize,
    limit: usize,
}

impl Ring {
    pub fn new(limit: usize) -> Ring {
        Ring {
            buffer: Vec::new(),
            head: 0,
            len: 0,
            span: 0,
            limit,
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
        self.buffer.capacity()
    }

    fn grow_to(&mut self, needed: usize) -> Result<(), RingFull> {
        if needed > self.limit {
            return Err(RingFull);
        }
        let old = self.buffer.len();
        if needed <= old {
            return Ok(());
        }
        let target = needed
            .max(old + old / 2)
            .max(RING_BYTES_MIN)
            .div_ceil(RING_BYTES_MIN)
            .saturating_mul(RING_BYTES_MIN)
            .min(self.limit);
        self.buffer
            .try_reserve_exact(target - old)
            .map_err(|_| RingFull)?;
        self.buffer.resize(target, 0);
        let wrapped = self.head + self.span > old;
        if wrapped {
            let moved = old - self.head;
            let to = target - moved;
            self.buffer.copy_within(self.head..old, to);
            self.head = to;
        }
        Ok(())
    }

    pub fn reserve_span(&mut self, span: usize) -> Result<(), RingFull> {
        self.grow_to(span)
    }

    fn physical(&self, offset: usize) -> usize {
        let at = self.head + offset;
        if at >= self.buffer.len() {
            at - self.buffer.len()
        } else {
            at
        }
    }

    pub fn write_at(&mut self, offset: usize, data: &[u8]) -> Result<(), RingFull> {
        let end = offset.checked_add(data.len()).ok_or(RingFull)?;
        self.grow_to(end)?;
        self.span = self.span.max(end);
        let start = self.physical(offset);
        let first = data.len().min(self.buffer.len() - start);
        let (head, tail) = data.split_at(first);
        if let Some(into) = self.buffer.get_mut(start..start + first) {
            into.copy_from_slice(head);
        }
        if let Some(into) = self.buffer.get_mut(..tail.len()) {
            into.copy_from_slice(tail);
        }
        Ok(())
    }

    pub fn commit(&mut self, count: usize) {
        assert!(
            self.len + count <= self.buffer.len(),
            "commit within the ring"
        );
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

    pub fn slices(&self, offset: usize, count: usize) -> (&[u8], &[u8]) {
        self.raw_slices(offset, count.min(self.len.saturating_sub(offset)))
    }

    fn raw_slices(&self, offset: usize, count: usize) -> (&[u8], &[u8]) {
        if count == 0 || self.buffer.is_empty() {
            return (&[], &[]);
        }
        let start = self.physical(offset);
        let first = count.min(self.buffer.len() - start);
        let head = self.buffer.get(start..start + first).unwrap_or(&[]);
        let tail = self.buffer.get(..count - first).unwrap_or(&[]);
        (head, tail)
    }

    pub fn copy_out(&self, offset: usize, into: &mut [u8]) -> usize {
        let (head, tail) = self.slices(offset, into.len());
        let total = head.len() + tail.len();
        if let Some(target) = into.get_mut(..head.len()) {
            target.copy_from_slice(head);
        }
        if let Some(target) = into.get_mut(head.len()..total) {
            target.copy_from_slice(tail);
        }
        total
    }

    pub fn consume(&mut self, count: usize) {
        let count = count.min(self.len);
        self.len -= count;
        self.span -= count;
        if self.span == 0 {
            self.head = 0;
        } else {
            self.head = self.physical(count);
        }
    }

    pub fn read(&mut self, into: &mut [u8]) -> usize {
        let count = self.copy_out(0, into);
        self.consume(count);
        count
    }

    pub fn release_if_empty(&mut self) {
        if self.span == 0 {
            self.buffer = Vec::new();
            self.head = 0;
        }
    }
}
