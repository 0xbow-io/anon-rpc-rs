use crate::seq::Seq;

pub const RANGES_MAX: usize = 64;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Range {
    pub start: Seq,
    pub end: Seq,
    pub stamp: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RangesFull;

#[derive(Debug, Clone)]
pub struct Ranges {
    items: [Range; RANGES_MAX],
    len: usize,
    stamp: u32,
}

impl Default for Ranges {
    fn default() -> Ranges {
        Ranges {
            items: [Range {
                start: Seq(0),
                end: Seq(0),
                stamp: 0,
            }; RANGES_MAX],
            len: 0,
            stamp: 0,
        }
    }
}

impl Ranges {
    pub fn as_slice(&self) -> &[Range] {
        self.items.get(..self.len).unwrap_or(&[])
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn clear(&mut self) {
        self.len = 0;
    }

    pub fn covers(&self, start: Seq, end: Seq) -> bool {
        self.as_slice()
            .iter()
            .any(|range| range.start.le(start) && end.le(range.end))
    }

    pub fn insert(&mut self, start: Seq, end: Seq) -> Result<bool, RangesFull> {
        if end.le(start) {
            return Ok(false);
        }
        self.stamp = self.stamp.wrapping_add(1);
        let stamp = self.stamp;
        let mut merged = Range { start, end, stamp };
        let mut fresh = true;
        let mut kept = 0;
        for index in 0..self.len {
            let Some(&range) = self.items.get(index) else {
                break;
            };
            if range.end.lt(merged.start) || merged.end.lt(range.start) {
                if let Some(slot) = self.items.get_mut(kept) {
                    *slot = range;
                }
                kept += 1;
            } else {
                fresh = false;
                merged.start = merged.start.min(range.start);
                merged.end = merged.end.max(range.end);
            }
        }
        if kept >= RANGES_MAX {
            self.len = kept;
            return Err(RangesFull);
        }
        let mut at = kept;
        // Bound: `at` counts down from `kept`, below `RANGES_MAX`.
        while at > 0 {
            let Some(&before) = self.items.get(at - 1) else {
                break;
            };
            if before.start.lt(merged.start) {
                break;
            }
            if let Some(slot) = self.items.get_mut(at) {
                *slot = before;
            }
            at -= 1;
        }
        if let Some(slot) = self.items.get_mut(at) {
            *slot = merged;
        }
        self.len = kept + 1;
        Ok(fresh)
    }

    pub fn take_front_from(&mut self, point: Seq) -> Option<Seq> {
        let first = *self.as_slice().first()?;
        if point.lt(first.start) {
            return None;
        }
        self.remove(0);
        Some(first.end.max(point))
    }

    pub fn trim_below(&mut self, point: Seq) {
        let mut index = 0;
        // Bound: `index` counts up to `self.len`, at most `RANGES_MAX`.
        while index < self.len {
            let Some(range) = self.items.get_mut(index) else {
                break;
            };
            if range.end.le(point) {
                self.remove(index);
                continue;
            }
            if range.start.lt(point) {
                range.start = point;
            }
            index += 1;
        }
    }

    fn remove(&mut self, index: usize) {
        if index >= self.len {
            return;
        }
        if let Some(tail) = self.items.get_mut(index..self.len) {
            tail.rotate_left(1);
        }
        self.len -= 1;
    }

    pub fn newest(&self, count: usize, into: &mut [Range; 4]) -> usize {
        let mut taken = 0;
        let mut ceiling = u32::MAX;
        let mut ceiling_open = true;
        // Bound: at most `count`, at most 4, ranges are taken.
        while taken < count.min(into.len()) {
            let best = self
                .as_slice()
                .iter()
                .filter(|range| ceiling_open || range.stamp < ceiling)
                .max_by_key(|range| range.stamp);
            let Some(&best) = best else { break };
            if let Some(slot) = into.get_mut(taken) {
                *slot = best;
            }
            ceiling = best.stamp;
            ceiling_open = false;
            taken += 1;
        }
        taken
    }
}
