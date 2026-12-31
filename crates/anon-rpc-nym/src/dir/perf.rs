use alloc::boxed::Box;
use alloc::vec::Vec;

use super::error::{DirError, Part};
use super::hash::LTHASH_BYTES;
use super::json::{Cursor, Malformed, quoted_u64};
use super::lthash::LtHash16;

pub const SCORE_PAGE_ROWS: u64 = 500;

pub const SCORE_PAGES_MAX: u64 = 16;

pub const SCORE_PAGE_BODY_BYTES_MAX: usize = 256 * 1024;

pub const MIN_PERFORMANCE_PERCENT: u8 = 50;

const DECIMAL_PLACES: usize = 18;

const ATOMICS_PER_PERCENT: u128 = 10_000_000_000_000_000;

const ATOMICS_ONE: u128 = 1_000_000_000_000_000_000;

const LEAF_TAG: u8 = 1;

const LEAF_BYTES: usize = 26;

const MEMBERS_MAX: usize = 8;

pub fn decimal_atomics(text: &[u8]) -> Option<u128> {
    let (whole, fraction) = match text.iter().position(|&b| b == b'.') {
        Some(dot) => (text.get(..dot)?, text.get(dot + 1..)?),
        None => (text, &[][..]),
    };
    let plain_whole = !whole.is_empty() && (whole.len() == 1 || whole.first() != Some(&b'0'));
    if !plain_whole
        || fraction.len() > DECIMAL_PLACES
        || (text.contains(&b'.') && fraction.is_empty())
    {
        return None;
    }
    let mut value = 0u128;
    for &digit in whole.iter().chain(fraction) {
        if !digit.is_ascii_digit() {
            return None;
        }
        value = value
            .checked_mul(10)?
            .checked_add(u128::from(digit - b'0'))?;
    }
    let scale = 10u128.checked_pow(u32::try_from(DECIMAL_PLACES - fraction.len()).ok()?)?;
    value.checked_mul(scale).filter(|&v| v <= ATOMICS_ONE)
}

pub fn percent(atomics: u128) -> u8 {
    u8::try_from(atomics / ATOMICS_PER_PERCENT).unwrap_or(u8::MAX)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Score {
    pub node_id: u32,
    pub epoch_id: u32,
    pub atomics: Option<u128>,
}

impl Score {
    pub fn leaf(&self) -> [u8; LEAF_BYTES] {
        let mut leaf = [0u8; LEAF_BYTES];
        let parts: [&[u8]; 5] = [
            &[LEAF_TAG],
            &self.node_id.to_be_bytes(),
            &self.epoch_id.to_be_bytes(),
            &[u8::from(self.atomics.is_some())],
            &self.atomics.unwrap_or(0).to_be_bytes(),
        ];
        for (slot, byte) in leaf
            .iter_mut()
            .zip(parts.iter().flat_map(|part| part.iter()))
        {
            *slot = *byte;
        }
        leaf
    }
}

fn score_row(cursor: &mut Cursor<'_>) -> Result<Score, Malformed> {
    let (mut node_id, mut epoch_id, mut atomics) = (None, None, None);
    cursor.members(MEMBERS_MAX, |key, cursor| {
        match key.plain()? {
            b"node_id" => node_id = Some(u32::try_from(cursor.u64()?).map_err(|_| Malformed)?),
            b"epoch_id" => epoch_id = Some(u32::try_from(cursor.u64()?).map_err(|_| Malformed)?),
            b"score" => {
                atomics = Some(cursor.null_or(|cursor| {
                    decimal_atomics(cursor.string()?.plain()?).ok_or(Malformed)
                })?);
            }
            _ => cursor.skip()?,
        }
        Ok(())
    })?;
    Ok(Score {
        node_id: node_id.ok_or(Malformed)?,
        epoch_id: epoch_id.ok_or(Malformed)?,
        atomics: atomics.ok_or(Malformed)?,
    })
}

pub struct ScoreSet {
    height: u64,
    total: Option<u64>,
    pages_seen: u64,
    scores: Vec<Score>,
}

pub struct Scores {
    pub scores: Vec<Score>,
}

impl Scores {
    pub fn percent(&self, node_id: u32) -> Option<u8> {
        let at = self
            .scores
            .binary_search_by_key(&node_id, |s| s.node_id)
            .ok()?;
        self.scores.get(at)?.atomics.map(percent)
    }
}

impl ScoreSet {
    pub fn new(height: u64) -> Self {
        Self {
            height,
            total: None,
            pages_seen: 0,
            scores: Vec::new(),
        }
    }

    pub fn pages(&self) -> Option<u64> {
        self.total
            .map(|total| total.div_ceil(SCORE_PAGE_ROWS).max(1))
    }

    fn parse(body: &[u8]) -> Result<(u64, u64, u64, Vec<Score>), Malformed> {
        let mut cursor = Cursor::new(body);
        let (mut height, mut total, mut page) = (None, None, None);
        let mut rows = Vec::new();
        cursor.members(MEMBERS_MAX, |key, cursor| {
            match key.plain()? {
                b"height" => height = Some(quoted_u64(cursor)?),
                b"entries" => {
                    cursor.members(MEMBERS_MAX, |key, cursor| {
                        match key.plain()? {
                            b"pagination" => cursor.members(MEMBERS_MAX, |key, cursor| {
                                match key.plain()? {
                                    b"total" => total = Some(cursor.u64()?),
                                    b"page" => page = Some(cursor.u64()?),
                                    _ => cursor.skip()?,
                                }
                                Ok(())
                            })?,
                            b"data" => cursor.elements(500, |cursor| {
                                rows.push(score_row(cursor)?);
                                Ok(())
                            })?,
                            _ => return cursor.skip(),
                        };
                        Ok(())
                    })?;
                }
                _ => cursor.skip()?,
            }
            Ok(())
        })?;
        cursor.end()?;
        Ok((
            height.ok_or(Malformed)?,
            total.ok_or(Malformed)?,
            page.ok_or(Malformed)?,
            rows,
        ))
    }

    pub fn feed_page(&mut self, page: u64, body: &[u8]) -> Result<(), DirError> {
        let part = Part::PerformanceRecords;
        if body.len() > SCORE_PAGE_BODY_BYTES_MAX {
            return Err(DirError::TooLarge(part));
        }
        if page >= SCORE_PAGES_MAX || self.pages_seen & (1 << page) != 0 {
            return Err(DirError::UnknownResponse);
        }
        let (height, total, page_label, rows) =
            Self::parse(body).map_err(|_| DirError::Malformed(part))?;
        if height != self.height {
            return Err(DirError::HeightMismatch(part));
        }
        if total > SCORE_PAGE_ROWS * SCORE_PAGES_MAX {
            return Err(DirError::TooLarge(part));
        }
        let expected = total
            .saturating_sub(page * SCORE_PAGE_ROWS)
            .min(SCORE_PAGE_ROWS);
        let rows_len = u64::try_from(rows.len()).unwrap_or(u64::MAX);
        if self.total.is_some_and(|t| t != total) || page_label != page || rows_len != expected {
            return Err(DirError::Incomplete(part));
        }
        self.total = Some(total);
        self.pages_seen |= 1 << page;
        self.scores.extend(rows);
        Ok(())
    }

    pub fn is_complete(&self) -> bool {
        self.pages()
            .is_some_and(|pages| self.pages_seen == (1u64 << pages) - 1)
    }

    pub fn finish(mut self, signed: &[u8; LTHASH_BYTES]) -> Result<Scores, DirError> {
        let part = Part::PerformanceRecords;
        if !self.is_complete() {
            return Err(DirError::Incomplete(part));
        }
        let mut accumulator = LtHash16::new();
        let mut expanded = Box::new([0u8; LTHASH_BYTES]);
        for score in &self.scores {
            accumulator.add(&score.leaf(), &mut expanded);
        }
        if accumulator.to_bytes() != *signed && !dir_canary!("dir-skip-score-accumulator") {
            return Err(DirError::Accumulator(part));
        }
        self.scores.sort_unstable_by_key(|s| s.node_id);
        if self
            .scores
            .windows(2)
            .any(|w| w.first().map(|s| s.node_id) == w.get(1).map(|s| s.node_id))
        {
            return Err(DirError::Accumulator(part));
        }
        Ok(Scores {
            scores: self.scores,
        })
    }
}
