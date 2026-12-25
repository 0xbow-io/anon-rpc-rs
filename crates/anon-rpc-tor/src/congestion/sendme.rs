use alloc::collections::VecDeque;

use ct_choice::CtEq;

use crate::crypt::SendmeTag;

pub(crate) const EXPECTED_SENDMES_MAX: usize = 16_384;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SendmeError {
    Unexpected,
    TagMismatch,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ExpectedSendmes {
    pending: VecDeque<(SendmeTag, u64)>,
}

impl ExpectedSendmes {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    pub fn len(&self) -> usize {
        self.pending.len()
    }

    pub fn is_empty(&self) -> bool {
        self.pending.is_empty()
    }

    pub fn is_full(&self) -> bool {
        self.pending.len() >= EXPECTED_SENDMES_MAX
    }

    pub fn oldest(&self) -> Option<&SendmeTag> {
        match self.pending.front() {
            Some((tag, _)) => Some(tag),
            None => None,
        }
    }

    pub(crate) fn record(&mut self, tag: &SendmeTag, sent_us: u64) {
        assert!(!self.is_full());
        self.pending.push_back((*tag, sent_us));
    }

    pub(crate) fn validate(&mut self, tag: &[u8]) -> Result<u64, SendmeError> {
        let (expected, sent_us) = self.pending.front().ok_or(SendmeError::Unexpected)?;
        let same_len = expected.len() == tag.len();
        if !(same_len && expected.as_slice().ct_eq(tag).to_bool()) {
            return Err(SendmeError::TagMismatch);
        }
        let sent_us = *sent_us;
        self.pending.pop_front();
        Ok(sent_us)
    }
}
