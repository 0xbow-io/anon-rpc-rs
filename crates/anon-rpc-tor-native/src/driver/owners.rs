use std::collections::BTreeMap;

use crate::bounds::OWNERS_MAX;

#[derive(Default)]
pub(super) struct Owners {
    by_key: BTreeMap<u64, (u64, u64)>,
    by_age: BTreeMap<u64, u64>,
    next_stamp: u64,
}

impl Owners {
    pub(super) fn own(&mut self, isolation: u64, owner: u64) {
        if let Some((_, stamp)) = self.by_key.remove(&isolation) {
            self.by_age.remove(&stamp);
        }
        if self.by_key.len() >= OWNERS_MAX
            && let Some((_, oldest)) = self.by_age.pop_first()
        {
            self.by_key.remove(&oldest);
        }
        let stamp = self.next_stamp;
        self.next_stamp = self.next_stamp.wrapping_add(1);
        self.by_key.insert(isolation, (owner, stamp));
        self.by_age.insert(stamp, isolation);
        assert!(self.by_key.len() <= OWNERS_MAX);
        assert_eq!(self.by_key.len(), self.by_age.len());
    }

    pub(super) fn owner_of(&self, isolation: u64) -> Option<u64> {
        self.by_key.get(&isolation).map(|(owner, _)| *owner)
    }

    pub(super) fn forget(&mut self, owner: u64) {
        self.by_key.retain(|_, (kept, _)| *kept != owner);
        let by_key = &self.by_key;
        self.by_age
            .retain(|_, isolation| by_key.contains_key(isolation));
    }
}
