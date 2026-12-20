use alloc::vec::Vec;

use crate::path::params::{L2_POOL_MAX, VanguardParams};
use crate::path::random::{self, NANOS_PER_SEC};
use crate::path::relay::RelayIds;
use crate::path::select::{Directory, Exclusion, Selector, Usage};
use crate::rng::{Drbg, RetriesExhausted};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Vanguard {
    pub ids: RelayIds,
    pub expires_s: u64,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct VanguardSet {
    vanguards: Vec<Vanguard>,
}

impl VanguardSet {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn from_vanguards(vanguards: Vec<Vanguard>) -> Option<Self> {
        let unique = vanguards
            .iter()
            .enumerate()
            .all(|(i, v)| vanguards.iter().skip(i + 1).all(|w| w.ids != v.ids));
        (unique && vanguards.len() <= L2_POOL_MAX as usize).then_some(Self { vanguards })
    }

    pub fn vanguards(&self) -> &[Vanguard] {
        &self.vanguards
    }

    pub fn is_empty(&self) -> bool {
        self.vanguards.is_empty()
    }

    pub fn next_expiry_s(&self) -> Option<u64> {
        self.vanguards.iter().map(|v| v.expires_s).min()
    }

    pub(crate) fn remove_expired(&mut self, now_s: u64) -> usize {
        let before = self.vanguards.len();
        self.vanguards.retain(|v| v.expires_s > now_s);
        before - self.vanguards.len()
    }

    pub fn update(
        &mut self,
        rng: &mut Drbg,
        dir: &Directory<'_>,
        now_s: u64,
    ) -> Result<(), RetriesExhausted> {
        self.remove_expired(now_s);
        self.vanguards
            .retain(|v| dir.ids_listed(&v.ids) != Some(false));
        let params = dir.params().vanguard;
        let target = usize::try_from(params.l2_count.min(L2_POOL_MAX)).unwrap_or(0);
        let deficit = target.saturating_sub(self.vanguards.len());
        if deficit == 0 {
            return Ok(());
        }
        let exclusion = Exclusion::identities(self.vanguards.iter().map(|v| v.ids));
        let chosen =
            Selector::new(Usage::vanguard(), exclusion).select_n_relays(rng, dir, deficit)?;
        for index in chosen {
            let Some(ids) = dir.relay(index).and_then(crate::path::relay::Relay::ids) else {
                continue;
            };
            let lifetime_ns = lifetime_ns(rng, &params)?;
            let expires_s = now_s.saturating_add(lifetime_ns.div_ceil(NANOS_PER_SEC));
            self.vanguards.push(Vanguard { ids, expires_s });
        }
        assert!(self.vanguards.len() <= L2_POOL_MAX as usize);
        Ok(())
    }

    pub fn pick(
        &self,
        rng: &mut Drbg,
        dir: &Directory<'_>,
        selector: &Selector<'_>,
    ) -> Option<usize> {
        let good: Vec<usize> = self
            .vanguards
            .iter()
            .filter_map(|v| dir.by_ids(&v.ids))
            .filter(|&index| {
                dir.relay(index)
                    .is_some_and(|relay| selector.permits(dir, relay))
            })
            .collect();
        if good.is_empty() {
            return None;
        }
        good.get(random::index_below(rng, good.len())).copied()
    }
}

pub fn lifetime_ns(rng: &mut Drbg, params: &VanguardParams) -> Result<u64, RetriesExhausted> {
    let first =
        random::duration_ns_inclusive(rng, params.l2_lifetime_min_s, params.l2_lifetime_max_s)?;
    let second =
        random::duration_ns_inclusive(rng, params.l2_lifetime_min_s, params.l2_lifetime_max_s)?;
    Ok(first.max(second))
}
