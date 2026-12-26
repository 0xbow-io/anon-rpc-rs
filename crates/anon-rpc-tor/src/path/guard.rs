use alloc::vec::Vec;

use crate::path::params::{GuardParams, SAMPLE_MAX};
use crate::path::random::{self, NANOS_PER_SEC};
use crate::path::relay::{Relay, RelayIds};
use crate::path::select::{Directory, Exclusion, RelayId, Selector, Usage};
use crate::path::weights::WeightRole;
use crate::rng::{Drbg, RetriesExhausted};

pub(crate) const PRIMARY_RETRY_MS_FLOOR: u32 = 30_000;
pub(crate) const NONPRIMARY_RETRY_MS_FLOOR: u32 = 150_000;
pub(crate) const DIR_RETRY_MS_FLOOR: u32 = 60_000;
const RETRY_LOW_MS_MIN: u32 = 1_000;
const RETRY_LOW_MS_MAX: u32 = u32::MAX - 1;
const RETRY_MULTIPLIER: u32 = 3;
const TIME_ROUND_S: u64 = 10;
const LIFETIME_JITTER_DIVISOR: u64 = 10;

const _: () = assert!(RETRY_LOW_MS_MIN <= RETRY_LOW_MS_MAX);
const _: () = assert!(RETRY_LOW_MS_MAX < u32::MAX);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Now {
    pub wall_s: u64,
    pub mono_ms: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RetryDelay {
    last_ms: u32,
    low_ms: u32,
}

impl RetryDelay {
    pub fn from_ms(base_ms: u32) -> Self {
        Self {
            last_ms: 0,
            low_ms: base_ms.clamp(RETRY_LOW_MS_MIN, RETRY_LOW_MS_MAX),
        }
    }

    pub fn next_ms(&mut self, rng: &mut Drbg) -> u32 {
        let low = self.low_ms;
        let high = (low + 1).max(self.last_ms.saturating_mul(RETRY_MULTIPLIER));
        let delay_ms = random::u32_single_inclusive(rng, low, high - 1);
        self.last_ms = delay_ms;
        delay_ms
    }

    pub fn next_ms_first_fixed(&mut self, rng: &mut Drbg) -> u32 {
        if self.last_ms == 0 {
            self.last_ms = self.low_ms;
            return self.low_ms;
        }
        self.next_ms(rng)
    }

    pub fn reset(&mut self) {
        self.last_ms = 0;
    }
}

pub fn randomize_time_s(
    rng: &mut Drbg,
    now_s: u64,
    lifetime_s: u64,
) -> Result<u64, RetriesExhausted> {
    let offset_ns = random::duration_ns_inclusive(rng, 0, lifetime_s / LIFETIME_JITTER_DIVISOR)?;
    let earlier_s = now_s.saturating_sub(offset_ns.div_ceil(NANOS_PER_SEC));
    Ok(earlier_s - earlier_s % TIME_ROUND_S)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reachable {
    Untried,
    Reachable,
    Unreachable,
    Retriable,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Status {
    Untried,
    Reachable,
    Unreachable { retry_at_ms: u64, delay: RetryDelay },
    Retriable,
}

impl Status {
    fn reachable(self) -> Reachable {
        match self {
            Self::Untried => Reachable::Untried,
            Self::Reachable => Reachable::Reachable,
            Self::Unreachable { .. } => Reachable::Unreachable,
            Self::Retriable => Reachable::Retriable,
        }
    }

    fn retry_at_ms(self) -> Option<u64> {
        match self {
            Self::Unreachable { retry_at_ms, .. } => Some(retry_at_ms),
            Self::Untried | Self::Reachable | Self::Retriable => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OrAddrs {
    pub ipv4: ([u8; 4], u16),
    pub ipv6: Option<([u8; 16], u16)>,
}

impl OrAddrs {
    pub(crate) fn of(relay: &Relay) -> Self {
        Self {
            ipv4: (relay.ipv4, relay.or_port),
            ipv6: relay.ipv6,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Guard {
    pub ids: RelayIds,
    pub addrs: OrAddrs,
    pub added_at_s: u64,
    pub confirmed_at_s: Option<u64>,
    pub unlisted_since_s: Option<u64>,
    is_dir_cache: bool,
    dir_info_missing: bool,
    status: Status,
    dir_retry_at_ms: Option<u64>,
    dir_delay: RetryDelay,
    exploratory_pending: bool,
    last_attempt_ms: Option<u64>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GuardUsageKind {
    Data,
    OneHopDirectory,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GuardUsage<'u> {
    pub kind: GuardUsageKind,
    pub avoid: &'u [RelayId],
}

impl Guard {
    pub fn new(ids: RelayIds, addrs: OrAddrs, added_at_s: u64) -> Self {
        Self {
            ids,
            addrs,
            added_at_s,
            confirmed_at_s: None,
            unlisted_since_s: None,
            is_dir_cache: true,
            dir_info_missing: false,
            status: Status::Untried,
            dir_retry_at_ms: None,
            dir_delay: RetryDelay::from_ms(DIR_RETRY_MS_FLOOR),
            exploratory_pending: false,
            last_attempt_ms: None,
        }
    }

    pub(crate) fn reachable(&self) -> Reachable {
        self.status.reachable()
    }

    pub(crate) fn exploratory_pending(&self) -> bool {
        self.exploratory_pending
    }

    pub fn usable(&self) -> bool {
        self.unlisted_since_s.is_none()
    }

    pub(crate) fn ready_for(&self, usage: &GuardUsage<'_>, now_ms: u64) -> bool {
        if self.status.retry_at_ms().is_some_and(|at| at > now_ms) {
            return false;
        }
        match usage.kind {
            GuardUsageKind::Data => true,
            GuardUsageKind::OneHopDirectory => self.dir_retry_at_ms.is_none_or(|at| now_ms >= at),
        }
    }

    pub(crate) fn next_retry_ms(&self, usage: &GuardUsage<'_>) -> Option<u64> {
        match usage.kind {
            GuardUsageKind::Data => self.status.retry_at_ms(),
            GuardUsageKind::OneHopDirectory => self.status.retry_at_ms().max(self.dir_retry_at_ms),
        }
    }

    pub(crate) fn conforms_to(&self, usage: &GuardUsage<'_>) -> bool {
        let kind_ok = match usage.kind {
            GuardUsageKind::OneHopDirectory => self.is_dir_cache,
            GuardUsageKind::Data => !self.dir_info_missing,
        };
        kind_ok
            && !usage.avoid.iter().any(|id| {
                *id == RelayId::Ed25519(self.ids.ed25519) || *id == RelayId::Rsa(self.ids.rsa)
            })
    }

    pub(crate) fn consider_retry(&mut self, now_ms: u64) {
        if self.status.retry_at_ms().is_some_and(|at| at <= now_ms) {
            self.mark_retriable();
        }
    }

    pub(crate) fn mark_retriable(&mut self) {
        if let Status::Unreachable { .. } = self.status {
            self.status = Status::Retriable;
        }
    }

    pub(crate) fn is_expired(&self, params: &GuardParams, now_s: u64) -> bool {
        let expired_by = |start_s: u64, lifetime_s: u64| {
            now_s
                .checked_sub(start_s)
                .is_some_and(|age_s| age_s > lifetime_s)
        };
        if sim_canary!("client-guards-never-expire") {
            return false;
        }
        let lifetime_over = match self.confirmed_at_s {
            Some(at) => expired_by(at, params.lifetime_confirmed_s),
            None if sim_canary!("client-unconfirmed-guards-expire-early") => {
                expired_by(self.added_at_s, params.lifetime_confirmed_s)
            }
            None => expired_by(self.added_at_s, params.lifetime_unconfirmed_s),
        };
        lifetime_over
            || self
                .unlisted_since_s
                .filter(|_| !sim_canary!("client-unlisted-guards-never-expire"))
                .is_some_and(|at| expired_by(at, params.lifetime_unlisted_s))
    }

    #[cfg(feature = "sim")]
    pub fn sim_retry_at_ms(&self) -> Option<u64> {
        match self.status {
            Status::Unreachable { retry_at_ms, .. } => Some(retry_at_ms),
            Status::Untried | Status::Reachable | Status::Retriable => None,
        }
    }

    pub(crate) fn record_failure(&mut self, rng: &mut Drbg, now_ms: u64, is_primary: bool) {
        let floor_ms = if is_primary || sim_canary!("client-nonprimary-retry-at-primary-floor") {
            PRIMARY_RETRY_MS_FLOOR
        } else {
            NONPRIMARY_RETRY_MS_FLOOR
        };
        let mut delay = match self.status {
            Status::Unreachable { delay, .. } => delay,
            Status::Untried | Status::Reachable | Status::Retriable => {
                RetryDelay::from_ms(floor_ms)
            }
        };
        let delay_ms = if sim_canary!("client-guard-retry-without-delay") {
            0
        } else {
            delay.next_ms(rng)
        };
        self.status = Status::Unreachable {
            retry_at_ms: now_ms.saturating_add(u64::from(delay_ms)),
            delay,
        };
        self.exploratory_pending = false;
    }

    pub(crate) fn record_success(
        &mut self,
        rng: &mut Drbg,
        now_s: u64,
        params: &GuardParams,
    ) -> Result<bool, RetriesExhausted> {
        self.status = Status::Reachable;
        self.exploratory_pending = false;
        if self.confirmed_at_s.is_some() {
            return Ok(false);
        }
        let confirmed_s = randomize_time_s(rng, now_s, params.lifetime_unconfirmed_s)?;
        self.confirmed_at_s = Some(confirmed_s.max(self.added_at_s));
        Ok(true)
    }

    pub(crate) fn exploratory_attempt_after(&self, cutoff_ms: u64) -> bool {
        self.exploratory_pending && self.last_attempt_ms.is_some_and(|at| at > cutoff_ms)
    }

    pub(crate) fn update_from(&mut self, dir: &Directory<'_>) {
        if let Some(relay) = dir.by_ids(&self.ids).and_then(|i| dir.relay(i)) {
            self.addrs = OrAddrs::of(relay);
            self.is_dir_cache = relay.is_dir_cache();
            self.dir_info_missing = false;
            if relay.is_suitable_as_guard() {
                self.unlisted_since_s = None;
            } else {
                self.mark_unlisted(dir.valid_after_s());
            }
            return;
        }
        match dir.ids_listed(&self.ids) {
            Some(_) if sim_canary!("client-keeps-unlisted-guard") => {}
            Some(_) => self.mark_unlisted(dir.valid_after_s()),
            None => self.dir_info_missing = true,
        }
    }

    pub(crate) fn mark_unlisted(&mut self, at_s: u64) {
        if self.unlisted_since_s.is_none() {
            self.unlisted_since_s = Some(at_s);
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ListKind {
    Primary,
    Confirmed,
    Sample,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct GuardSet {
    sample: Vec<Guard>,
    confirmed: Vec<RelayIds>,
    primary: Vec<RelayIds>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GuardSetError {
    TooManyGuards,
    OverlappingIds,
}

fn overlaps(a: &RelayIds, b: &RelayIds) -> bool {
    a.ed25519 == b.ed25519 || a.rsa == b.rsa
}

impl GuardSet {
    pub fn from_parts(sample: Vec<Guard>, confirmed: Vec<RelayIds>) -> Result<Self, GuardSetError> {
        if sample.len() > usize::try_from(SAMPLE_MAX).unwrap_or(0) {
            return Err(GuardSetError::TooManyGuards);
        }
        for (position, guard) in sample.iter().enumerate() {
            if sample
                .iter()
                .skip(position + 1)
                .any(|other| overlaps(&guard.ids, &other.ids))
            {
                return Err(GuardSetError::OverlappingIds);
            }
        }
        let mut set = Self {
            sample,
            confirmed: Vec::new(),
            primary: Vec::new(),
        };
        for ids in confirmed {
            if set.get(&ids).is_some() && !set.confirmed.contains(&ids) {
                set.confirmed.push(ids);
            }
        }
        Ok(set)
    }

    pub fn sample(&self) -> &[Guard] {
        &self.sample
    }

    pub fn confirmed(&self) -> &[RelayIds] {
        &self.confirmed
    }

    pub fn primary(&self) -> &[RelayIds] {
        &self.primary
    }

    pub fn get(&self, ids: &RelayIds) -> Option<&Guard> {
        self.sample.iter().find(|guard| guard.ids == *ids)
    }

    pub(crate) fn get_mut(&mut self, ids: &RelayIds) -> Option<&mut Guard> {
        self.sample.iter_mut().find(|guard| guard.ids == *ids)
    }

    pub(crate) fn preference_order(&self) -> Vec<(ListKind, &Guard)> {
        let mut order: Vec<(ListKind, &Guard)> = Vec::new();
        let lists = [
            (ListKind::Primary, &self.primary),
            (ListKind::Confirmed, &self.confirmed),
        ];
        let sample_ids = self.sample.iter().map(|g| (ListKind::Sample, g.ids));
        let listed = lists
            .into_iter()
            .flat_map(|(kind, ids)| ids.iter().map(move |id| (kind, *id)))
            .chain(sample_ids);
        for (kind, ids) in listed {
            if order.iter().any(|(_, g)| g.ids == ids) {
                continue;
            }
            if let Some(guard) = self.get(&ids) {
                order.push((kind, guard));
            }
        }
        order
    }

    pub(crate) fn expire(&mut self, params: &GuardParams, now_s: u64) {
        self.sample.retain(|guard| !guard.is_expired(params, now_s));
        let sample = &self.sample;
        self.confirmed
            .retain(|ids| sample.iter().any(|g| g.ids == *ids));
        self.primary
            .retain(|ids| sample.iter().any(|g| g.ids == *ids));
    }

    pub(crate) fn primary_missing_info(&self, dir: &Directory<'_>) -> bool {
        self.primary.iter().any(|ids| dir.ids_listed(ids).is_none())
    }

    pub(crate) fn select_primary(&mut self, params: &GuardParams) {
        let reachable = self
            .sample
            .iter()
            .filter(|g| g.reachable() != Reachable::Unreachable)
            .map(|g| g.ids);
        let candidates: Vec<RelayIds> = self
            .confirmed
            .iter()
            .chain(self.primary.iter())
            .copied()
            .chain(reachable)
            .collect();
        let limit = usize::try_from(params.primary_count).unwrap_or(0);
        let mut primary: Vec<RelayIds> = Vec::new();
        for ids in candidates {
            if primary.len() >= limit {
                break;
            }
            if primary.contains(&ids) || !self.get(&ids).is_some_and(Guard::usable) {
                continue;
            }
            primary.push(ids);
        }
        for ids in &primary {
            if let Some(guard) = self.sample.iter_mut().find(|g| g.ids == *ids) {
                guard.exploratory_pending = false;
            }
        }
        self.primary = primary;
    }

    pub(crate) fn extend(
        &mut self,
        rng: &mut Drbg,
        dir: &Directory<'_>,
        params: &GuardParams,
        now_s: u64,
    ) -> Result<bool, RetriesExhausted> {
        let filtered_usable = self
            .sample
            .iter()
            .filter(|g| g.usable() && g.reachable() != Reachable::Unreachable)
            .count();
        let size_max = usize::try_from(params.sample_size_max).unwrap_or(0);
        let filtered_min = usize::try_from(params.filtered_sample_size_min).unwrap_or(0);
        if filtered_usable >= filtered_min || self.sample.len() >= size_max {
            return Ok(false);
        }
        let n_to_add = (size_max - self.sample.len()).min(filtered_min - filtered_usable);
        let (mut current_weight, maximum_weight) = self.weight_threshold(dir, params);
        let exclusion = Exclusion::identities(self.sample.iter().map(|g| g.ids));
        let candidates =
            Selector::new(Usage::guard(), exclusion).select_n_relays(rng, dir, n_to_add)?;
        let mut filtered_usable = filtered_usable;
        let mut any_added = false;
        for index in candidates {
            if current_weight >= maximum_weight && self.sample.len() >= filtered_min {
                break;
            }
            if self.sample.len() >= size_max || filtered_usable >= filtered_min {
                break;
            }
            let Some(relay) = dir.relay(index) else {
                continue;
            };
            let Some(ids) = relay.ids() else {
                continue;
            };
            filtered_usable += 1;
            current_weight = current_weight.saturating_add(dir.weight(index, WeightRole::Guard));
            if self.sample.iter().any(|g| overlaps(&g.ids, &ids)) {
                continue;
            }
            let added_at_s = randomize_time_s(rng, now_s, params.lifetime_unconfirmed_s)?;
            self.sample
                .push(Guard::new(ids, OrAddrs::of(relay), added_at_s));
            any_added = true;
        }
        Ok(any_added)
    }

    #[expect(
        clippy::cast_precision_loss,
        clippy::cast_possible_truncation,
        clippy::cast_sign_loss,
        reason = "the sample bandwidth cap is Arti's f64 product truncated to u64"
    )]
    pub(crate) fn weight_threshold(&self, dir: &Directory<'_>, params: &GuardParams) -> (u64, u64) {
        let total: u64 = dir
            .relays()
            .iter()
            .filter(|r| r.is_suitable_as_guard() && r.is_dir_cache())
            .map(|r| dir.weights().weight(r, WeightRole::Guard))
            .sum();
        let fraction = f64::from(params.sample_threshold_pct) / 100.0;
        let product = total as f64 * fraction;
        let maximum = if product >= 0.0 && product.is_finite() {
            product as u64
        } else {
            total
        };
        let current = self
            .sample
            .iter()
            .filter_map(|g| dir.weight_by_rsa_id(&g.ids.rsa, WeightRole::Guard))
            .sum();
        (current, maximum)
    }
}

impl GuardSet {
    pub(crate) fn update_from(&mut self, dir: &Directory<'_>) {
        for guard in &mut self.sample {
            guard.update_from(dir);
        }
    }

    pub(crate) fn mark_all_retriable(&mut self) {
        for guard in &mut self.sample {
            guard.mark_retriable();
        }
    }

    pub(crate) fn consider_all_retries(&mut self, now_ms: u64) {
        for guard in &mut self.sample {
            guard.consider_retry(now_ms);
        }
    }

    pub(crate) fn mark_primary_retriable(&mut self) {
        for ids in self.primary.clone() {
            if let Some(guard) = self.get_mut(&ids) {
                guard.mark_retriable();
            }
        }
    }

    pub(crate) fn all_primary_unreachable(&self) -> bool {
        self.primary
            .iter()
            .filter_map(|ids| self.get(ids))
            .all(|g| g.reachable() == Reachable::Unreachable)
    }

    pub(crate) fn next_retry_ms(&self, usage: &GuardUsage<'_>) -> Option<u64> {
        self.sample
            .iter()
            .filter_map(|g| g.next_retry_ms(usage))
            .min()
    }

    pub(crate) fn record_attempt(&mut self, ids: &RelayIds, now_ms: u64) {
        let is_primary = self.primary.contains(ids);
        if let Some(guard) = self.get_mut(ids) {
            guard.note_attempt(now_ms, is_primary);
        }
    }

    pub(crate) fn record_success(
        &mut self,
        rng: &mut Drbg,
        ids: &RelayIds,
        params: &GuardParams,
        now_s: u64,
    ) -> Result<(), RetriesExhausted> {
        let Some(guard) = self.get_mut(ids) else {
            return Ok(());
        };
        if guard.record_success(rng, now_s, params)? {
            self.confirmed.push(*ids);
        }
        Ok(())
    }

    pub(crate) fn record_failure(&mut self, rng: &mut Drbg, ids: &RelayIds, now_ms: u64) {
        let is_primary = self.primary.contains(ids);
        if let Some(guard) = self.get_mut(ids) {
            guard.record_failure(rng, now_ms, is_primary);
        }
    }

    pub(crate) fn clear_exploratory(&mut self, ids: &RelayIds) {
        if let Some(guard) = self.get_mut(ids) {
            guard.exploratory_pending = false;
        }
    }

    pub fn note_dir_result(&mut self, rng: &mut Drbg, ids: &RelayIds, ok: bool, now_ms: u64) {
        if let Some(guard) = self.get_mut(ids) {
            guard.dir_result(rng, ok, now_ms);
        }
    }

    pub(crate) fn circ_usability(
        &self,
        ids: &RelayIds,
        usage: &GuardUsage<'_>,
        cutoff_ms: u64,
    ) -> Option<bool> {
        if self.primary.contains(ids) {
            return Some(true);
        }
        for (kind, guard) in self.preference_order() {
            if guard.ids == *ids {
                return Some(true);
            }
            if !guard.usable() || !guard.conforms_to(usage) {
                continue;
            }
            match (kind, guard.reachable()) {
                (_, Reachable::Reachable)
                | (ListKind::Primary, Reachable::Untried | Reachable::Retriable) => {
                    return Some(false);
                }
                (_, Reachable::Unreachable) => {}
                (_, Reachable::Untried | Reachable::Retriable) => {
                    if guard.exploratory_attempt_after(cutoff_ms) {
                        return None;
                    }
                }
            }
        }
        Some(false)
    }
}

impl Guard {
    pub(crate) fn note_attempt(&mut self, now_ms: u64, is_primary: bool) {
        self.last_attempt_ms = Some(self.last_attempt_ms.map_or(now_ms, |at| at.max(now_ms)));
        if !is_primary {
            self.exploratory_pending = true;
        }
    }

    pub fn dir_result(&mut self, rng: &mut Drbg, ok: bool, now_ms: u64) {
        if ok {
            self.dir_retry_at_ms = None;
            self.dir_delay.reset();
        } else {
            let delay_ms = self.dir_delay.next_ms(rng);
            self.dir_retry_at_ms = Some(now_ms.saturating_add(u64::from(delay_ms)));
        }
    }
}
