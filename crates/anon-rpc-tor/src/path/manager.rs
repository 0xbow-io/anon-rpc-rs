use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use crate::path::guard::{GuardSet, GuardUsage, GuardUsageKind, ListKind, Now, Reachable};
use crate::path::params::{GuardParams, NetParams, SAMPLE_MAX};
use crate::path::random;
use crate::path::relay::RelayIds;
use crate::path::select::{Directory, RelayId};
use crate::rng::{Drbg, RetriesExhausted};

pub(crate) const PENDING_MAX: usize = 1_024;
const MS_PER_S: u64 = 1_000;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct RequestId(pub u64);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GuardStatus {
    Success,
    Failure,
    AttemptAbandoned,
    Indeterminate,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PickError {
    AllGuardsDown { retry_at_ms: Option<u64> },
    NeedFallback,
    TooManyPending,
    RetriesExhausted,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GuardPick {
    pub ids: RelayIds,
    pub list: ListKind,
    pub request: RequestId,
    pub usable_now: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Pending {
    ids: RelayIds,
    kind: GuardUsageKind,
    avoid: Vec<RelayId>,
    wants_answer: bool,
    net_has_been_down: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Waiting {
    request: RequestId,
    pending: Pending,
    since_ms: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GuardMgr {
    set: GuardSet,
    params: GuardParams,
    pending: BTreeMap<RequestId, Pending>,
    waiting: Vec<Waiting>,
    answers: Vec<(RequestId, bool)>,
    next_request: u64,
    last_primary_retry_ms: u64,
}

impl GuardMgr {
    pub(crate) fn next_retry_ms(&self, usage: &GuardUsage<'_>) -> Option<u64> {
        self.set.next_retry_ms(usage)
    }

    pub fn new(set: GuardSet, now: Now) -> Self {
        Self {
            set,
            params: NetParams::default().guard,
            pending: BTreeMap::new(),
            waiting: Vec::new(),
            answers: Vec::new(),
            next_request: 0,
            last_primary_retry_ms: now.mono_ms,
        }
    }

    pub fn guards(&self) -> &GuardSet {
        &self.set
    }

    pub fn drain_answers(&mut self) -> Vec<(RequestId, bool)> {
        core::mem::take(&mut self.answers)
    }

    pub fn update(
        &mut self,
        rng: &mut Drbg,
        dir: Option<&Directory<'_>>,
        now: Now,
    ) -> Result<bool, RetriesExhausted> {
        if let Some(dir) = dir {
            self.params = dir.params().guard;
        }
        let extended = self.update_set(rng, dir, now.wall_s);
        self.answer_waiting(now.mono_ms);
        extended
    }

    fn update_set(
        &mut self,
        rng: &mut Drbg,
        dir: Option<&Directory<'_>>,
        now_s: u64,
    ) -> Result<bool, RetriesExhausted> {
        self.set.expire(&self.params, now_s);
        let Some(dir) = dir else {
            self.set.select_primary(&self.params);
            return Ok(false);
        };
        if self.set.primary_missing_info(dir) {
            return Ok(false);
        }
        self.set.update_from(dir);
        let mut extended = Ok(false);
        for _ in 0..=SAMPLE_MAX {
            match self.set.extend(rng, dir, &self.params, now_s) {
                Ok(true) => extended = Ok(true),
                Ok(false) => break,
                Err(error) => {
                    extended = Err(error);
                    break;
                }
            }
        }
        self.set.select_primary(&self.params);
        extended
    }

    pub fn mark_all_retriable(&mut self) {
        self.set.mark_all_retriable();
    }

    pub fn select_guard(
        &mut self,
        rng: &mut Drbg,
        dir: Option<&Directory<'_>>,
        usage: &GuardUsage<'_>,
        since_incoming_ms: Option<u64>,
        now: Now,
    ) -> Result<GuardPick, PickError> {
        if self.pending.len() + self.waiting.len() + self.answers.len() >= PENDING_MAX {
            return Err(PickError::TooManyPending);
        }
        self.set.consider_all_retries(now.mono_ms);
        let (list, ids) = self.select_with_expand(rng, dir, usage, now)?;
        let usable_now = list == ListKind::Primary;
        let request = RequestId(self.next_request);
        self.next_request = self.next_request.wrapping_add(1);
        let down_ms = self.params.internet_down_s.saturating_mul(MS_PER_S);
        let net_has_been_down = since_incoming_ms
            .is_some_and(|since_ms| self.set.all_primary_unreachable() && since_ms >= down_ms);
        let pending = Pending {
            ids,
            kind: usage.kind,
            avoid: usage.avoid.to_vec(),
            wants_answer: !usable_now,
            net_has_been_down,
        };
        self.pending.insert(request, pending);
        self.set.record_attempt(&ids, now.mono_ms);
        Ok(GuardPick {
            ids,
            list,
            request,
            usable_now,
        })
    }

    fn select_with_expand(
        &mut self,
        rng: &mut Drbg,
        dir: Option<&Directory<'_>>,
        usage: &GuardUsage<'_>,
        now: Now,
    ) -> Result<(ListKind, RelayIds), PickError> {
        let first_error = match self.pick(rng, usage, now.mono_ms) {
            Ok(pick) => return Ok(pick),
            Err(error) => error,
        };
        if dir.is_some()
            && self
                .update_set(rng, dir, now.wall_s)
                .map_err(|RetriesExhausted| PickError::RetriesExhausted)?
            && let Ok(pick) = self.pick(rng, usage, now.mono_ms)
        {
            return Ok(pick);
        }
        if usage.kind == GuardUsageKind::OneHopDirectory {
            return Err(PickError::NeedFallback);
        }
        Err(first_error)
    }

    fn pick(
        &self,
        rng: &mut Drbg,
        usage: &GuardUsage<'_>,
        now_ms: u64,
    ) -> Result<(ListKind, RelayIds), PickError> {
        let n_options = match usage.kind {
            GuardUsageKind::OneHopDirectory => self.params.dir_parallelism,
            GuardUsageKind::Data => self.params.data_parallelism,
        };
        let order = self.set.preference_order();
        let mut running = 0usize;
        let mut options: Vec<(ListKind, RelayIds)> = Vec::new();
        for (kind, guard) in order {
            if options.len() >= usize::try_from(n_options).unwrap_or(0) {
                break;
            }
            if !guard.usable()
                || guard.reachable() == Reachable::Unreachable
                || !guard.ready_for(usage, now_ms)
            {
                continue;
            }
            running += 1;
            if guard.exploratory_pending() || !guard.conforms_to(usage) {
                continue;
            }
            options.push((kind, guard.ids));
        }
        if options.iter().any(|(kind, _)| *kind == ListKind::Primary) {
            options.retain(|(kind, _)| *kind == ListKind::Primary);
        } else {
            options.truncate(1);
        }
        if options.is_empty() {
            let retry_at_ms = if running == 0 {
                self.set.next_retry_ms(usage)
            } else {
                None
            };
            return Err(PickError::AllGuardsDown { retry_at_ms });
        }
        options
            .get(random::index_below(rng, options.len()))
            .copied()
            .ok_or(PickError::AllGuardsDown { retry_at_ms: None })
    }

    pub fn report(
        &mut self,
        rng: &mut Drbg,
        request: RequestId,
        status: GuardStatus,
        now: Now,
    ) -> Result<(), RetriesExhausted> {
        let mut recorded = Ok(());
        if let Some(pending) = self.pending.remove(&request) {
            let ids = pending.ids;
            match status {
                GuardStatus::Success => {
                    if pending.net_has_been_down {
                        self.maybe_retry_primaries(now.mono_ms);
                    }
                    recorded = self.set.record_success(rng, &ids, &self.params, now.wall_s);
                    if let Some(usable) = self.usability(&pending, now.mono_ms) {
                        self.answer(request, &pending, usable);
                    } else {
                        self.waiting.push(Waiting {
                            request,
                            pending,
                            since_ms: now.mono_ms,
                        });
                    }
                }
                GuardStatus::Failure => {
                    self.set.record_failure(rng, &ids, now.mono_ms);
                    self.answer(request, &pending, false);
                }
                GuardStatus::AttemptAbandoned | GuardStatus::Indeterminate => {
                    self.set.clear_exploratory(&ids);
                    self.answer(request, &pending, false);
                }
            }
        }
        self.set.select_primary(&self.params);
        self.answer_waiting(now.mono_ms);
        recorded
    }

    pub fn note_dir_cache_result(&mut self, rng: &mut Drbg, ids: &RelayIds, ok: bool, now: Now) {
        self.set.note_dir_result(rng, ids, ok, now.mono_ms);
    }

    fn maybe_retry_primaries(&mut self, now_ms: u64) {
        let interval_ms = self.params.internet_down_s.saturating_mul(MS_PER_S);
        if self.last_primary_retry_ms.saturating_add(interval_ms) <= now_ms {
            self.set.mark_primary_retriable();
            self.last_primary_retry_ms = now_ms;
        }
    }

    fn usability(&self, pending: &Pending, now_ms: u64) -> Option<bool> {
        let usage = GuardUsage {
            kind: pending.kind,
            avoid: &pending.avoid,
        };
        let timeout_ms = self
            .params
            .nonprimary_connect_timeout_s
            .saturating_mul(MS_PER_S);
        self.set
            .circ_usability(&pending.ids, &usage, now_ms.saturating_sub(timeout_ms))
    }

    fn answer(&mut self, request: RequestId, pending: &Pending, usable: bool) {
        if pending.wants_answer {
            assert!(self.answers.len() < PENDING_MAX);
            self.answers.push((request, usable));
        }
    }

    fn answer_waiting(&mut self, now_ms: u64) {
        let idle_ms = self
            .params
            .nonprimary_idle_timeout_s
            .saturating_mul(MS_PER_S);
        let waiting = core::mem::take(&mut self.waiting);
        for entry in waiting {
            let expired = now_ms
                .checked_sub(entry.since_ms)
                .is_some_and(|age_ms| age_ms >= idle_ms);
            if expired {
                self.answer(entry.request, &entry.pending, false);
                continue;
            }
            match self.usability(&entry.pending, now_ms) {
                Some(usable) => self.answer(entry.request, &entry.pending, usable),
                None => self.waiting.push(entry),
            }
        }
    }
}
