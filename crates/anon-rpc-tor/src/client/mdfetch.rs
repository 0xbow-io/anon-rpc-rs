use alloc::vec::Vec;
use core::net::SocketAddr;

use super::boot::{DIR_ATTEMPTS_MAX, TRIED_SOURCES_MAX};
use super::circ::Purpose;
use super::fetch::{Doc, Source};
use super::span::Component;
use super::{Client, Key, Transport, Work};
use crate::dir::{self, MD_DIGEST_LEN};
use crate::kind::Kind;
use crate::path::manager::GuardStatus;
use crate::path::relay::RelayIds;

pub(crate) const MD_BATCH_MAX: usize = 500;
pub(crate) const MD_LANES_MAX: usize = 4;
pub(crate) const MD_COPIES_MAX: usize = 2;
pub(crate) const MD_BATCHES_MAX: usize = dir::RELAYS_MAX;
pub(crate) const MD_HEDGE_INITIAL_MS: u64 = 3_000;
pub(crate) const MD_HEDGE_MIN_MS: u64 = 500;
const MD_HEDGE_FACTOR: u64 = 2;

type Digest = [u8; MD_DIGEST_LEN];

pub(crate) struct InFlight {
    digests: Vec<Digest>,
    started_ms: u64,
    sources: Vec<RelayIds>,
    hedged: bool,
}

pub(crate) struct MdFetch {
    queued: Vec<Vec<Digest>>,
    in_flight: Vec<InFlight>,
    batch_max: usize,
    lanes_max: usize,
    answered_ms_total: u64,
    answered: u64,
    began_ms: u64,
    pub(super) active: bool,
}

impl MdFetch {
    pub(crate) fn new() -> Self {
        Self {
            queued: Vec::new(),
            in_flight: Vec::new(),
            batch_max: MD_BATCH_MAX,
            lanes_max: MD_LANES_MAX,
            answered_ms_total: 0,
            answered: 0,
            began_ms: 0,
            active: false,
        }
    }

    #[cfg(feature = "sim")]
    pub(crate) fn set_limits(&mut self, batch_max: usize, lanes_max: usize) {
        assert!((1..=MD_BATCH_MAX).contains(&batch_max));
        assert!((1..=MD_LANES_MAX).contains(&lanes_max));
        self.batch_max = batch_max;
        self.lanes_max = lanes_max;
    }

    fn reset(&mut self, missing: &[Digest], now_ms: u64) {
        self.queued = missing
            .chunks(self.batch_max)
            .rev()
            .map(<[_]>::to_vec)
            .collect();
        assert!(self.queued.len() <= MD_BATCHES_MAX);
        self.in_flight.clear();
        self.began_ms = now_ms;
        self.active = !self.queued.is_empty();
    }

    pub(crate) fn remaining(&self) -> bool {
        !self.queued.is_empty() || !self.in_flight.is_empty()
    }

    pub(super) fn digests_left(&self) -> usize {
        let queued: usize = self.queued.iter().map(Vec::len).sum();
        let in_flight: usize = self.in_flight.iter().map(|lane| lane.digests.len()).sum();
        queued + in_flight
    }

    fn hedge_after_ms(&self) -> u64 {
        if self.answered == 0 {
            return MD_HEDGE_INITIAL_MS;
        }
        let mean_ms = self.answered_ms_total / self.answered;
        mean_ms
            .saturating_mul(MD_HEDGE_FACTOR)
            .clamp(MD_HEDGE_MIN_MS, MD_HEDGE_INITIAL_MS)
    }

    pub(crate) fn hedge_wake_ms(&self) -> Option<u64> {
        let after_ms = self.hedge_after_ms();
        self.in_flight
            .iter()
            .filter(|batch| !batch.hedged)
            .map(|batch| batch.started_ms.saturating_add(after_ms))
            .min()
    }

    fn position(&self, digests: &[Digest]) -> Option<usize> {
        self.in_flight
            .iter()
            .position(|batch| batch.digests == digests)
    }

    fn load(&self, ids: &RelayIds) -> usize {
        self.in_flight
            .iter()
            .filter(|batch| batch.sources.contains(ids))
            .count()
    }

    fn requeue(&mut self, digests: Vec<Digest>) {
        if digests.is_empty() || self.queued.len() >= MD_BATCHES_MAX {
            return;
        }
        if sim_canary!("client-md-retries-first") {
            self.queued.push(digests);
        } else {
            self.queued.insert(0, digests);
        }
    }
}

impl<T: Transport> Client<T> {
    pub(super) fn md_begin(&mut self, missing: &[Digest]) {
        let now_ms = self.now.mono_ms;
        self.boot.md.reset(missing, now_ms);
        if missing.is_empty() {
            if self.store_loaded() && !sim_canary!("client-keeps-microdesc-text") {
                self.store_key(Key::Microdescs);
            }
            return self.span(Component::Boot, "microdescs-complete", "");
        }
        self.md_pump();
    }

    fn md_pump(&mut self) {
        for _ in 0..MD_LANES_MAX {
            if self.boot.md.in_flight.len() >= self.boot.md.lanes_max {
                return;
            }
            let Some(digests) = self.boot.md.queued.pop() else {
                return;
            };
            if !self.md_send(digests) {
                return;
            }
        }
    }

    fn md_send(&mut self, digests: Vec<Digest>) -> bool {
        if self.boot.attempts >= DIR_ATTEMPTS_MAX {
            return self.md_unsent(digests, Kind::TorDirectoryError);
        }
        let source = match self.md_source(&[], false) {
            Ok(Some(source)) => source,
            Ok(None) => return self.md_unsent(digests, Kind::TorDirectoryError),
            Err(kind) => return self.md_unsent(digests, kind),
        };
        self.boot.attempts += 1;
        if let Err(kind) = self.start_fetch(Doc::Microdescs(digests.clone()), source) {
            return self.md_unsent(digests, kind);
        }
        self.boot.md.in_flight.push(InFlight {
            digests,
            started_ms: self.now.mono_ms,
            sources: alloc::vec![source.ids],
            hedged: false,
        });
        assert!(self.boot.md.in_flight.len() <= MD_LANES_MAX);
        true
    }

    fn md_hedge_send(&mut self, index: usize) {
        let Some(batch) = self.boot.md.in_flight.get_mut(index) else {
            return;
        };
        batch.hedged = true;
        let avoid = batch.sources.clone();
        let digests = batch.digests.clone();
        if self.boot.attempts >= DIR_ATTEMPTS_MAX {
            return;
        }
        let Ok(Some(source)) = self.md_source(&avoid, true) else {
            return;
        };
        self.boot.attempts += 1;
        if self.start_fetch(Doc::Microdescs(digests), source).is_err() {
            return;
        }
        if let Some(batch) = self.boot.md.in_flight.get_mut(index) {
            batch.sources.push(source.ids);
            assert!(batch.sources.len() <= MD_COPIES_MAX);
        }
        self.span(Component::Boot, "microdescs-hedge", "");
    }

    fn md_unsent(&mut self, digests: Vec<Digest>, kind: Kind) -> bool {
        self.boot.md.requeue(digests);
        self.md_give_up(kind);
        false
    }

    fn md_lanes(&self, avoid: &[RelayIds]) -> (Vec<(RelayIds, SocketAddr)>, usize) {
        let tried = &self.boot.tried;
        let mut lanes: Vec<(RelayIds, SocketAddr)> = Vec::new();
        let mut built = 0usize;
        for (_, circ) in self.circs.iter() {
            let Some(hop) = circ.hops.first() else {
                continue;
            };
            let usable = circ.purpose == Purpose::Dir
                && circ.hops.len() == 1
                && !tried.contains(&hop.ids.rsa)
                && !avoid.contains(&hop.ids)
                && !lanes.iter().any(|(ids, _)| *ids == hop.ids);
            if !usable || lanes.len() >= MD_LANES_MAX * MD_COPIES_MAX {
                continue;
            }
            if circ.is_built() && !sim_canary!("client-lane-ignores-build") {
                lanes.insert(built, (hop.ids, hop.address));
                built += 1;
            } else {
                lanes.push((hop.ids, hop.address));
            }
        }
        (lanes, built)
    }

    pub(super) fn md_source(
        &mut self,
        avoid: &[RelayIds],
        hedge: bool,
    ) -> Result<Option<Source>, Kind> {
        let (lanes, built) = self.md_lanes(avoid);
        let reuse = |(ids, address): &(RelayIds, SocketAddr)| Source {
            ids: *ids,
            address: *address,
            guard: None,
        };
        let ready = lanes.get(..built).unwrap_or_default();
        if hedge && let Some(lane) = ready.iter().min_by_key(|(ids, _)| self.boot.md.load(ids)) {
            return Ok(Some(reuse(lane)));
        }
        if sim_canary!("client-md-fresh-cache-per-batch") {
            return self.md_new_source(avoid, hedge);
        }
        if let Some(idle) = lanes.iter().find(|(ids, _)| self.boot.md.load(ids) == 0) {
            return Ok(Some(reuse(idle)));
        }
        if lanes.len() < self.boot.md.lanes_max {
            let guarded = lanes
                .iter()
                .any(|(ids, _)| self.guards.guards().get(ids).is_some());
            let mut skip: Vec<RelayIds> = lanes.iter().map(|(ids, _)| *ids).collect();
            skip.extend_from_slice(avoid);
            let fresh = self.md_new_source(&skip, hedge)?;
            if let Some(source) = fresh.filter(|source| !guarded || source.guard.is_some()) {
                return Ok(Some(source));
            }
        }
        let least = lanes
            .iter()
            .min_by_key(|(ids, _)| self.boot.md.load(ids))
            .map(reuse);
        match least {
            Some(source) => Ok(Some(source)),
            None => self.md_new_source(avoid, hedge),
        }
    }

    fn md_new_source(&mut self, avoid: &[RelayIds], hedge: bool) -> Result<Option<Source>, Kind> {
        let Some(source) = self.pick_source(avoid)? else {
            return Ok(None);
        };
        if !(hedge && avoid.contains(&source.ids)) {
            return Ok(Some(source));
        }
        if let Some(request) = source.guard {
            let now = self.now;
            let reported =
                self.guards
                    .report(&mut self.rng, request, GuardStatus::AttemptAbandoned, now);
            self.note_guard_report(reported);
        }
        Ok(None)
    }

    pub(super) fn md_answered(&mut self, digests: &[Digest], unanswered: Vec<Digest>) {
        let Some(position) = self.boot.md.position(digests) else {
            return;
        };
        let batch = self.boot.md.in_flight.remove(position);
        let took_ms = self.now.mono_ms.saturating_sub(batch.started_ms);
        self.boot.md.answered_ms_total = self.boot.md.answered_ms_total.saturating_add(took_ms);
        self.boot.md.answered += 1;
        if batch.sources.len() > 1 {
            self.cancel_fetches(&Doc::Microdescs(batch.digests), None);
        }
        self.boot.md.requeue(unanswered);
        self.md_settle();
    }

    pub(super) fn md_unanswered(&mut self, digests: &[Digest], source: &Source) {
        self.span(Component::Boot, "retry", Kind::TorDirectoryError.name());
        if sim_canary!("client-md-empty-answer-blames-cache") {
            self.note_dir_cache(source, false);
        }
        if self.boot.tried.len() < TRIED_SOURCES_MAX {
            self.boot.tried.push(source.ids.rsa);
        }
        self.md_answered(digests, digests.to_vec());
    }

    pub(super) fn md_failed(&mut self, digests: &[Digest], source: &Source) {
        let Some(position) = self.boot.md.position(digests) else {
            return;
        };
        let Some(batch) = self.boot.md.in_flight.get_mut(position) else {
            return;
        };
        batch.sources.retain(|ids| *ids != source.ids);
        if !batch.sources.is_empty() {
            return;
        }
        let batch = self.boot.md.in_flight.remove(position);
        self.boot.md.requeue(batch.digests);
        self.md_settle();
    }

    fn md_settle(&mut self) {
        let remaining = self.boot.md.remaining();
        let floor_pct = self.first_paths_pct();
        let enough = || {
            !sim_canary!("client-waits-for-every-microdescriptor")
                && self
                    .boot
                    .net
                    .as_ref()
                    .is_some_and(|net| net.has_enough_paths(floor_pct))
        };
        if self.boot.fetching_microdescs() && (!remaining || enough()) {
            self.boot_ready();
        }
        if self.boot.is_usable() {
            self.defer(Work::ServePending);
        }
        if remaining {
            return self.md_pump();
        }
        self.md_complete("microdescs-complete");
    }

    fn md_complete(&mut self, event: &'static str) {
        if !self.boot.md.active {
            return;
        }
        self.boot.md.active = false;
        let elapsed_ms = self.now.mono_ms.saturating_sub(self.boot.md.began_ms);
        self.span_elapsed(Component::Boot, event, elapsed_ms, "");
        self.store_key(Key::Microdescs);
        if self.boot.is_usable() && !sim_canary!("client-guards-skip-late-microdescs") {
            self.refresh_guards();
        }
        self.dir_work_done();
    }

    pub(super) fn dir_work_done(&mut self) {
        if self.boot.md.active {
            return;
        }
        self.close_idle_channels();
    }

    pub(super) fn md_drop(&mut self) {
        self.boot.md.queued.clear();
        self.boot.md.in_flight.clear();
    }

    fn md_give_up(&mut self, kind: Kind) {
        if self.boot.fetching_microdescs() && !self.boot.is_usable() {
            return self.boot_retry_later(kind, "no directory cache answered");
        }
        self.boot.md.queued.clear();
        self.boot.md.in_flight.clear();
        self.md_complete("microdescs-deferred");
        self.defer(Work::ServePending);
        if self.boot.fetching_microdescs() {
            self.boot_ready();
        }
    }

    pub(super) fn md_hedge(&mut self) {
        if sim_canary!("client-md-never-hedges") {
            return;
        }
        let after_ms = self.boot.md.hedge_after_ms();
        let now_ms = self.now.mono_ms;
        for index in 0..self.boot.md.in_flight.len().min(MD_LANES_MAX) {
            let due = self.boot.md.in_flight.get(index).is_some_and(|batch| {
                !batch.hedged && now_ms >= batch.started_ms.saturating_add(after_ms)
            });
            if due {
                self.md_hedge_send(index);
            }
        }
    }
}
