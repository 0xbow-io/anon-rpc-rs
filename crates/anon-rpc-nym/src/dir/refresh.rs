use alloc::boxed::Box;
use alloc::string::String;
use alloc::vec::Vec;

use super::abci::{self, ROLES, push_decimal};
use super::config::{Network, SIGNERS};
use super::directory::{self, Directory, Inputs};
use super::error::{DirError, Part, ProvenKey};
use super::perf::{SCORE_PAGE_ROWS, ScoreSet, Scores};
use super::quorum::{Tally, snapshot_url};
use super::records::{self, Identities, PAGE_ROWS, RecordSet};
use super::roles::{self, Interval, Metadata};
use super::snapshot::Snapshot;

pub const PENDING_MAX: usize = 128;

pub const PROOF_TRIES_MAX: u8 = 3;
pub const PAGES_AHEAD: u64 = 11;

const _: () = assert!(PAGES_AHEAD >= 1 && PAGES_AHEAD <= records::PAGES_MAX);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Request {
    pub id: u32,
    pub url: String,
}

#[derive(Clone, Copy, Debug)]
pub struct Response<'a> {
    pub id: u32,
    pub status: u16,
    pub body: &'a [u8],
}

impl<'a> Response<'a> {
    fn ok_body(&self) -> Option<&'a [u8]> {
        (self.status == 200).then_some(self.body)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Purpose {
    DirectorySnapshot(usize),
    PerformanceSnapshot(usize),
    RecordsPage(u64),
    Identities,
    ScorePage(u64),
    Proof(ProvenKey, u8),
}

#[derive(Default)]
struct Outbox {
    next_id: u32,
    pending: Vec<(u32, Purpose)>,
    out: Vec<Request>,
}

impl Outbox {
    fn send(&mut self, purpose: Purpose, url: String) -> Result<(), DirError> {
        if self.pending.len() >= PENDING_MAX {
            return Err(DirError::TooLarge(Part::Records));
        }
        self.next_id = self.next_id.wrapping_add(1);
        self.pending.push((self.next_id, purpose));
        self.out.push(Request {
            id: self.next_id,
            url,
        });
        Ok(())
    }

    fn take(&mut self, id: u32) -> Option<Purpose> {
        let at = self
            .pending
            .iter()
            .position(|(pending, _)| *pending == id)?;
        Some(self.pending.swap_remove(at).1)
    }

    fn cancel(&mut self, keep: impl Fn(&Purpose) -> bool) {
        self.pending.retain(|(_, purpose)| keep(purpose));
    }

    fn drain(&mut self) -> Vec<Request> {
        core::mem::take(&mut self.out)
    }
}

pub struct Quorum {
    network: &'static Network,
    held_height: Option<u64>,
    directory: Tally,
    performance: Tally,
    outbox: Outbox,
}

pub enum Next {
    Current,
    Fetch(Box<Fetch>),
}

impl Quorum {
    pub fn start(network: &'static Network, held_height: Option<u64>) -> (Self, Vec<Request>) {
        let mut quorum = Self {
            network,
            held_height,
            directory: Tally::default(),
            performance: Tally::default(),
            outbox: Outbox::default(),
        };
        for signer in 0..SIGNERS {
            let dir = snapshot_url(network, &network.directory, signer, None);
            let perf = snapshot_url(network, &network.performance, signer, None);
            let _ = quorum.outbox.send(Purpose::DirectorySnapshot(signer), dir);
            let _ = quorum
                .outbox
                .send(Purpose::PerformanceSnapshot(signer), perf);
        }
        let requests = quorum.outbox.drain();
        (quorum, requests)
    }

    pub fn feed(&mut self, response: Response<'_>) -> Result<Vec<Request>, DirError> {
        let network = self.network;
        match self.outbox.take(response.id) {
            Some(Purpose::DirectorySnapshot(signer)) => {
                self.directory
                    .record(network, &network.directory, signer, response.ok_body());
            }
            Some(Purpose::PerformanceSnapshot(signer)) => {
                self.performance
                    .record(network, &network.performance, signer, response.ok_body());
            }
            Some(_) | None => return Ok(Vec::new()),
        }
        if self.outbox.pending.is_empty() {
            self.ask_heights()?;
        }
        Ok(self.outbox.drain())
    }

    fn ask_heights(&mut self) -> Result<(), DirError> {
        let network = self.network;
        for (signer, height) in self.directory.follow_ups() {
            let url = snapshot_url(network, &network.directory, signer, Some(height));
            self.outbox.send(Purpose::DirectorySnapshot(signer), url)?;
        }
        for (signer, height) in self.performance.follow_ups() {
            let url = snapshot_url(network, &network.performance, signer, Some(height));
            self.outbox
                .send(Purpose::PerformanceSnapshot(signer), url)?;
        }
        Ok(())
    }

    pub fn is_settled(&self) -> bool {
        self.outbox.pending.is_empty()
    }

    pub fn finish(self) -> Result<(Next, Vec<Request>), DirError> {
        let directory = self.directory.verdict()?;
        let performance = self.performance.verdict()?;
        match self.held_height {
            Some(held) if held > directory.snapshot.height && !dir_canary!("dir-accept-older") => {
                return Err(DirError::OlderThanHeld);
            }
            Some(held) if held == directory.snapshot.height => {
                return Ok((Next::Current, Vec::new()));
            }
            _ => {}
        }
        let sources = self.directory.signers_of(&directory.digest);
        let mut fetch = Fetch::new(
            self.network,
            directory.snapshot.clone(),
            performance.snapshot.clone(),
            sources,
        );
        fetch.start()?;
        let requests = fetch.outbox.drain();
        Ok((Next::Fetch(Box::new(fetch)), requests))
    }
}

struct RewardedSet {
    sets: [Vec<u32>; ROLES],
    interval: Interval,
    rotation: (u32, u32),
}

struct Proven {
    bucket: Option<u8>,
    metadata: Option<Metadata>,
    roles: [Option<Vec<u32>>; ROLES],
    rotation: Option<(u32, u32)>,
    interval: Option<Interval>,
}

pub struct Fetch {
    network: &'static Network,
    snapshot: Snapshot,
    performance: Snapshot,
    sources: Vec<u8>,
    records_source: usize,
    identities_source: usize,
    scores_source: usize,
    records: RecordSet,
    verified_records: Option<records::Records>,
    identities: Option<Identities>,
    scores: ScoreSet,
    verified_scores: Option<Scores>,
    proven: Proven,
    outbox: Outbox,
}

fn retryable(error: DirError) -> bool {
    matches!(
        error,
        DirError::SourceFailed { .. }
            | DirError::Malformed(_)
            | DirError::Incomplete(_)
            | DirError::TooLarge(_)
            | DirError::HeightMismatch(_)
            | DirError::Accumulator(_)
            | DirError::NodeIdentitiesHash
    )
}

fn failed<'a>(response: &Response<'a>, part: Part) -> Result<&'a [u8], DirError> {
    response.ok_body().ok_or(DirError::SourceFailed {
        part,
        status: response.status,
    })
}

impl Fetch {
    fn new(
        network: &'static Network,
        snapshot: Snapshot,
        performance: Snapshot,
        sources: Vec<u8>,
    ) -> Self {
        let (height, performance_height) = (snapshot.height, performance.height);
        Self {
            network,
            snapshot,
            performance,
            sources,
            records_source: 0,
            identities_source: 0,
            scores_source: 0,
            records: RecordSet::new(height),
            verified_records: None,
            identities: None,
            scores: ScoreSet::new(performance_height),
            verified_scores: None,
            proven: Proven {
                bucket: None,
                metadata: None,
                roles: Default::default(),
                rotation: None,
                interval: None,
            },
            outbox: Outbox::default(),
        }
    }

    fn source(&self, attempt: usize) -> &'static str {
        let gzip = |s: &usize| {
            self.network
                .signers
                .get(*s)
                .is_some_and(|signer| signer.serves_gzip)
        };
        let quorum = || self.sources.iter().map(|&s| usize::from(s));
        let others = (0..SIGNERS).filter(|s| !self.sources.iter().any(|&q| usize::from(q) == *s));
        let signer = quorum()
            .filter(gzip)
            .chain(quorum().filter(|s| !gzip(s)))
            .chain(others)
            .nth(attempt)
            .unwrap_or(0);
        self.network.signers.get(signer).map_or("", |s| s.api_base)
    }

    fn entries_url(&self, attempt: usize, height: u64, tail: &str) -> String {
        let mut url = String::from(self.source(attempt));
        url.push_str(if tail == "records-scores" {
            "/v1/performance/entries/"
        } else {
            "/v1/directory/entries/"
        });
        push_decimal(&mut url, height);
        url
    }

    fn request_page(&mut self, page: u64) -> Result<(), DirError> {
        let mut url = self.entries_url(self.records_source, self.snapshot.height, "records");
        url.push_str("/records?page=");
        push_decimal(&mut url, page);
        url.push_str("&per_page=");
        push_decimal(&mut url, PAGE_ROWS);
        self.outbox.send(Purpose::RecordsPage(page), url)
    }

    fn request_identities(&mut self) -> Result<(), DirError> {
        let mut url = self.entries_url(self.identities_source, self.snapshot.height, "identities");
        url.push_str("/node-identities");
        self.outbox.send(Purpose::Identities, url)
    }

    fn request_score_page(&mut self, page: u64) -> Result<(), DirError> {
        let mut url = self.entries_url(
            self.scores_source,
            self.performance.height,
            "records-scores",
        );
        url.push_str("/records?page=");
        push_decimal(&mut url, page);
        url.push_str("&per_page=");
        push_decimal(&mut url, SCORE_PAGE_ROWS);
        self.outbox.send(Purpose::ScorePage(page), url)
    }

    fn request_proof(&mut self, key: ProvenKey, tries: u8) -> Result<(), DirError> {
        let bucket = self.proven.bucket.unwrap_or(0);
        let wasm_key = abci::wasm_key(self.network, key, bucket);
        let url = abci::query_path(self.network, &wasm_key, self.snapshot.height);
        self.outbox.send(Purpose::Proof(key, tries), url)
    }

    fn request_pages_ahead(&mut self) -> Result<(), DirError> {
        for page in 0..PAGES_AHEAD {
            self.request_page(page)?;
        }
        Ok(())
    }

    fn start(&mut self) -> Result<(), DirError> {
        self.request_pages_ahead()?;
        self.request_identities()?;
        self.request_score_page(0)?;
        for key in [
            ProvenKey::ActiveRoles,
            ProvenKey::KeyRotation,
            ProvenKey::Interval,
        ] {
            self.request_proof(key, 0)?;
        }
        Ok(())
    }

    pub fn feed(&mut self, response: Response<'_>) -> Result<Vec<Request>, DirError> {
        let Some(purpose) = self.outbox.take(response.id) else {
            return Ok(Vec::new());
        };
        let outcome = match purpose {
            Purpose::RecordsPage(page) => self.on_page(page, &response),
            Purpose::Identities => self.on_identities(&response),
            Purpose::ScorePage(page) => self.on_score_page(page, &response),
            Purpose::Proof(key, tries) => self.on_proof(key, tries, &response),
            Purpose::DirectorySnapshot(_) | Purpose::PerformanceSnapshot(_) => Ok(()),
        };
        match (outcome, purpose) {
            (Err(error), Purpose::RecordsPage(_) | Purpose::Identities | Purpose::ScorePage(_))
                if retryable(error) =>
            {
                self.switch_source(purpose, error)?;
            }
            (Err(error), _) => return Err(error),
            (Ok(()), _) => {}
        }
        Ok(self.outbox.drain())
    }

    fn switch_source(&mut self, purpose: Purpose, cause: DirError) -> Result<(), DirError> {
        let source = match purpose {
            Purpose::RecordsPage(_) => &mut self.records_source,
            Purpose::Identities => &mut self.identities_source,
            _ => &mut self.scores_source,
        };
        *source += 1;
        if *source >= SIGNERS {
            return Err(cause);
        }
        match purpose {
            Purpose::RecordsPage(_) => {
                self.outbox
                    .cancel(|p| !matches!(p, Purpose::RecordsPage(_)));
                self.records = RecordSet::new(self.snapshot.height);
                self.request_pages_ahead()
            }
            Purpose::Identities => self.request_identities(),
            _ => {
                self.outbox.cancel(|p| !matches!(p, Purpose::ScorePage(_)));
                self.scores = ScoreSet::new(self.performance.height);
                self.request_score_page(0)
            }
        }
    }

    fn on_page(&mut self, page: u64, response: &Response<'_>) -> Result<(), DirError> {
        let body = failed(response, Part::Records)?;
        let first = self.records.total().is_none();
        self.records.feed_page(page, body)?;
        if first {
            let pages = self.records.pages().unwrap_or(1);
            self.outbox
                .cancel(|p| !matches!(p, Purpose::RecordsPage(at) if *at >= pages));
            for later in PAGES_AHEAD..pages {
                self.request_page(later)?;
            }
        }
        if self.records.is_complete() {
            let set = core::mem::replace(&mut self.records, RecordSet::new(self.snapshot.height));
            self.verified_records = Some(set.finish(&self.snapshot.accumulator)?);
        }
        Ok(())
    }

    fn on_identities(&mut self, response: &Response<'_>) -> Result<(), DirError> {
        let body = failed(response, Part::NodeIdentities)?;
        let identities = records::parse_identities(self.snapshot.height, body)?;
        if records::identities_hash(&identities) != self.snapshot.node_identities_hash
            && !dir_canary!("dir-skip-identities-hash")
        {
            return Err(DirError::NodeIdentitiesHash);
        }
        self.identities = Some(identities);
        Ok(())
    }

    fn on_score_page(&mut self, page: u64, response: &Response<'_>) -> Result<(), DirError> {
        let body = failed(response, Part::PerformanceRecords)?;
        let first = self.scores.pages().is_none();
        self.scores.feed_page(page, body)?;
        if first {
            for later in 1..self.scores.pages().unwrap_or(1) {
                self.request_score_page(later)?;
            }
        }
        if self.scores.is_complete() {
            let set = core::mem::replace(&mut self.scores, ScoreSet::new(self.performance.height));
            self.verified_scores = Some(set.finish(&self.performance.accumulator)?);
        }
        Ok(())
    }
}

impl Fetch {
    fn on_proof(
        &mut self,
        key: ProvenKey,
        tries: u8,
        response: &Response<'_>,
    ) -> Result<(), DirError> {
        let bucket = self.proven.bucket.unwrap_or(0);
        let wasm_key = abci::wasm_key(self.network, key, bucket);
        let value = failed(response, Part::Proof).and_then(|body| {
            abci::proven_value(
                body,
                key,
                &wasm_key,
                self.snapshot.height,
                &self.snapshot.app_hash,
            )
        });
        let value = match value {
            Ok(value) => value,
            Err(error) if retryable(error) && tries + 1 < PROOF_TRIES_MAX => {
                return self.request_proof(key, tries + 1);
            }
            Err(error) => return Err(error),
        };
        self.store_proven(key, &value)
    }

    fn store_proven(&mut self, key: ProvenKey, value: &[u8]) -> Result<(), DirError> {
        match key {
            ProvenKey::ActiveRoles => {
                self.proven.bucket = Some(roles::bucket(value)?);
                self.request_proof(ProvenKey::RolesMetadata, 0)?;
                for role in 0..ROLES {
                    self.request_proof(ProvenKey::Role(u8::try_from(role).unwrap_or(0)), 0)?;
                }
            }
            ProvenKey::RolesMetadata => self.proven.metadata = Some(roles::metadata(value)?),
            ProvenKey::Role(role) => {
                let slot = self
                    .proven
                    .roles
                    .get_mut(usize::from(role))
                    .ok_or(DirError::UnknownResponse)?;
                *slot = Some(roles::role_nodes(value)?);
            }
            ProvenKey::KeyRotation => self.proven.rotation = Some(roles::key_rotation(value)?),
            ProvenKey::Interval => self.proven.interval = Some(roles::interval(value)?),
        }
        Ok(())
    }

    pub fn is_complete(&self) -> bool {
        self.outbox.pending.is_empty()
            && self.verified_records.is_some()
            && self.identities.is_some()
            && self.verified_scores.is_some()
            && self.proven.metadata.is_some()
            && self.proven.rotation.is_some()
            && self.proven.interval.is_some()
            && self.proven.roles.iter().all(Option::is_some)
    }

    fn rewarded_set(&mut self) -> Result<RewardedSet, DirError> {
        let incomplete = DirError::Incomplete(Part::Proof);
        let metadata = self.proven.metadata.ok_or(incomplete)?;
        let interval = self.proven.interval.ok_or(incomplete)?;
        let rotation = self.proven.rotation.ok_or(incomplete)?;
        let mut sets: [Vec<u32>; ROLES] = Default::default();
        for ((set, proven), count) in sets
            .iter_mut()
            .zip(self.proven.roles.iter_mut())
            .zip(metadata.counts)
        {
            *set = proven.take().ok_or(incomplete)?;
            if u64::try_from(set.len()).ok() != Some(count) {
                return Err(DirError::RewardedSetInconsistent);
            }
        }
        if !metadata.fully_assigned || metadata.epoch_id != interval.epoch_id {
            return Err(DirError::RewardedSetInconsistent);
        }
        Ok(RewardedSet {
            sets,
            interval,
            rotation,
        })
    }

    pub fn finish(mut self, now_s: u64) -> Result<Directory, DirError> {
        if !self.is_complete() {
            return Err(DirError::Incomplete(Part::Records));
        }
        let RewardedSet {
            sets,
            interval,
            rotation,
        } = self.rewarded_set()?;
        let clock = roles::clock(interval, rotation);
        clock.check_clock(now_s)?;
        let incomplete = DirError::Incomplete(Part::Records);
        let records = self.verified_records.as_ref().ok_or(incomplete)?;
        let identities = self.identities.as_ref().ok_or(incomplete)?;
        let scores = self.verified_scores.as_ref().ok_or(incomplete)?;
        let inputs = Inputs {
            records,
            identities,
            scores,
            roles: &sets,
            clock,
        };
        Ok(directory::build(
            &inputs,
            self.snapshot.height,
            self.performance.height,
        ))
    }
}
