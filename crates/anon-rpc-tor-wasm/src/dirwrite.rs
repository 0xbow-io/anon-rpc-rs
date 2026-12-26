use alloc::boxed::Box;
use alloc::collections::VecDeque;
use alloc::vec::Vec;

use anon_rpc_tor::client::{Key, StorageError as TorStorageError};

use crate::bootstrap::{Body, Documents, Shared};
use crate::dirstore::{
    self, CERTS_KEY, CONSENSUS_KEY, Chain, Header, MD_KEYS, NO_SEGMENT, Read, SEGMENT_HEADER_LEN,
    SEGMENTS_MAX,
};
use crate::driver::{Action, CACHE_KEY};

pub const JOBS_PER_GROUP_MAX: usize = 4;
pub const FULL_KEY: &str = "tor/dir/full";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Legacy {
    Absent,
    Held { len: u32, marked: bool },
    Stale,
}

impl Legacy {
    pub fn held(len: u32, mark: Option<&[u8]>) -> Self {
        Self::Held {
            len,
            marked: mark.is_some(),
        }
    }
}

#[derive(Debug)]
pub enum Kept {
    Archive {
        legacy: Legacy,
    },
    Documents {
        chain: Chain,
        certs: Vec<u8>,
        legacy: Legacy,
    },
}

pub type Orphans = [Option<&'static str>; GROUPS];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Group {
    Consensus,
    Certs,
    Md,
    Legacy,
}

pub const GROUPS: usize = 4;

impl Group {
    fn index(self) -> usize {
        match self {
            Self::Consensus => 0,
            Self::Certs => 1,
            Self::Md => 2,
            Self::Legacy => 3,
        }
    }

    fn of(key: &str) -> Option<Self> {
        match key {
            CONSENSUS_KEY => Some(Self::Consensus),
            CERTS_KEY => Some(Self::Certs),
            CACHE_KEY | FULL_KEY => Some(Self::Legacy),
            _ => dirstore::md_index(key).map(|_| Self::Md),
        }
    }
}

#[derive(Debug)]
enum Value {
    Whole(Vec<u8>),
    Shared {
        head: Option<Box<[u8; SEGMENT_HEADER_LEN]>>,
        body: Shared,
    },
}

impl From<Body> for Value {
    fn from(body: Body) -> Self {
        match body {
            Body::Owned(bytes) => Self::Whole(bytes),
            Body::Shared(body) => Self::Shared { head: None, body },
        }
    }
}

#[derive(Debug)]
enum Job {
    Client {
        key: Key,
        bytes: Vec<u8>,
    },
    Append {
        offset: u64,
        bytes: Vec<u8>,
    },
    Whole {
        bytes: Vec<u8>,
    },
    Value {
        value: Value,
        restore: Option<Chain>,
        seed: bool,
    },
    Seed {
        body: Body,
    },
    Remove,
    Mark {
        len: u32,
    },
    Unmark,
}

#[derive(Debug)]
enum Sent {
    Client { key: Key, after: After },
    Value { restore: Option<Chain>, seed: bool },
    Seed { certs: Option<Vec<u8>> },
    Remove,
    Mark,
    Unmark,
    Orphan,
}

#[derive(Debug)]
enum After {
    Nothing,
    Chain(Chain),
    Certs(Vec<u8>),
}

#[derive(Debug)]
struct Seeds {
    md: Option<Body>,
    certs: Option<Body>,
    consensus: Option<Body>,
}

#[derive(Debug)]
enum Stage {
    Idle,
    Clearing(Seeds),
    Seeding,
}

#[derive(Clone, Copy, Debug, Default)]
struct Confirmed {
    md: bool,
    certs: bool,
    consensus: bool,
}

#[derive(Debug)]
struct Inflight {
    key: &'static str,
    sent: Sent,
}

#[derive(Debug, Default)]
pub struct Reload {
    asked: bool,
    waiting: bool,
    segments: [Read; SEGMENTS_MAX],
}

pub struct Writes {
    ids: Ids,
    chain: Option<Chain>,
    certs: Option<Vec<u8>>,
    legacy: Legacy,
    archive_id: Option<u64>,
    jobs: [VecDeque<Job>; GROUPS],
    inflight: [Option<Inflight>; GROUPS],
    client_stored: [bool; GROUPS],
    stage: Stage,
    seed_consensus: Option<Body>,
    confirmed: Confirmed,
    appends_held: bool,
    #[cfg(feature = "sim")]
    sim_held_state: Vec<(&'static str, Vec<u8>)>,
    reload: Reload,
    replies: Vec<(Key, Result<(), TorStorageError>)>,
}

impl core::fmt::Debug for Writes {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Writes")
            .field("chain", &self.chain)
            .field("stage", &self.stage)
            .finish_non_exhaustive()
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Ids {
    next: u64,
}

impl Ids {
    pub fn new(seed: [u8; 8]) -> Self {
        Self {
            next: u64::from_le_bytes(seed) | 1,
        }
    }

    fn draw(&mut self) -> u64 {
        let id = self.next;
        self.next = self.next.wrapping_add(2);
        id
    }
}

impl Writes {
    pub fn new(ids: Ids, kept: Kept, orphans: Orphans, md: (u64, Option<&[u8]>)) -> Self {
        let (md_len, md_text) = md;
        let mut writes = Self {
            ids,
            chain: None,
            certs: None,
            legacy: Legacy::Absent,
            archive_id: None,
            jobs: Default::default(),
            inflight: if sim_canary!("wasm-dir-settles-orphan") {
                Default::default()
            } else {
                orphans.map(|key| {
                    key.map(|key| Inflight {
                        key,
                        sent: Sent::Orphan,
                    })
                })
            },
            client_stored: [false; GROUPS],
            stage: Stage::Idle,
            seed_consensus: None,
            confirmed: Confirmed::default(),
            appends_held: false,
            #[cfg(feature = "sim")]
            sim_held_state: Vec::new(),
            reload: Reload::default(),
            replies: Vec::new(),
        };
        match kept {
            Kept::Archive { legacy } => {
                let id = writes.ids.draw();
                writes.legacy = legacy;
                writes.archive_id = Some(id);
                writes.chain = Some(Chain::first(id, md_len));
                writes.appends_held =
                    !writes.holding_back() && !sim_canary!("wasm-dir-appends-before-set");
            }
            Kept::Documents {
                chain,
                certs,
                legacy,
            } => {
                writes.confirmed = Confirmed {
                    md: true,
                    certs: true,
                    consensus: true,
                };
                writes.legacy = legacy;
                writes.certs = Some(certs);
                writes.chain = Some(chain);
                if chain.count >= dirstore::FOLD_AT
                    && let Some(text) = md_text
                {
                    writes.fold(chain, text);
                }
            }
        }
        writes
    }

    fn fold(&mut self, old: Chain, text: &[u8]) {
        let id = self.ids.draw();
        let header = Header {
            id,
            prev: NO_SEGMENT,
            offset: 0,
        };
        self.chain = Some(Chain::first(id, old.len_bytes));
        let value = Value::Whole(dirstore::segment(header, text));
        self.push(
            Group::Md,
            Job::Value {
                value,
                restore: Some(old),
                seed: false,
            },
        );
    }

    pub fn start(&mut self, out: &mut Vec<Action>) {
        self.pump(Group::Md, out);
        self.pump(Group::Legacy, out);
    }

    pub fn on_archive(&self) -> bool {
        self.archive_id.is_some()
    }

    pub fn orphans(&self) -> Orphans {
        self.inflight
            .each_ref()
            .map(|slot| slot.as_ref().map(|inflight| inflight.key))
    }

    fn beside(&self) -> bool {
        matches!(self.legacy, Legacy::Held { .. })
    }

    fn holding_back(&self) -> bool {
        self.beside() && self.marked() && !self.confirmed.consensus
    }

    fn marked(&self) -> bool {
        matches!(self.legacy, Legacy::Held { marked: true, .. })
            && !sim_canary!("wasm-dir-seeds-beside-mark")
    }

    pub fn take_replies(&mut self) -> Vec<(Key, Result<(), TorStorageError>)> {
        core::mem::take(&mut self.replies)
    }

    fn mark_client(&mut self, group: Group) {
        if let Some(stored) = self.client_stored.get_mut(group.index()) {
            *stored = true;
        }
    }

    fn client_stored(&self, group: Group) -> bool {
        self.client_stored
            .get(group.index())
            .copied()
            .unwrap_or(false)
    }

    #[cfg(feature = "sim")]
    pub fn sim_hold_state(&mut self, key: &'static str, bytes: Vec<u8>) -> Option<Vec<u8>> {
        if self.appends_held && sim_canary!("wasm-dir-holds-state") {
            self.sim_held_state.push((key, bytes));
            return None;
        }
        Some(bytes)
    }

    fn release(&mut self, out: &mut Vec<Action>) {
        if !self.appends_held {
            return;
        }
        self.appends_held = false;
        if !self.confirmed.md {
            self.chain = None;
        }
        #[cfg(feature = "sim")]
        for (key, bytes) in core::mem::take(&mut self.sim_held_state) {
            out.push(Action::Store { key, bytes });
        }
        self.pump(Group::Md, out);
    }

    fn push(&mut self, group: Group, job: Job) {
        let Some(jobs) = self.jobs.get_mut(group.index()) else {
            return;
        };
        assert!(
            jobs.len() < JOBS_PER_GROUP_MAX,
            "a group holds a seed, a fold and the client's one write at most"
        );
        jobs.push_back(job);
    }
}

impl Writes {
    pub fn client_store(&mut self, key: Key, bytes: Vec<u8>, out: &mut Vec<Action>) {
        match key {
            Key::Consensus | Key::AuthCerts | Key::Microdescs if self.holding_back() => {
                self.replies.push((key, Err(TorStorageError::Full)));
            }
            Key::Consensus => {
                self.mark_client(Group::Consensus);
                self.seed_consensus = None;
                self.push(Group::Consensus, Job::Client { key, bytes });
                self.pump(Group::Consensus, out);
            }
            Key::AuthCerts if self.certs.as_deref() == Some(bytes.as_slice()) => {
                self.replies.push((key, Ok(())));
            }
            Key::AuthCerts => {
                self.mark_client(Group::Certs);
                self.push(Group::Certs, Job::Client { key, bytes });
                self.pump(Group::Certs, out);
            }
            Key::Microdescs => {
                self.mark_client(Group::Md);
                self.push(Group::Md, Job::Whole { bytes });
                self.pump(Group::Md, out);
            }
            Key::Guards | Key::Cbt => self.replies.push((key, Err(TorStorageError::Full))),
        }
    }

    pub fn client_append(&mut self, key: Key, offset: u64, bytes: Vec<u8>, out: &mut Vec<Action>) {
        if key != Key::Microdescs || self.holding_back() {
            self.replies.push((key, Err(TorStorageError::Full)));
            return;
        }
        self.push(Group::Md, Job::Append { offset, bytes });
        self.pump(Group::Md, out);
    }

    pub fn on_usable(&mut self, documents: Option<Documents>, whole: bool, out: &mut Vec<Action>) {
        if self.archive_id.is_none() && self.confirmed.consensus {
            self.remove_archive(out);
        }
        let rewrite = sim_canary!("wasm-dir-rewrites-stored");
        if !matches!(self.stage, Stage::Idle) || !(self.archive_id.is_some() || rewrite) {
            return;
        }
        let Some(documents) = documents else {
            self.release(out);
            return;
        };
        self.stage = Stage::Seeding;
        if self.holding_back() {
            self.release(out);
            return;
        }
        let md_whole = self.client_stored(Group::Md);
        if !whole && !md_whole {
            self.chain = None;
        }
        let md = (self.chain.is_some() && whole && !md_whole).then_some(documents.microdescs);
        let certs = (!self.client_stored(Group::Certs) && !documents.certs.bytes().is_empty())
            .then_some(documents.certs);
        let consensus = (!self.client_stored(Group::Consensus)).then(|| match md {
            Some(_) => documents.consensus,
            None => documents.consensus.into_owned(),
        });
        let seeds = Seeds {
            md,
            certs,
            consensus,
        };
        if self.legacy == Legacy::Stale {
            self.stage = Stage::Clearing(seeds);
            self.push(Group::Legacy, Job::Remove);
            self.pump(Group::Legacy, out);
            return;
        }
        self.sow(seeds, out);
    }

    fn sow(&mut self, seeds: Seeds, out: &mut Vec<Action>) {
        self.stage = Stage::Seeding;
        let md = seeds.md.is_some() || self.client_stored(Group::Md) || self.confirmed.md;
        let certs =
            seeds.certs.is_some() || self.client_stored(Group::Certs) || self.confirmed.certs;
        let consensus = seeds.consensus.is_some() || self.client_stored(Group::Consensus);
        let whole_set = md && certs && consensus && !self.confirmed.consensus;
        if let Some(microdescs) = seeds.md {
            self.seed_md(microdescs, out);
        }
        if let Some(body) = seeds.certs {
            self.push(Group::Certs, Job::Seed { body });
            self.pump(Group::Certs, out);
        }
        if !whole_set {
            self.release(out);
        }
        self.seed_consensus = seeds.consensus;
        self.release_consensus(out);
    }

    fn seed_md(&mut self, microdescs: Body, out: &mut Vec<Action>) {
        let id = match self.archive_id {
            Some(id) => id,
            None => self.ids.draw(),
        };
        let header = Header {
            id,
            prev: NO_SEGMENT,
            offset: 0,
        };
        let value = match microdescs {
            Body::Owned(text) => Value::Whole(dirstore::segment(header, &text)),
            Body::Shared(body) => Value::Shared {
                head: Some(Box::new(dirstore::head(header))),
                body,
            },
        };
        let job = Job::Value {
            value,
            restore: None,
            seed: true,
        };
        self.push(Group::Md, job);
        self.pump(Group::Md, out);
    }

    fn release_consensus(&mut self, out: &mut Vec<Action>) {
        if !self.set_ready() {
            return;
        }
        if let Some(body) = self.seed_consensus.take() {
            self.push(Group::Consensus, Job::Seed { body });
        }
        self.pump(Group::Consensus, out);
    }

    fn set_ready(&self) -> bool {
        let ready = self.confirmed.md && self.confirmed.certs;
        (ready || sim_canary!("wasm-dir-seeds-consensus-early")) && !self.holding_back()
    }
}

impl Writes {
    fn pump(&mut self, group: Group, out: &mut Vec<Action>) {
        if group == Group::Consensus && self.holding_back() {
            self.drop_consensus();
            return;
        }
        if group == Group::Consensus && !self.set_ready() {
            return;
        }
        // Bound: each pass sends or drops one job, and a group holds at most JOBS_PER_GROUP_MAX.
        for _ in 0..=JOBS_PER_GROUP_MAX {
            if self.inflight.get(group.index()).is_none_or(Option::is_some) {
                return;
            }
            let headless = !self.confirmed.md && self.chain.is_some();
            let held = group == Group::Md
                && (self.appends_held || headless)
                && !sim_canary!("wasm-dir-appends-before-set");
            let Some(jobs) = self.jobs.get_mut(group.index()) else {
                return;
            };
            let next = if held {
                jobs.iter()
                    .position(|job| !matches!(job, Job::Append { .. }))
            } else {
                Some(0)
            };
            let Some(job) = next.and_then(|at| jobs.remove(at)) else {
                return;
            };
            self.send(group, job, out);
        }
    }

    fn remove_archive(&mut self, out: &mut Vec<Action>) {
        let index = Group::Legacy.index();
        let removing = self
            .jobs
            .get(index)
            .is_some_and(|jobs| jobs.iter().any(|job| matches!(job, Job::Remove)))
            || self.inflight.get(index).is_some_and(|slot| {
                slot.as_ref()
                    .is_some_and(|inflight| matches!(inflight.sent, Sent::Remove))
            });
        if self.legacy == Legacy::Absent || removing || sim_canary!("wasm-dir-keeps-archive") {
            return;
        }
        self.push(Group::Legacy, Job::Remove);
        self.pump(Group::Legacy, out);
    }

    fn refuse_beside(&mut self, out: &mut Vec<Action>) {
        let Legacy::Held { len, marked } = self.legacy else {
            return;
        };
        if self.confirmed.consensus || !self.beside() {
            return;
        }
        self.legacy = Legacy::Held { len, marked: true };
        self.seed_consensus = None;
        self.drop_consensus();
        if !marked {
            self.push(Group::Legacy, Job::Mark { len });
            self.pump(Group::Legacy, out);
        }
    }

    fn drop_consensus(&mut self) {
        let Some(jobs) = self.jobs.get_mut(Group::Consensus.index()) else {
            return;
        };
        for job in core::mem::take(jobs) {
            if let Job::Client { key, .. } = job {
                self.replies.push((key, Err(TorStorageError::Full)));
            }
        }
    }

    fn send(&mut self, group: Group, job: Job, out: &mut Vec<Action>) {
        let (key, sent, action) = match job {
            Job::Client { key, bytes } => {
                let name = if key == Key::AuthCerts {
                    CERTS_KEY
                } else {
                    CONSENSUS_KEY
                };
                let after = if key == Key::AuthCerts {
                    After::Certs(bytes.clone())
                } else {
                    After::Nothing
                };
                (
                    name,
                    Sent::Client { key, after },
                    store(name, Value::Whole(bytes)),
                )
            }
            Job::Append { offset, bytes } => {
                let Some((name, value, after)) = self.append(offset, &bytes) else {
                    self.chain = None;
                    self.replies
                        .push((Key::Microdescs, Err(TorStorageError::Full)));
                    return;
                };
                let sent = Sent::Client {
                    key: Key::Microdescs,
                    after: After::Chain(after),
                };
                (name, sent, store(name, Value::Whole(value)))
            }
            Job::Whole { bytes } => self.whole(&bytes),
            Job::Value {
                value,
                restore,
                seed,
            } => (
                MD_KEYS[0],
                Sent::Value { restore, seed },
                store(MD_KEYS[0], value),
            ),
            Job::Seed { body } => {
                let name = if group == Group::Certs {
                    CERTS_KEY
                } else {
                    CONSENSUS_KEY
                };
                let certs = (group == Group::Certs).then(|| body.bytes().to_vec());
                (name, Sent::Seed { certs }, store(name, Value::from(body)))
            }
            Job::Remove => (CACHE_KEY, Sent::Remove, Action::Remove { key: CACHE_KEY }),
            Job::Unmark => (FULL_KEY, Sent::Unmark, Action::Remove { key: FULL_KEY }),
            Job::Mark { len } => {
                let bytes = len.to_le_bytes().to_vec();
                (
                    FULL_KEY,
                    Sent::Mark,
                    Action::Store {
                        key: FULL_KEY,
                        bytes,
                    },
                )
            }
        };
        if let Some(slot) = self.inflight.get_mut(group.index()) {
            *slot = Some(Inflight { key, sent });
        }
        out.push(action);
    }

    fn append(&mut self, offset: u64, bytes: &[u8]) -> Option<(&'static str, Vec<u8>, Chain)> {
        let chain = self.chain?;
        let index = chain.next()?;
        let header = Header {
            id: self.ids.draw(),
            prev: chain.last_id,
            offset,
        };
        if !chain.follows(&header) {
            return None;
        }
        let name = *MD_KEYS.get(index)?;
        let added = u64::try_from(bytes.len()).ok()?;
        let after = Chain {
            last_id: header.id,
            len_bytes: chain.len_bytes.checked_add(added)?,
            count: (index + 1).min(SEGMENTS_MAX),
        };
        Some((name, dirstore::segment(header, bytes), after))
    }

    fn whole(&mut self, bytes: &[u8]) -> (&'static str, Sent, Action) {
        let id = self.ids.draw();
        let header = Header {
            id,
            prev: NO_SEGMENT,
            offset: 0,
        };
        let len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
        let sent = Sent::Client {
            key: Key::Microdescs,
            after: After::Chain(Chain::first(id, len)),
        };
        let value = dirstore::segment(header, bytes);
        (MD_KEYS[0], sent, store(MD_KEYS[0], Value::Whole(value)))
    }
}

fn store(key: &'static str, value: Value) -> Action {
    match value {
        Value::Whole(bytes) => Action::Store { key, bytes },
        Value::Shared { head, body } => Action::StoreShared { key, head, body },
    }
}

impl Writes {
    pub fn on_stored(&mut self, key: &str, ok: bool, out: &mut Vec<Action>) -> bool {
        let Some(group) = Group::of(key) else {
            return false;
        };
        let matches = self
            .inflight
            .get(group.index())
            .is_some_and(|slot| slot.as_ref().is_some_and(|inflight| inflight.key == key));
        if !matches {
            return true;
        }
        let Some(Inflight { sent, .. }) =
            self.inflight.get_mut(group.index()).and_then(Option::take)
        else {
            return true;
        };
        let advances = ok || sim_canary!("wasm-dir-advances-on-failed-write");
        let refused = !advances && group != Group::Legacy && !matches!(sent, Sent::Orphan);
        if refused {
            self.refuse_beside(out);
        }
        let set_settled = group == Group::Consensus && !matches!(sent, Sent::Orphan);
        self.settle(sent, ok, advances, out);
        if refused || set_settled {
            self.release(out);
        }
        self.pump(group, out);
        self.release_consensus(out);
        true
    }

    fn settle(&mut self, sent: Sent, ok: bool, advances: bool, out: &mut Vec<Action>) {
        match sent {
            Sent::Client { key, after } => {
                match (after, advances) {
                    (After::Chain(chain), true) => {
                        self.confirmed.md |= chain.count == 1;
                        self.chain = Some(chain);
                    }
                    (After::Chain(_), false) => self.chain = None,
                    (After::Certs(bytes), true) => {
                        self.confirmed.certs = true;
                        self.certs = Some(bytes);
                    }
                    (After::Certs(_), false) => self.certs = None,
                    (After::Nothing, true) => self.consensus_stored(out),
                    (After::Nothing, false) => {}
                }
                let result = if ok {
                    Ok(())
                } else {
                    Err(TorStorageError::Full)
                };
                self.replies.push((key, result));
            }
            Sent::Value { restore, seed } => {
                if !advances {
                    self.chain = restore;
                }
                self.confirmed.md |= seed && advances;
            }
            Sent::Seed { certs: Some(bytes) } if advances => {
                self.confirmed.certs = true;
                self.certs = Some(bytes);
            }
            Sent::Seed { certs: None } if advances => self.consensus_stored(out),
            Sent::Remove => self.cleared(ok, out),
            Sent::Seed { .. } | Sent::Mark | Sent::Unmark | Sent::Orphan => {}
        }
    }

    fn consensus_stored(&mut self, out: &mut Vec<Action>) {
        self.confirmed.consensus = true;
        self.remove_archive(out);
    }

    fn cleared(&mut self, ok: bool, out: &mut Vec<Action>) {
        if ok {
            self.legacy = Legacy::Absent;
            if !sim_canary!("wasm-dir-keeps-mark") {
                self.push(Group::Legacy, Job::Unmark);
                self.pump(Group::Legacy, out);
            }
        } else if self.legacy == Legacy::Stale {
            self.legacy = Legacy::Held {
                len: 0,
                marked: false,
            };
        }
        if !matches!(self.stage, Stage::Clearing(_)) {
            return;
        }
        if let Stage::Clearing(seeds) = core::mem::replace(&mut self.stage, Stage::Seeding) {
            self.sow(seeds, out);
        }
    }
}

impl Writes {
    #[cfg(feature = "sim")]
    pub fn reload_asked(&self) -> bool {
        self.reload.asked
    }

    pub fn reload(&mut self, out: &mut Vec<Action>) {
        if self.reload.asked {
            return;
        }
        self.reload = Reload {
            asked: true,
            waiting: false,
            segments: Default::default(),
        };
        let index = Group::Md.index();
        let busy = self.inflight.get(index).is_some_and(Option::is_some);
        if busy && sim_canary!("wasm-dir-reload-waits-on-writes") {
            return;
        }
        self.start_reload(out);
    }

    fn start_reload(&mut self, out: &mut Vec<Action>) {
        if !self.reload.asked || self.reload.waiting {
            return;
        }
        self.reload.waiting = true;
        for key in MD_KEYS {
            out.push(Action::Load { key });
        }
    }

    pub fn on_loaded(&mut self, key: &str, value: Option<Vec<u8>>) -> Option<Vec<u8>> {
        let index = dirstore::md_index(key)?;
        if !self.reload.waiting {
            return None;
        }
        if let Some(slot) = self.reload.segments.get_mut(index) {
            *slot = Read::Done(value);
        }
        if !self.reload.segments.iter().all(Read::is_done) {
            return None;
        }
        let segments = core::mem::take(&mut self.reload.segments).map(Read::into_value);
        self.reload = Reload::default();
        let assembled = dirstore::assemble(segments);
        let index = Group::Md.index();
        let idle = self.inflight.get(index).is_some_and(Option::is_none)
            && self.jobs.get(index).is_some_and(VecDeque::is_empty);
        if idle {
            self.chain = assembled.as_ref().map(|assembled| assembled.chain);
        }
        Some(
            assembled
                .map(|assembled| assembled.text)
                .unwrap_or_default(),
        )
    }
}
