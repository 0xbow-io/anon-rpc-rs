use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;

use super::span::Component;
use super::{Client, Key, Output, StorageError, Transport};
use crate::kind::Kind;
use crate::path::guard::GuardSet;
use crate::path::state;

pub(crate) const GUARD_WRITE_GAP_MS: u64 = 5_000;
pub(crate) const CBT_FLUSH_MS: u64 = 10_000;
pub(crate) const CBT_UNSAVED_MAX: u32 = 32;

pub(crate) struct Store {
    loading: BTreeSet<Key>,
    storing: BTreeSet<Key>,
    dirty: BTreeSet<Key>,
    due_ms: BTreeMap<Key, u64>,
    stored_ms: BTreeMap<Key, u64>,
    unsaved_samples: u32,
    loaded: bool,
    settled: BTreeMap<Key, Vec<u8>>,
    writing: BTreeMap<Key, Vec<u8>>,
}

fn small(key: Key) -> bool {
    matches!(key, Key::Guards | Key::Cbt)
}

impl Store {
    pub(crate) fn new() -> Self {
        Self {
            loading: BTreeSet::new(),
            storing: BTreeSet::new(),
            dirty: BTreeSet::new(),
            due_ms: BTreeMap::new(),
            stored_ms: BTreeMap::new(),
            unsaved_samples: 0,
            loaded: false,
            settled: BTreeMap::new(),
            writing: BTreeMap::new(),
        }
    }

    pub(crate) fn flush_at_ms(&self) -> Option<u64> {
        self.due_ms.values().copied().min()
    }

    pub(crate) fn unsaved(&self) -> bool {
        !self.due_ms.is_empty()
    }
}

pub(crate) fn load_error_kind(key: Key, error: StorageError) -> Option<Kind> {
    match (error, key.in_state_dir()) {
        (StorageError::Missing, _) => None,
        (StorageError::Permission, _) => Some(Kind::FsPermissions),
        (StorageError::AccessFailed | StorageError::Full, true) => {
            Some(Kind::PersistentStateAccessFailed)
        }
        (StorageError::AccessFailed | StorageError::Full, false) => Some(Kind::CacheAccessFailed),
    }
}

impl<T: Transport> Client<T> {
    pub(crate) fn load_all(&mut self) {
        self.store.loaded = false;
        for key in Key::ALL.into_iter().filter(|key| *key != Key::Microdescs) {
            self.store.loading.insert(key);
            self.emit(Output::Load { key });
        }
    }

    pub(crate) fn store_loaded(&self) -> bool {
        self.store.loaded
    }

    pub(crate) fn load_key(&mut self, key: Key) {
        if self.store.loading.insert(key) {
            self.emit(Output::Load { key });
        }
    }

    pub(crate) fn on_loaded(&mut self, key: Key, result: Result<Vec<u8>, StorageError>) {
        if !self.store.loading.remove(&key) {
            return;
        }
        self.span(Component::Store, "loaded", key.file_name());
        if self.boot.reloading() {
            assert!(key == Key::Microdescs && self.store.loading.is_empty());
            if let Ok(bytes) = result {
                self.boot_loaded(key, bytes);
            }
            return self.install_reloaded();
        }
        match result {
            Ok(bytes) => {
                if small(key) {
                    self.store.settled.insert(key, bytes.clone());
                }
                self.boot_loaded(key, bytes);
            }
            Err(error) => {
                if let Some(kind) = load_error_kind(key, error) {
                    self.boot_block(kind, "Tor storage is unusable");
                }
            }
        }
        if self.store.loading.is_empty() {
            self.store.loaded = true;
            self.boot_start();
        }
    }

    pub(crate) fn decode_guards(&mut self, bytes: &[u8]) -> Result<(), Kind> {
        let set = match state::decode_guards(bytes) {
            Ok(set) => set,
            Err(_) if sim_canary!("client-corrupt-state-ignored") => GuardSet::default(),
            Err(_) => return Err(Kind::PersistentStateCorrupted),
        };
        let now = self.now;
        self.guards = crate::path::manager::GuardMgr::new(set, now);
        Ok(())
    }

    pub(crate) fn decode_cbt(&mut self, bytes: &[u8]) -> Result<(), Kind> {
        match state::decode_cbt(bytes) {
            Ok(cbt) => self.cbt = cbt,
            Err(_) if sim_canary!("client-cbt-unreadable-blocks") => {
                return Err(Kind::PersistentStateCorrupted);
            }
            Err(_) => self.span(Component::Store, "discarded", Key::Cbt.file_name()),
        }
        Ok(())
    }

    fn encode(&mut self, key: Key) -> Vec<u8> {
        match key {
            Key::Guards => state::encode_guards(self.guards.guards()).into_bytes(),
            Key::Cbt => state::encode_cbt(&self.cbt).into_bytes(),
            Key::Consensus if sim_canary!("client-keeps-consensus-text") => {
                self.boot.consensus_text().as_bytes().to_vec()
            }
            Key::Consensus => self.boot.take_consensus_text().into_bytes(),
            Key::AuthCerts => self.boot.certs_text().as_bytes().to_vec(),
            Key::Microdescs if sim_canary!("client-keeps-microdesc-text") => {
                self.boot.mds_text().as_bytes().to_vec()
            }
            Key::Microdescs => self.boot.take_mds_text().into_bytes(),
        }
    }

    pub(crate) fn store_key(&mut self, key: Key) {
        if !self.store.loaded {
            return;
        }
        if self.store.storing.contains(&key) {
            self.store.dirty.insert(key);
            return;
        }
        if key == Key::Consensus && self.boot.consensus_text().is_empty() {
            return;
        }
        if key == Key::Microdescs && self.boot.mds_text().is_empty() {
            return;
        }
        let bytes = self.encode(key);
        let unchanged = self.store.settled.get(&key) == Some(&bytes);
        if unchanged && !sim_canary!("client-stores-unchanged-state") {
            return;
        }
        if small(key) {
            self.store.writing.insert(key, bytes.clone());
        }
        #[cfg(feature = "sim")]
        assert!(match key {
            Key::Guards => state::decode_guards(&bytes).is_ok(),
            Key::Cbt => state::decode_cbt(&bytes).is_ok(),
            Key::Consensus | Key::AuthCerts | Key::Microdescs => true,
        });
        self.store.storing.insert(key);
        if !sim_canary!("client-guard-gap-from-request") {
            self.store.stored_ms.insert(key, self.now.mono_ms);
            self.store.due_ms.remove(&key);
        }
        self.emit(Output::Store { key, bytes });
    }

    pub(crate) fn store_guards(&mut self) {
        if self.booting() || sim_canary!("client-stores-state-per-change") {
            return self.store_key(Key::Guards);
        }
        let gap_ms = if sim_canary!("client-guards-wait-a-minute") {
            60_000
        } else {
            GUARD_WRITE_GAP_MS
        };
        let last_ms = self.store.stored_ms.get(&Key::Guards).copied();
        let at_ms = last_ms.map_or(0, |last_ms| last_ms.saturating_add(gap_ms));
        self.store_by(Key::Guards, at_ms);
    }

    pub(crate) fn store_cbt(&mut self) {
        self.store.unsaved_samples = self.store.unsaved_samples.saturating_add(1);
        let full = self.store.unsaved_samples >= CBT_UNSAVED_MAX;
        if self.booting() || full || sim_canary!("client-stores-state-per-change") {
            return self.store_now(Key::Cbt);
        }
        let at_ms = self.now.mono_ms.saturating_add(CBT_FLUSH_MS);
        self.store_by(Key::Cbt, at_ms);
    }

    fn booting(&self) -> bool {
        self.boot.md.remaining() || !self.boot.is_usable()
    }

    fn store_by(&mut self, key: Key, at_ms: u64) {
        if at_ms <= self.now.mono_ms {
            return self.store_now(key);
        }
        let due_ms = self.store.due_ms.entry(key).or_insert(at_ms);
        *due_ms = (*due_ms).min(at_ms);
    }

    fn store_now(&mut self, key: Key) {
        self.store.due_ms.remove(&key);
        if key == Key::Cbt {
            self.store.unsaved_samples = 0;
        }
        if sim_canary!("client-guard-gap-from-request") {
            self.store.stored_ms.insert(key, self.now.mono_ms);
        }
        self.store_key(key);
    }

    pub(crate) fn flush_state(&mut self, force: bool) {
        let now_ms = self.now.mono_ms;
        let due: Vec<Key> = self
            .store
            .due_ms
            .iter()
            .filter(|(_, at_ms)| force || **at_ms <= now_ms)
            .map(|(key, _)| *key)
            .collect();
        for key in due {
            self.store_now(key);
        }
    }

    pub(crate) fn on_stored(&mut self, key: Key, result: Result<(), StorageError>) {
        if !self.store.storing.remove(&key) {
            return;
        }
        let written = self.store.writing.remove(&key);
        match result {
            Ok(()) => {
                if let Some(bytes) = written {
                    self.store.settled.insert(key, bytes);
                }
            }
            Err(error) => {
                self.store.settled.remove(&key);
                let kind = load_error_kind(key, error).unwrap_or(Kind::PersistentStateAccessFailed);
                self.span(Component::Store, "store-failed", kind.name());
            }
        }
        if self.store.dirty.remove(&key) {
            self.store_key(key);
        }
    }
}
