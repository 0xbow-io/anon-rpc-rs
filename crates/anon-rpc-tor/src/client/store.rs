use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;

use super::boot::{Kept, TEXT_LEN_MAX};
use super::span::Component;
use super::{Client, Key, Output, StorageError, Transport};
use crate::dir::Microdesc;
use crate::kind::Kind;
use crate::path::guard::GuardSet;
use crate::path::state;

pub(crate) const GUARD_WRITE_GAP_MS: u64 = 5_000;
pub(crate) const CBT_FLUSH_MS: u64 = 10_000;
pub(crate) const CBT_UNSAVED_MAX: u32 = 32;
pub const MD_FILE_WASTE_PERCENT_MAX: u64 = 100;
const MD_INTRO_LINE: &str = "\nonion-key\n";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum MdFile {
    Unknown,
    Known { len_bytes: u64, live_bytes: u64 },
}

fn wasteful(len_bytes: u64, live_bytes: u64) -> bool {
    let waste_bytes = u128::from(len_bytes.saturating_sub(live_bytes));
    waste_bytes * 100 > u128::from(live_bytes) * u128::from(MD_FILE_WASTE_PERCENT_MAX)
}

pub(crate) struct Store {
    loading: BTreeSet<Key>,
    storing: BTreeMap<Key, Write>,
    dirty: BTreeSet<Key>,
    due_ms: BTreeMap<Key, u64>,
    stored_ms: BTreeMap<Key, u64>,
    unsaved_samples: u32,
    loaded: bool,
    settled: BTreeMap<Key, Vec<u8>>,
    md_file: MdFile,
}

enum Write {
    Small(Vec<u8>),
    Directory,
    Microdescs(MdFile),
}

fn small(key: Key) -> bool {
    matches!(key, Key::Guards | Key::Cbt)
}

impl Store {
    pub(crate) fn new() -> Self {
        Self {
            loading: BTreeSet::new(),
            storing: BTreeMap::new(),
            dirty: BTreeSet::new(),
            due_ms: BTreeMap::new(),
            stored_ms: BTreeMap::new(),
            unsaved_samples: 0,
            loaded: false,
            settled: BTreeMap::new(),
            md_file: MdFile::Unknown,
        }
    }

    pub(crate) fn md_file_keeps(&mut self, adoptable: usize, held: usize) -> bool {
        let MdFile::Known {
            len_bytes,
            live_bytes,
        } = self.md_file
        else {
            return false;
        };
        let kept = u128::from(live_bytes) * adoptable as u128 / (held.max(1) as u128);
        let live_bytes = u64::try_from(kept).unwrap_or(live_bytes).min(live_bytes);
        if wasteful(len_bytes, live_bytes) {
            return false;
        }
        self.md_file = MdFile::Known {
            len_bytes,
            live_bytes,
        };
        true
    }

    pub(crate) fn flush_at_ms(&self) -> Option<u64> {
        self.due_ms.values().copied().min()
    }

    pub(crate) fn unsaved(&self) -> bool {
        !self.due_ms.is_empty()
    }
}

pub fn md_file_lines(mut bytes: Vec<u8>) -> (String, usize) {
    let lines_len = bytes
        .iter()
        .rposition(|&byte| byte == b'\n')
        .map_or(0, |at| at + 1);
    bytes.truncate(lines_len);
    let Ok(mut text) = String::from_utf8(bytes) else {
        return (String::new(), 0);
    };
    let last_start = text
        .rfind(MD_INTRO_LINE)
        .map_or(0, |at| at + 1)
        .min(text.len());
    let last = text.get(last_start..).unwrap_or_default();
    let whole = last.is_empty() || Microdesc::parse(last).is_ok();
    if !whole && !sim_canary!("client-keeps-torn-microdescriptor") {
        text.truncate(last_start);
    }
    let len = text.len();
    (text, len)
}

pub(crate) fn load_error_kind(key: Key, error: StorageError) -> Option<Kind> {
    match (error, key.in_state_dir()) {
        (StorageError::Missing, _) => None,
        (_, _) if sim_canary!("client-storage-errors-untyped") => {
            Some(Kind::PersistentStateAccessFailed)
        }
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
            self.boot_loaded(key, result.unwrap_or_default());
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

    pub(super) fn read_md_file(&mut self, bytes: Vec<u8>) -> String {
        let read_len = bytes.len();
        let (text, lines_len) = md_file_lines(bytes);
        let file_len = if sim_canary!("client-appends-after-torn-tail") {
            read_len
        } else {
            lines_len
        };
        self.store.md_file = MdFile::Known {
            len_bytes: u64::try_from(file_len).unwrap_or(u64::MAX),
            live_bytes: 0,
        };
        text
    }

    pub(super) fn settle_md_file(&mut self, loaded: &str, kept: &Kept) {
        let MdFile::Known { len_bytes, .. } = self.store.md_file else {
            return;
        };
        self.store.md_file = MdFile::Known {
            len_bytes,
            live_bytes: kept.live_bytes,
        };
        if !wasteful(len_bytes, kept.live_bytes) {
            return;
        }
        let tail = self.boot.take_mds_text();
        let live_len = usize::try_from(kept.live_bytes).unwrap_or(usize::MAX);
        let mut compacted = String::new();
        compacted.reserve_exact(live_len.saturating_add(tail.len()).min(TEXT_LEN_MAX));
        let skipped = usize::from(sim_canary!("client-compaction-drops-first"));
        for &(start, len) in kept.spans.iter().skip(skipped) {
            let end = start.saturating_add(len);
            compacted.push_str(loaded.get(start..end).unwrap_or_default());
        }
        compacted.push_str(&tail);
        self.boot.set_whole_mds(compacted);
        self.span(Component::Store, "compacted", Key::Microdescs.file_name());
    }

    fn md_output(&mut self, bytes: Vec<u8>) -> Option<(Output, MdFile)> {
        let key = Key::Microdescs;
        let added_bytes = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
        let whole = core::mem::take(&mut self.boot.mds_whole);
        let MdFile::Known {
            len_bytes,
            live_bytes,
        } = self.store.md_file
        else {
            self.span(Component::Store, "dropped", key.file_name());
            return None;
        };
        if whole || len_bytes == 0 {
            let after = MdFile::Known {
                len_bytes: added_bytes,
                live_bytes: added_bytes,
            };
            return Some((Output::Store { key, bytes }, after));
        }
        let after_bytes = len_bytes.saturating_add(added_bytes);
        if after_bytes > TEXT_LEN_MAX as u64 {
            self.store.md_file = MdFile::Unknown;
            self.span(Component::Store, "dropped", key.file_name());
            return None;
        }
        let after = MdFile::Known {
            len_bytes: after_bytes,
            live_bytes: live_bytes.saturating_add(added_bytes),
        };
        let append = Output::Append {
            key,
            offset_bytes: len_bytes,
            bytes,
        };
        Some((append, after))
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
            Ok(_) if sim_canary!("client-cbt-ignores-history") => {}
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
        if self.store.storing.contains_key(&key) {
            self.store.dirty.insert(key);
            return;
        }
        if key == Key::Consensus && self.boot.consensus_text().is_empty() {
            return;
        }
        if key == Key::Microdescs && self.boot.mds_text().is_empty() && !self.boot.mds_whole {
            return;
        }
        let bytes = self.encode(key);
        let unchanged = self.store.settled.get(&key) == Some(&bytes);
        if unchanged && !sim_canary!("client-stores-unchanged-state") {
            return;
        }
        #[cfg(feature = "sim")]
        assert!(match key {
            Key::Guards => state::decode_guards(&bytes).is_ok(),
            Key::Cbt => state::decode_cbt(&bytes).is_ok(),
            Key::Consensus | Key::AuthCerts | Key::Microdescs => true,
        });
        let (output, write) = if key == Key::Microdescs {
            let Some((output, after)) = self.md_output(bytes) else {
                return;
            };
            (output, Write::Microdescs(after))
        } else if small(key) {
            let write = Write::Small(bytes.clone());
            (Output::Store { key, bytes }, write)
        } else {
            (Output::Store { key, bytes }, Write::Directory)
        };
        self.store.storing.insert(key, write);
        if !sim_canary!("client-guard-gap-from-request") {
            self.store.stored_ms.insert(key, self.now.mono_ms);
            self.store.due_ms.remove(&key);
        }
        self.emit(output);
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
        let Some(write) = self.store.storing.remove(&key) else {
            return;
        };
        if sim_canary!("client-store-reply-forgets-md-length")
            && let Some(Write::Microdescs(after)) = self.store.storing.get_mut(&Key::Microdescs)
        {
            *after = MdFile::Unknown;
        }
        match (write, result.is_ok()) {
            (Write::Microdescs(after), true) => self.store.md_file = after,
            (Write::Microdescs(_), false) => self.store.md_file = MdFile::Unknown,
            (Write::Small(bytes), true) => {
                self.store.settled.insert(key, bytes);
            }
            (Write::Small(_) | Write::Directory, _) => {}
        }
        match result {
            Ok(()) => {}
            Err(error) => {
                self.store.settled.remove(&key);
                let kind = load_error_kind(key, error).unwrap_or(Kind::PersistentStateAccessFailed);
                self.span(Component::Store, "store-failed", kind.name());
                sim_canary!("client-store-failure-blocks", {
                    self.boot_block(kind, "Tor storage is unusable");
                });
            }
        }
        if self.store.dirty.remove(&key) {
            self.store_key(key);
        }
    }
}
