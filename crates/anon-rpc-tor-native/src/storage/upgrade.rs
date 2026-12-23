use std::collections::BTreeMap;
use std::io::ErrorKind;

use anon_rpc_tor::client::Key;
use anon_rpc_tor::upgrade::{
    self, ARTI_DIR_DB, ARTI_DIR_JOURNAL, ARTI_DIR_LOCK, ARTI_GUARDS, ARTI_TIMEOUTS,
};

use super::{Area, Disk, DiskError};

const PERSIST_ORDER: [Key; 5] = [
    Key::Consensus,
    Key::AuthCerts,
    Key::Microdescs,
    Key::Cbt,
    Key::Guards,
];

enum Persist {
    Write,
    Rename(String),
    Done,
}

struct Entry {
    bytes: Option<Vec<u8>>,
    served: bool,
    persist: Persist,
}

impl Entry {
    fn write(bytes: Vec<u8>) -> Entry {
        Entry {
            bytes: Some(bytes),
            served: false,
            persist: Persist::Write,
        }
    }
}

pub(crate) struct Import {
    files: BTreeMap<Key, Entry>,
    old_cache: Vec<String>,
}

pub(crate) enum Upgrade {
    Unchecked,
    Settled,
    Pending(Import),
}

pub(crate) enum Step<'a> {
    Write(Key, &'a [u8]),
    Rename(&'a str, Key),
}

fn read<D: Disk + ?Sized>(disk: &mut D, area: Area, name: &str) -> Option<Vec<u8>> {
    disk.read(area, name).ok().flatten()
}

fn cache<D: Disk + ?Sized>(disk: &mut D, files: &mut BTreeMap<Key, Entry>) -> Option<Vec<String>> {
    if disk.exists(Area::Cache, ARTI_DIR_JOURNAL).unwrap_or(true) {
        return None;
    }
    let db = disk.pages(Area::Cache, ARTI_DIR_DB).ok().flatten()?;
    let found = upgrade::dir_cache(db).ok()?;
    let consensus = read(disk, Area::Cache, &found.consensus_blob)?;
    if std::str::from_utf8(&consensus).is_err() {
        return None;
    }
    let renamed = Entry {
        bytes: Some(consensus),
        served: false,
        persist: Persist::Rename(found.consensus_blob),
    };
    files.insert(Key::Consensus, renamed);
    for (key, bytes) in [
        (Key::AuthCerts, found.certs),
        (Key::Microdescs, found.microdescs),
    ] {
        if !bytes.is_empty() {
            files.insert(key, Entry::write(bytes));
        }
    }
    let mut old = found.blobs;
    old.push(ARTI_DIR_DB.to_owned());
    old.push(ARTI_DIR_LOCK.to_owned());
    Some(old)
}

fn state<D: Disk + ?Sized>(disk: &mut D, files: &mut BTreeMap<Key, Entry>) {
    let guards = read(disk, Area::State, ARTI_GUARDS);
    if let Some(bytes) = guards.and_then(|json| upgrade::guards(&json).ok()) {
        files.insert(Key::Guards, Entry::write(bytes));
    }
    let timeouts = read(disk, Area::State, ARTI_TIMEOUTS);
    if let Some(bytes) = timeouts.and_then(|json| upgrade::build_times(&json).ok()) {
        files.insert(Key::Cbt, Entry::write(bytes));
    }
}

pub(crate) fn check<D: Disk + ?Sized>(disk: &mut D, armed: Option<&'static str>) -> Upgrade {
    let ours = disk.exists(Area::State, Key::Guards.file_name());
    if ours.unwrap_or(true) && !sim_canary!(armed, "upgrade-every-start") {
        return Upgrade::Settled;
    }
    let mut files = BTreeMap::new();
    if !sim_canary!(armed, "upgrade-skips-guards") {
        state(disk, &mut files);
    }
    let old_cache = if sim_canary!(armed, "upgrade-skips-cache") {
        None
    } else {
        cache(disk, &mut files)
    };
    let unreadable = old_cache.is_none() && disk.exists(Area::Cache, ARTI_DIR_DB).unwrap_or(false);
    if unreadable && sim_canary!(armed, "upgrade-bad-file-fails") {
        files.insert(Key::Consensus, Entry::write(Vec::new()));
    }
    if files.is_empty() {
        return Upgrade::Settled;
    }
    Upgrade::Pending(Import {
        files,
        old_cache: old_cache.unwrap_or_default(),
    })
}

impl Import {
    pub(crate) fn serve(
        &mut self,
        key: Key,
        armed: Option<&'static str>,
    ) -> Option<Result<Option<Vec<u8>>, DiskError>> {
        let entry = self.files.get_mut(&key)?;
        entry.served = true;
        let bytes = match entry.persist {
            Persist::Write => entry.bytes.clone()?,
            Persist::Rename(_) => entry.bytes.take()?,
            Persist::Done => return None,
        };
        if bytes.is_empty() && sim_canary!(armed, "upgrade-bad-file-fails") {
            return Some(Err(DiskError::Io(ErrorKind::InvalidData)));
        }
        Some(Ok(Some(bytes)))
    }

    pub(crate) fn superseded(&mut self, key: Key) {
        self.files.remove(&key);
    }

    pub(crate) fn take_early(&mut self) -> Option<Vec<u8>> {
        let others_served = self
            .files
            .iter()
            .all(|(key, entry)| *key == Key::Microdescs || entry.served);
        let entry = self.files.get_mut(&Key::Microdescs)?;
        if !others_served || entry.served || !matches!(entry.persist, Persist::Write) {
            return None;
        }
        entry.persist = Persist::Done;
        entry.bytes.take()
    }

    pub(crate) fn all_served(&self) -> bool {
        self.files.values().all(|entry| entry.served)
    }

    pub(crate) fn persist(
        self,
        mut run: impl FnMut(Step<'_>) -> Result<(), DiskError>,
    ) -> Option<Vec<String>> {
        let mut files = self.files;
        for key in PERSIST_ORDER {
            let Some(entry) = files.remove(&key) else {
                continue;
            };
            let step = match (&entry.persist, &entry.bytes) {
                (Persist::Rename(from), _) => Step::Rename(from, key),
                (Persist::Write, Some(bytes)) if !bytes.is_empty() => Step::Write(key, bytes),
                (Persist::Write | Persist::Done, _) => continue,
            };
            run(step).ok()?;
        }
        Some(self.old_cache)
    }
}
