use anon_rpc_tor::client::Key;

use super::upgrade::{self, Step, Upgrade};
use super::{Area, Disk, DiskError};
use crate::bounds::SAVED_NAMES_MAX;

const STATE_KEYS: [Key; 2] = [Key::Guards, Key::Cbt];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Lock {
    Unknown,
    Held,
    Elsewhere,
}

pub(crate) struct Keeper<D> {
    disk: D,
    lock: Lock,
    nonce: u64,
    upgrade: Upgrade,
    pub(crate) armed: Option<&'static str>,
}

impl<D: Disk + ?Sized> Keeper<Box<D>> {
    pub(crate) fn new(disk: Box<D>, nonce: u64) -> Keeper<Box<D>> {
        Keeper {
            disk,
            lock: Lock::Unknown,
            nonce,
            upgrade: Upgrade::Unchecked,
            armed: None,
        }
    }

    fn lock(&mut self) -> Result<Lock, DiskError> {
        if self.lock == Lock::Unknown {
            let locked = match self.disk.lock_state() {
                Err(_) if sim_canary!(self.armed, "lock-error-ignored") => Ok(true),
                locked => locked,
            };
            self.lock = if locked? { Lock::Held } else { Lock::Elsewhere };
        }
        Ok(self.lock)
    }

    #[cfg(feature = "sim")]
    pub(crate) fn held_store(&self) -> Option<poll_loop::BoxFuture<()>> {
        self.disk.held_store()
    }

    fn lock_for_state_write(&mut self) -> Result<Lock, DiskError> {
        if self.lock == Lock::Elsewhere && !sim_canary!(self.armed, "state-lock-never-retried") {
            self.lock = Lock::Unknown;
        }
        self.lock()
    }

    pub(crate) fn load(&mut self, key: Key) -> Result<Option<Vec<u8>>, DiskError> {
        let lock = self.lock()?;
        if matches!(self.upgrade, Upgrade::Unchecked) {
            self.upgrade = if lock == Lock::Held {
                upgrade::check(&mut *self.disk, self.armed)
            } else {
                Upgrade::Settled
            };
            let microdescs = match &mut self.upgrade {
                Upgrade::Pending(import) => import.take_microdescs(),
                Upgrade::Unchecked | Upgrade::Settled => None,
            };
            if let Some(bytes) = microdescs {
                let _ = self.write(Key::Microdescs, &bytes);
            }
        }
        if let Upgrade::Pending(import) = &mut self.upgrade
            && let Some(served) = import.serve(key, self.armed)
        {
            return served;
        }
        self.disk.read(Area::of(key), key.file_name())
    }

    pub(crate) fn settle(&mut self) {
        let ready = matches!(&self.upgrade, Upgrade::Pending(import) if import.all_served());
        if !ready {
            return;
        }
        let Upgrade::Pending(import) = std::mem::replace(&mut self.upgrade, Upgrade::Settled)
        else {
            return;
        };
        let persisted = import.persist(|step| match step {
            Step::Write(key, bytes) => self.write(key, bytes),
            Step::Rename(from, key) => self.disk.rename(Area::of(key), from, key.file_name()),
        });
        let Some(old_cache) = persisted else {
            return;
        };
        for name in &old_cache {
            let _ = self.disk.remove(Area::Cache, name);
        }
        if sim_canary!(self.armed, "upgrade-removes-state") {
            let _ = self
                .disk
                .remove(Area::State, anon_rpc_tor::upgrade::ARTI_GUARDS);
        }
    }

    pub(crate) fn store(&mut self, key: Key, bytes: &[u8]) -> Result<(), DiskError> {
        if let Upgrade::Pending(import) = &mut self.upgrade {
            import.superseded(key);
        }
        let written = self.write(key, bytes);
        self.settle();
        written
    }

    pub(crate) fn append(
        &mut self,
        key: Key,
        offset_bytes: u64,
        bytes: &[u8],
    ) -> Result<(), DiskError> {
        let area = Area::of(key);
        if area == Area::State || self.lock()? == Lock::Elsewhere {
            return Err(DiskError::Permission);
        }
        let offset_bytes = if sim_canary!(self.armed, "append-at-start") {
            0
        } else {
            offset_bytes
        };
        let appended = self.disk.append(area, key.file_name(), offset_bytes, bytes);
        self.settle();
        appended
    }

    fn write(&mut self, key: Key, bytes: &[u8]) -> Result<(), DiskError> {
        let area = Area::of(key);
        let lock = if area == Area::State {
            self.lock_for_state_write()?
        } else {
            self.lock()?
        };
        if lock == Lock::Elsewhere && area == Area::State {
            return Ok(());
        }
        let name = key.file_name();
        if sim_canary!(self.armed, "store-in-place") {
            self.disk.remove(area, name)?;
            return self.disk.write_new(area, name, bytes);
        }
        let staging = format!(".{name}.{:016x}.staged", self.nonce);
        if !sim_canary!(self.armed, "staging-name-reused") {
            self.nonce = self.nonce.wrapping_add(1);
        }
        let written = self
            .disk
            .write_new(area, &staging, bytes)
            .and_then(|()| self.disk.rename(area, &staging, name));
        if written.is_err() && !sim_canary!(self.armed, "staging-kept-on-failure") {
            let _ = self.disk.remove(area, &staging);
        }
        written
    }

    pub(crate) fn move_aside(&mut self) -> Option<Vec<String>> {
        if self.lock().ok()? != Lock::Held {
            return None;
        }
        let mut moves = Vec::new();
        for key in STATE_KEYS {
            let name = key.file_name();
            if !self.disk.exists(Area::State, name).ok()? {
                continue;
            }
            let saved = (0..SAVED_NAMES_MAX)
                .map(|n| format!("{name}.{n}"))
                .find(|saved| {
                    self.disk
                        .exists(Area::State, saved)
                        .is_ok_and(|taken| !taken)
                })?;
            if sim_canary!(self.armed, "recover-moves-nothing") {
                continue;
            }
            self.disk.rename(Area::State, name, &saved).ok()?;
            moves.push(format!(
                "moved Tor state {name} that could not be loaded to {saved}"
            ));
        }
        Some(moves)
    }
}
