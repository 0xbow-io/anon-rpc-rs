use anon_rpc_tor::client::Key;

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
    pub(crate) armed: Option<&'static str>,
}

impl<D: Disk + ?Sized> Keeper<Box<D>> {
    pub(crate) fn new(disk: Box<D>, nonce: u64) -> Keeper<Box<D>> {
        Keeper {
            disk,
            lock: Lock::Unknown,
            nonce,
            armed: None,
        }
    }

    fn lock(&mut self) -> Result<Lock, DiskError> {
        if self.lock == Lock::Unknown {
            self.lock = if self.disk.lock_state()? {
                Lock::Held
            } else {
                Lock::Elsewhere
            };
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
        self.lock()?;
        self.disk.read(Area::of(key), key.file_name())
    }

    pub(crate) fn store(&mut self, key: Key, bytes: &[u8]) -> Result<(), DiskError> {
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
        self.nonce = self.nonce.wrapping_add(1);
        let written = self
            .disk
            .write_new(area, &staging, bytes)
            .and_then(|()| self.disk.rename(area, &staging, name));
        if written.is_err() {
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
            self.disk.rename(Area::State, name, &saved).ok()?;
            moves.push(format!(
                "moved Tor state {name} that could not be loaded to {saved}"
            ));
        }
        Some(moves)
    }
}
