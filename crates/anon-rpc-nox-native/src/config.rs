use std::path::{Path, PathBuf};

use crate::bounds::{CLIENT_WAIT_MS, CLIENTS_MAX};
use crate::failure::Failure;

const DIR: &str = "anon-rpc";
const STATE: &str = "nox-state";
const CACHE: &str = "nox-cache";

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Dirs {
    pub state_dir: PathBuf,
    pub cache_dir: PathBuf,
}

impl Dirs {
    pub fn platform() -> Result<Dirs, Failure> {
        match (platform_dirs::data_local_dir(), platform_dirs::cache_dir()) {
            (Some(data), Some(cache)) => Ok(Dirs::under(&data, &cache)),
            _ => Err(Failure::NoDirectory),
        }
    }

    pub fn under(data_root: &Path, cache_root: &Path) -> Dirs {
        Dirs {
            state_dir: data_root.join(DIR).join(STATE),
            cache_dir: cache_root.join(DIR).join(CACHE),
        }
    }

    pub(crate) fn check(&self) -> Result<(), Failure> {
        if self.state_dir.as_os_str().is_empty() || self.cache_dir.as_os_str().is_empty() {
            return Err(Failure::NoDirectory);
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Config {
    pub clients_max: usize,
    pub client_wait_ms: u64,
    pub only_exit: Option<[u8; 20]>,
}

impl Default for Config {
    fn default() -> Config {
        Config {
            clients_max: CLIENTS_MAX,
            client_wait_ms: CLIENT_WAIT_MS,
            only_exit: None,
        }
    }
}

impl Config {
    pub(crate) fn check(&self) -> Result<(), Failure> {
        if (1..=CLIENTS_MAX).contains(&self.clients_max) {
            Ok(())
        } else {
            Err(Failure::ClientsOutOfRange)
        }
    }

    pub(crate) fn clients(&self) -> usize {
        self.clients_max
    }
}
