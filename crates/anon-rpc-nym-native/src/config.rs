use std::path::{Path, PathBuf};

use anon_rpc_nym::mix::Cover;

use crate::bounds::{CLIENTS_DESKTOP, CLIENTS_MAX, CLIENTS_PHONE};
use crate::failure::Failure;

const DIR: &str = "anon-rpc";
const STATE: &str = "nym-state";
const CACHE: &str = "nym-cache";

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
    pub cover: Cover,
    pub clients_max: usize,
}

impl Default for Config {
    fn default() -> Config {
        let phone = cfg!(any(target_os = "ios", target_os = "android"));
        Config {
            cover: Cover::Full,
            clients_max: if phone {
                CLIENTS_PHONE
            } else {
                CLIENTS_DESKTOP
            },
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
}
