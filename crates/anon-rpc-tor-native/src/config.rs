use std::path::{Path, PathBuf};

use anon_rpc_tor::client::Config as NetworkConfig;

use crate::failure::Failure;

const DIR: &str = "anon-rpc";
const STATE: &str = "tor-state";
const CACHE: &str = "tor-cache";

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

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Config {
    pub network: NetworkConfig,
    #[cfg(feature = "sim")]
    pub armed: Option<&'static str>,
    #[cfg(feature = "sim")]
    pub backlog_bytes_max: usize,
}

impl Config {
    pub fn tor_network() -> Config {
        Config::with_network(NetworkConfig::tor_network())
    }

    pub fn with_network(network: NetworkConfig) -> Config {
        Config {
            network,
            #[cfg(feature = "sim")]
            armed: None,
            #[cfg(feature = "sim")]
            backlog_bytes_max: crate::bounds::BACKLOG_BYTES_MAX,
        }
    }
}
