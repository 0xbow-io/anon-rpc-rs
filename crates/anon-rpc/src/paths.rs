//! Where anon-rpc keeps its files on a device: one layout under an app's
//! data and cache directories, which every package names by those roots
//! alone.

use std::path::{Path, PathBuf};

/// The directory of anon-rpc's own files under a root.
const DIR: &str = "anon-rpc";

/// Tor's persistent state, such as the chosen guards, under a data root
/// `data`, or the platform's data directory when `None`.
pub fn tor_state_dir(data: Option<&Path>) -> PathBuf {
    under(data, dirs::data_dir, "tor-state")
}

/// Tor's directory cache, which can be downloaded again, under a cache root
/// `cache`, or the platform's cache directory when `None`.
pub fn tor_cache_dir(cache: Option<&Path>) -> PathBuf {
    under(cache, dirs::cache_dir, "tor-cache")
}

/// Embedded workers' storage under a data root `data`, or the platform's
/// data directory when `None`.
pub fn worker_storage_dir(data: Option<&Path>) -> PathBuf {
    under(data, dirs::data_dir, "worker-storage")
}

fn under(root: Option<&Path>, platform: fn() -> Option<PathBuf>, name: &str) -> PathBuf {
    let root = root.map_or_else(|| platform().unwrap_or_default(), Path::to_path_buf);
    root.join(DIR).join(name)
}
