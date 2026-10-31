//! Where anon-rpc keeps its files on a device: one layout under an app's
//! data and cache directories, which every package derives from those roots
//! alone.
//!
//! Without a root from the caller or the platform, each directory is the
//! empty path, and a worker started on it fails with
//! [`ErrorCode::Unsupported`] before it touches the filesystem.

use std::path::{Path, PathBuf};

use crate::{Error, ErrorCode};

/// The directory of anon-rpc's files under a root.
const DIR: &str = "anon-rpc";

/// Tor's persistent state, such as the chosen guards, under a data root
/// `data`, or the platform's local data directory when `None`, as Arti's
/// default is.
pub fn tor_state_dir(data: Option<&Path>) -> PathBuf {
    under(data, dirs::data_local_dir, "tor-state")
}

/// Tor's directory cache, which can be downloaded again, under a cache root
/// `cache`, or the platform's cache directory when `None`.
pub fn tor_cache_dir(cache: Option<&Path>) -> PathBuf {
    under(cache, dirs::cache_dir, "tor-cache")
}

/// Embedded workers' storage under a data root `data`, or the platform's
/// local data directory when `None`.
pub fn worker_storage_dir(data: Option<&Path>) -> PathBuf {
    under(data, dirs::data_local_dir, "worker-storage")
}

fn under(root: Option<&Path>, platform: fn() -> Option<PathBuf>, name: &str) -> PathBuf {
    root.map(Path::to_path_buf)
        .or_else(platform)
        .map_or_else(PathBuf::new, |root| root.join(DIR).join(name))
}

/// The failure of a worker started on `dirs`, if one is the empty path: a
/// default neither the caller nor the platform could resolve.
pub(crate) fn check<'a>(dirs: impl IntoIterator<Item = &'a Path>) -> Result<(), Error> {
    if dirs.into_iter().any(|dir| dir.as_os_str().is_empty()) {
        return Err(Error::new(
            ErrorCode::Unsupported,
            "the platform has no data or cache directory: pass the directories",
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::path::{Path, PathBuf};

    #[test]
    fn a_default_without_a_root_is_the_empty_path() {
        assert_eq!(super::under(None, || None, "tor-state"), PathBuf::new());
        assert_eq!(
            super::under(Some(Path::new("root")), || None, "tor-state"),
            Path::new("root/anon-rpc/tor-state")
        );
    }
}
