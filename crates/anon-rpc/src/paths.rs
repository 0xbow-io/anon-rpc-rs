use std::path::{Path, PathBuf};

const DIR: &str = "anon-rpc";
pub fn tor_state_dir(data: Option<&Path>) -> PathBuf {
    under(data, platform_dirs::data_local_dir, "tor-state")
}
pub fn tor_cache_dir(cache: Option<&Path>) -> PathBuf {
    under(cache, platform_dirs::cache_dir, "tor-cache")
}

fn under(root: Option<&Path>, platform: fn() -> Option<PathBuf>, name: &str) -> PathBuf {
    root.map(Path::to_path_buf)
        .or_else(platform)
        .map_or_else(PathBuf::new, |root| root.join(DIR).join(name))
}
#[cfg(feature = "tor")]
pub(crate) fn check<'a>(dirs: impl IntoIterator<Item = &'a Path>) -> Result<(), crate::Error> {
    if dirs.into_iter().any(|dir| dir.as_os_str().is_empty()) {
        return Err(crate::Error::new(
            crate::ErrorCode::Unsupported,
            "the platform has no data or cache directory: pass the directories",
        ));
    }
    Ok(())
}
