#![cfg_attr(not(test), deny(clippy::unwrap_used))]

mod abi;
mod error;
mod handles;
mod json;
mod operation;
mod provider;

#[cfg(test)]
mod tests;

pub use abi::*;
pub use anon_rpc_catalog::c_abi::{CAbiExport, CallShape, Ownership, c_abi_exports};

use std::sync::LazyLock;

use tokio::runtime::Runtime;

static RUNTIME: LazyLock<Runtime> = LazyLock::new(|| {
    tokio::runtime::Builder::new_multi_thread()
        .enable_all()
        .thread_name("anon-rpc")
        .build()
        .expect("start the anon-rpc Tokio runtime")
});

#[cfg(target_os = "ios")]
fn exclude_from_backup(dir: &std::path::Path) -> Result<(), error::AbiError> {
    use std::os::unix::fs::DirBuilderExt as _;

    use core_foundation_sys::{
        base::{CFIndex, CFRelease, kCFAllocatorDefault},
        number::kCFBooleanTrue,
        url::{
            CFURLCreateFromFileSystemRepresentation, CFURLSetResourcePropertyForKey,
            kCFURLIsExcludedFromBackupKey,
        },
    };

    if dir.as_os_str().is_empty() {
        return Ok(());
    }
    let failed = || {
        error::AbiError::new(
            anon_rpc::ErrorCode::PermissionDenied,
            format!("could not exclude {} from backup", dir.display()),
        )
    };
    std::fs::DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(dir)
        .map_err(|_| failed())?;
    let path = dir.as_os_str().as_encoded_bytes();
    let len = CFIndex::try_from(path.len()).map_err(|_| failed())?;
    // SAFETY: `path` is valid for `len` bytes, and the URL it makes is
    // released once its property is set.
    let excluded = unsafe {
        let url =
            CFURLCreateFromFileSystemRepresentation(kCFAllocatorDefault, path.as_ptr(), len, 1);
        if url.is_null() {
            return Err(failed());
        }
        let excluded = CFURLSetResourcePropertyForKey(
            url,
            kCFURLIsExcludedFromBackupKey,
            kCFBooleanTrue.cast(),
            std::ptr::null_mut(),
        );
        CFRelease(url.cast());
        excluded
    };
    if excluded == 0 {
        return Err(failed());
    }
    Ok(())
}
