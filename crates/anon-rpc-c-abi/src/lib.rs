//! The C ABI of `anon-rpc`: `AnonRpcWorker` and `WorkerPool` for Swift,
//! Kotlin and any other caller that can link a C library.
//!
//! The header `include/anon_rpc.h` is generated from this crate by
//! `cargo xtask generate`; [`c_abi_exports`] lists every export it declares.
//! Metadata crosses the boundary as JSON and bodies as bytes, and every
//! handle is an opaque `u64`. Nothing calls back into the caller: a caller
//! waits for an operation with a blocking call on a dedicated thread.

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

/// The runtime every worker and operation runs on, created on first use.
static RUNTIME: LazyLock<Runtime> = LazyLock::new(|| {
    tokio::runtime::Builder::new_multi_thread()
        .enable_all()
        .thread_name("anon-rpc")
        .build()
        .expect("start the anon-rpc Tokio runtime")
});

/// On iOS, creates `dir`, a Tor state or worker storage directory a worker
/// is about to use, and excludes it from iCloud and device backups: Tor
/// state and worker storage belong to the device. A directory it cannot
/// create or exclude fails the worker. The empty path, which a worker
/// refuses, is left alone.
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
