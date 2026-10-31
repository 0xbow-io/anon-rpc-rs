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
    #[cfg(target_os = "ios")]
    exclude_from_backup();
    tokio::runtime::Builder::new_multi_thread()
        .enable_all()
        .thread_name("anon-rpc")
        .build()
        .expect("start the anon-rpc Tokio runtime")
});

/// On iOS, creates the directory under the app's data directory where
/// anon-rpc keeps its files when a caller gives no data root, and excludes it
/// from iCloud and device backups: Tor state and worker storage belong to
/// the device.
#[cfg(target_os = "ios")]
fn exclude_from_backup() {
    use core_foundation_sys::{
        base::{CFIndex, CFRelease, kCFAllocatorDefault},
        number::kCFBooleanTrue,
        url::{
            CFURLCreateFromFileSystemRepresentation, CFURLSetResourcePropertyForKey,
            kCFURLIsExcludedFromBackupKey,
        },
    };

    let state = anon_rpc::paths::tor_state_dir(None);
    let Some(dir) = state.parent() else { return };
    if std::fs::create_dir_all(dir).is_err() {
        return;
    }
    let path = dir.as_os_str().as_encoded_bytes();
    let Ok(len) = CFIndex::try_from(path.len()) else {
        return;
    };
    // SAFETY: `path` is valid for `len` bytes, and the URL it makes is
    // released once its property is set.
    unsafe {
        let url =
            CFURLCreateFromFileSystemRepresentation(kCFAllocatorDefault, path.as_ptr(), len, 1);
        if url.is_null() {
            return;
        }
        CFURLSetResourcePropertyForKey(
            url,
            kCFURLIsExcludedFromBackupKey,
            kCFBooleanTrue.cast(),
            std::ptr::null_mut(),
        );
        CFRelease(url.cast());
    }
}
