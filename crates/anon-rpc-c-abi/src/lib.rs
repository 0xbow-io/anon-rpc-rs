#![cfg_attr(
    not(test),
    deny(
        clippy::expect_used,
        clippy::get_unwrap,
        clippy::indexing_slicing,
        clippy::panic,
        clippy::todo,
        clippy::unimplemented,
        clippy::unreachable,
        clippy::unwrap_used,
    )
)]

#[expect(
    unsafe_code,
    reason = "the C ABI exports read and write through caller-owned pointers"
)]
mod abi;
mod error;
mod handles;
mod json;
#[expect(
    unsafe_code,
    reason = "a response body is copied into a caller-owned buffer"
)]
mod operation;
mod provider;

#[cfg(test)]
#[expect(unsafe_code, reason = "the tests call the C ABI exports")]
mod tests;

pub use abi::*;
pub use anon_rpc_catalog::c_abi::{CAbiExport, CallShape, Ownership, c_abi_exports};

mod executor;

pub(crate) use executor::{block_on, spawn};

#[cfg(any(target_os = "ios", kani))]
#[expect(
    unsafe_code,
    reason = "Core Foundation marks the directory excluded from backup"
)]
mod backup;

#[cfg(target_os = "ios")]
fn exclude_from_backup(dir: &std::path::Path) -> Result<(), error::AbiError> {
    use std::os::unix::fs::DirBuilderExt as _;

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
    if !backup::exclude(dir.as_os_str().as_encoded_bytes()) {
        return Err(failed());
    }
    Ok(())
}
