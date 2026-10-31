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
