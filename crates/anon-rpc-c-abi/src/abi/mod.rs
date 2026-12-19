//! The exported functions. Each runs inside a panic boundary, so a panic
//! returns `ANON_RPC_STATUS_INTERNAL_ERROR` instead of unwinding into the
//! caller.

use std::{
    panic::{AssertUnwindSafe, catch_unwind},
    ptr, slice,
    sync::Arc,
};

use anon_rpc::{
    AnonRpcWorker, Body, ErrorCode, HttpRpcProvider, ReplacingOptions, RpcProvider as _,
    WorkerPool, WorkerPoolOptions,
};
use anon_rpc_wire::{Starter, WorkerStart, host};
use http_body_util::BodyExt as _;

use crate::{
    RUNTIME,
    error::{AbiError, Failure, status},
    handles::{self, Object},
    json,
    operation::{Done, Operation, RequestBody},
    provider::{self, Provider},
};

/// The result of an export: `ANON_RPC_STATUS_OK`, a §12 error code, or
/// `ANON_RPC_STATUS_INVALID_HANDLE`.
pub type AnonRpcStatus = i32;

/// Success.
pub const ANON_RPC_STATUS_OK: AnonRpcStatus = 0;
/// §12 `cancelled`.
pub const ANON_RPC_STATUS_CANCELLED: AnonRpcStatus = 1;
/// §12 `closed`.
pub const ANON_RPC_STATUS_CLOSED: AnonRpcStatus = 2;
/// §12 `reset`.
pub const ANON_RPC_STATUS_RESET: AnonRpcStatus = 3;
/// §12 `timeout`.
pub const ANON_RPC_STATUS_TIMEOUT: AnonRpcStatus = 4;
/// §12 `network-error`.
pub const ANON_RPC_STATUS_NETWORK_ERROR: AnonRpcStatus = 5;
/// §12 `protocol-error`.
pub const ANON_RPC_STATUS_PROTOCOL_ERROR: AnonRpcStatus = 6;
/// §12 `unsupported`, which includes malformed input.
pub const ANON_RPC_STATUS_UNSUPPORTED: AnonRpcStatus = 7;
/// §12 `too-large`.
pub const ANON_RPC_STATUS_TOO_LARGE: AnonRpcStatus = 8;
/// §12 `queue-full`.
pub const ANON_RPC_STATUS_QUEUE_FULL: AnonRpcStatus = 9;
/// §12 `permission-denied`.
pub const ANON_RPC_STATUS_PERMISSION_DENIED: AnonRpcStatus = 10;
/// §12 `internal-error`, which includes a panic inside the library.
pub const ANON_RPC_STATUS_INTERNAL_ERROR: AnonRpcStatus = 11;
/// The handle is unknown, already freed, or of another kind. Not a §12
/// code: it reports a fault in the caller.
pub const ANON_RPC_STATUS_INVALID_HANDLE: AnonRpcStatus = 100;

/// The version of this ABI, which `anon_rpc_abi_version` returns.
pub const ANON_RPC_ABI_VERSION: u32 = 1;

/// A fetch without a request body.
pub const ANON_RPC_BODY_NONE: u32 = 0;
/// A fetch whose request body is the given bytes, which a redirect can resend.
pub const ANON_RPC_BODY_BYTES: u32 = 1;
/// A fetch whose request body the caller writes through a request body
/// handle. A redirect that needs to resend it fails with `unsupported`.
pub const ANON_RPC_BODY_STREAM: u32 = 2;

/// For `anon_rpc_init_check`, the JSON `anon_rpc_worker_tor` takes.
pub const ANON_RPC_INIT_TOR: u32 = 0;
/// For `anon_rpc_init_check`, the JSON `anon_rpc_worker_new` takes.
pub const ANON_RPC_INIT_SPECIFIER: u32 = 1;
/// For `anon_rpc_init_check`, the JSON `anon_rpc_worker_from_bundle` takes.
pub const ANON_RPC_INIT_BUNDLE: u32 = 2;
/// For `anon_rpc_init_check`, the JSON `anon_rpc_worker_replacing` takes.
pub const ANON_RPC_INIT_REPLACING: u32 = 3;
/// For `anon_rpc_init_check`, the JSON `anon_rpc_pool_new` takes.
pub const ANON_RPC_INIT_POOL: u32 = 4;

/// Bytes the library allocated. The caller owns them and frees them once
/// with `anon_rpc_buffer_free`. An empty buffer has a null `ptr`.
#[repr(C)]
pub struct AnonRpcBuffer {
    pub ptr: *mut u8,
    pub len: usize,
}

impl AnonRpcBuffer {
    const EMPTY: Self = Self {
        ptr: ptr::null_mut(),
        len: 0,
    };

    fn new(bytes: Vec<u8>) -> Self {
        if bytes.is_empty() {
            return Self::EMPTY;
        }
        let bytes = bytes.into_boxed_slice();
        let len = bytes.len();
        Self {
            ptr: Box::into_raw(bytes).cast(),
            len,
        }
    }
}

/// Run `body` inside the panic boundary. `out` receives the error JSON of a
/// failure, and is emptied first.
///
/// # Safety
///
/// `out` is null or valid for writes.
unsafe fn export(
    out: *mut AnonRpcBuffer,
    body: impl FnOnce() -> Result<(), Failure>,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe { put(out, AnonRpcBuffer::EMPTY) };
    let outcome = catch_unwind(AssertUnwindSafe(body)).unwrap_or_else(|_| {
        Err(AbiError::new(ErrorCode::InternalError, "an anon-rpc export panicked").into())
    });
    match outcome {
        Ok(()) => ANON_RPC_STATUS_OK,
        Err(Failure::InvalidHandle) => ANON_RPC_STATUS_INVALID_HANDLE,
        Err(Failure::Error(error)) => {
            // SAFETY: the caller's contract.
            unsafe { put(out, AnonRpcBuffer::new(error.json())) };
            status(error.code)
        }
    }
}

/// Write `value` through `out` unless it is null.
///
/// # Safety
///
/// `out` is null or valid for writes.
unsafe fn put<T>(out: *mut T, value: T) {
    if !out.is_null() {
        // SAFETY: the caller's contract.
        unsafe { out.write(value) };
    }
}

/// Write `value` through `out`, failing with `unsupported` when it is null.
///
/// # Safety
///
/// `out` is null or valid for writes.
unsafe fn output<T>(out: *mut T, value: T) -> Result<(), Failure> {
    if out.is_null() {
        return Err(AbiError::unsupported("a required output pointer is null").into());
    }
    // SAFETY: the caller's contract.
    unsafe { out.write(value) };
    Ok(())
}

/// The `len` bytes at `data`, which may be null when `len` is 0.
///
/// # Safety
///
/// `data` is null or valid for reads of `len` bytes for `'a`.
unsafe fn input<'a>(data: *const u8, len: usize) -> Result<&'a [u8], Failure> {
    if len == 0 {
        return Ok(&[]);
    }
    if data.is_null() {
        return Err(AbiError::unsupported("a null pointer with a nonzero length").into());
    }
    // SAFETY: the caller's contract.
    Ok(unsafe { slice::from_raw_parts(data, len) })
}

/// Register `operation` and write its handle through `out_operation`.
///
/// # Safety
///
/// `out_operation` is valid for writes.
unsafe fn start(operation: Arc<Operation>, out_operation: *mut u64) -> Result<(), Failure> {
    let handle = handles::insert(Object::Operation(operation));
    // SAFETY: the caller's contract.
    unsafe { out_operation.write(handle) };
    Ok(())
}

fn require<T>(out: *mut T) -> Result<(), Failure> {
    if out.is_null() {
        return Err(AbiError::unsupported("a required output pointer is null").into());
    }
    Ok(())
}

/// A replacing worker's options and starter from `init` JSON and the bytes
/// of a bundle start, and for a specifier start its provider.
fn replacing_init(
    init: &[u8],
    bundle: &[u8],
) -> Result<(ReplacingOptions, Starter, Option<Arc<Provider>>), Failure> {
    let init = json::replacing_init(init)?;
    let options = init.options().map_err(AbiError::from)?;
    let (start, provider) = starter(init.start, bundle)?;
    Ok((options, start, provider))
}

/// A pool's options and starter from `init` JSON and the bytes of a bundle
/// start, and for a specifier start its provider.
fn pool_init(
    init: &[u8],
    bundle: &[u8],
) -> Result<(WorkerPoolOptions, Starter, Option<Arc<Provider>>), Failure> {
    let init = json::pool_init(init)?;
    let options = init.options().map_err(AbiError::from)?;
    options.check().map_err(AbiError::from)?;
    let (start, provider) = starter(init.start, bundle)?;
    Ok((options, start, provider))
}

/// The starter `start` describes, and for a specifier start the provider
/// that every worker it starts reads through.
fn starter(start: WorkerStart, bundle: &[u8]) -> Result<(Starter, Option<Arc<Provider>>), Failure> {
    #[cfg(target_os = "ios")]
    for dir in start.data_dirs() {
        crate::exclude_from_backup(&dir)?;
    }
    let (provider, bridge) = if start.reads_specifier() {
        let (provider, bridge) = provider::provider();
        (Some(provider), Some(bridge))
    } else {
        (None, None)
    };
    let start = start
        .starter(bundle.to_vec(), bridge)
        .map_err(AbiError::from)?;
    Ok((start, provider))
}

/// The version of this ABI: `ANON_RPC_ABI_VERSION` for the header the
/// caller compiled against. Safe from any thread.
#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_abi_version() -> u32 {
    ANON_RPC_ABI_VERSION
}

// The export families, declared in the order the header lists them: cbindgen
// reads modules as they are declared, and blank lines keep rustfmt from
// sorting them.
mod workers;

mod pools;

mod checks;

mod providers;

mod calls;

mod io;

#[cfg(kani)]
mod proofs;

pub use calls::*;
pub use checks::*;
pub use io::*;
pub use pools::*;
pub use providers::*;
pub use workers::*;
