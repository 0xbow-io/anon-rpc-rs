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

pub type AnonRpcStatus = i32;

pub const ANON_RPC_STATUS_OK: AnonRpcStatus = 0;
pub const ANON_RPC_STATUS_CANCELLED: AnonRpcStatus = 1;
pub const ANON_RPC_STATUS_CLOSED: AnonRpcStatus = 2;
pub const ANON_RPC_STATUS_RESET: AnonRpcStatus = 3;
pub const ANON_RPC_STATUS_TIMEOUT: AnonRpcStatus = 4;
pub const ANON_RPC_STATUS_NETWORK_ERROR: AnonRpcStatus = 5;
pub const ANON_RPC_STATUS_PROTOCOL_ERROR: AnonRpcStatus = 6;
pub const ANON_RPC_STATUS_UNSUPPORTED: AnonRpcStatus = 7;
pub const ANON_RPC_STATUS_TOO_LARGE: AnonRpcStatus = 8;
pub const ANON_RPC_STATUS_QUEUE_FULL: AnonRpcStatus = 9;
pub const ANON_RPC_STATUS_PERMISSION_DENIED: AnonRpcStatus = 10;
pub const ANON_RPC_STATUS_INTERNAL_ERROR: AnonRpcStatus = 11;
pub const ANON_RPC_STATUS_INVALID_HANDLE: AnonRpcStatus = 100;

pub const ANON_RPC_ABI_VERSION: u32 = 1;

pub const ANON_RPC_BODY_NONE: u32 = 0;
pub const ANON_RPC_BODY_BYTES: u32 = 1;
pub const ANON_RPC_BODY_STREAM: u32 = 2;

pub const ANON_RPC_INIT_TOR: u32 = 0;
pub const ANON_RPC_INIT_SPECIFIER: u32 = 1;
pub const ANON_RPC_INIT_BUNDLE: u32 = 2;
pub const ANON_RPC_INIT_REPLACING: u32 = 3;
pub const ANON_RPC_INIT_POOL: u32 = 4;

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

/// # Safety
///
/// `out` is null or valid for writes.
unsafe fn put<T>(out: *mut T, value: T) {
    if !out.is_null() {
        // SAFETY: the caller's contract.
        unsafe { out.write(value) };
    }
}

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

fn replacing_init(
    init: &[u8],
    bundle: &[u8],
) -> Result<(ReplacingOptions, Starter, Option<Arc<Provider>>), Failure> {
    let init = json::replacing_init(init)?;
    let options = init.options().map_err(AbiError::from)?;
    let (start, provider) = starter(init.start, bundle)?;
    Ok((options, start, provider))
}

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

#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_abi_version() -> u32 {
    ANON_RPC_ABI_VERSION
}

mod workers;

mod pools;

mod checks;

mod providers;

mod calls;

mod io;

pub use calls::*;
pub use checks::*;
pub use io::*;
pub use pools::*;
pub use providers::*;
pub use workers::*;
