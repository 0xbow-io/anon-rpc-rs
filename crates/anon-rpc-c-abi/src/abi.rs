//! The exported functions. Each runs inside a panic boundary, so a panic
//! returns `ANON_RPC_STATUS_INTERNAL_ERROR` instead of unwinding into the
//! caller.

use std::{
    panic::{AssertUnwindSafe, catch_unwind},
    ptr, slice,
    sync::Arc,
};

use anon_rpc::{AnonRpcWorker, Body, ErrorCode, HttpRpcProvider, RpcProvider as _, WorkerPool};
use anon_rpc_wire::{Starter, WorkerStart};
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
/// handle. A redirect that would resend it fails with `unsupported`.
pub const ANON_RPC_BODY_STREAM: u32 = 2;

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

/// Write `value` through `out`, which must not be null.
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

/// The version of this ABI: `ANON_RPC_ABI_VERSION` for the header the
/// caller compiled against. Safe from any thread.
#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_abi_version() -> u32 {
    ANON_RPC_ABI_VERSION
}

/// Start a worker over a native Tor client and begin bootstrapping in the
/// background. Returns at once.
///
/// `config` is `config_len` bytes of JSON, `{"state_dir": ..., "cache_dir":
/// ..., "data_root": ..., "cache_root": ...}`, every field optional. A
/// directory left out is `anon-rpc`'s under the app's data or cache root,
/// or under the platform's directory without one. On success `*out_worker` receives a worker
/// handle, which the caller frees with `anon_rpc_worker_free`. Safe from
/// any thread.
///
/// # Safety
///
/// `config` is null or valid for reads of `config_len` bytes; `out_worker`
/// is valid for writes; `out_error` is null or valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_worker_tor(
    config: *const u8,
    config_len: usize,
    out_worker: *mut u64,
    out_error: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_error, || {
            let config = json::tor_config(input(config, config_len)?)?;
            require(out_worker)?;
            let worker = {
                let _runtime = RUNTIME.enter();
                AnonRpcWorker::tor(config)
            };
            output(out_worker, handles::insert(Object::Worker(worker)))
        })
    }
}

/// Start a worker from its specifier contract and return at once. The
/// worker reads the contract's `workerHash()` and `workerResolvers()`
/// through an RPC provider the caller fulfils, fetches the bundle with that
/// hash, and runs it in a sandbox.
///
/// `init` is `init_len` bytes of JSON: `{"address": "0x...", "config":
/// ..., "specifier_chain_id": 1, "expected_worker_hash": "0x...", "storage_dir":
/// ..., "data_root": ..., "allow_private_networks": false}`, where only
/// `address` is required, and storage left out is `anon-rpc`'s under
/// `data_root`, or under the platform's data directory without one.
/// With `specifier_chain_id`, the worker first asks the provider for
/// `eth_chainId` and fails with `protocol-error` on any other chain. With
/// `expected_worker_hash` (`0x` and 64 hex digits), it fails with
/// `protocol-error`, before fetching any bundle, when the specifier pins
/// another hash. An absent `config` delivers
/// `undefined`. A config value is a plain value (the specification's §9.4)
/// as JSON: strings, numbers, booleans, `null` and arrays stand for
/// themselves, and objects are tags: `{"undefined": true}`, `{"number":
/// "NaN"}` (or `"Infinity"`, `"-Infinity"`, `"-0"`), `{"bytes": base64}`
/// for a `Uint8Array`, `{"arrayBuffer": base64}` for an `ArrayBuffer`, and
/// `{"map": [[key, value], ...]}` for a plain object.
///
/// On success `*out_worker` receives a worker handle, freed with
/// `anon_rpc_worker_free`, and `*out_provider` a provider handle, freed with
/// `anon_rpc_provider_free`. The caller serves the provider by waiting for
/// each request with `anon_rpc_provider_next` and answering it with
/// `anon_rpc_provider_respond`. Safe from any thread.
///
/// # Safety
///
/// `init` is null or valid for reads of `init_len` bytes; `out_worker` and
/// `out_provider` are valid for writes; `out_error` is null or valid for
/// writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_worker_new(
    init: *const u8,
    init_len: usize,
    out_worker: *mut u64,
    out_provider: *mut u64,
    out_error: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_error, || {
            let (provider, bridge) = provider::provider();
            let init = json::worker_init(input(init, init_len)?, bridge)?;
            require(out_worker)?;
            require(out_provider)?;
            let worker = {
                let _runtime = RUNTIME.enter();
                AnonRpcWorker::new(init)
            };
            out_provider.write(handles::insert(Object::Provider(provider)));
            output(out_worker, handles::insert(Object::Worker(worker)))
        })
    }
}

/// Start a worker from `bundle_len` bytes of bundle at `bundle`, whose
/// keccak256 hash is its identity, and return at once.
///
/// `init` is `init_len` bytes of JSON: `{"config": ..., "storage_dir": ...,
/// "data_root": ..., "allow_private_networks": false}`, as for `anon_rpc_worker_new` and with
/// every field optional. On success `*out_worker` receives a worker handle,
/// freed with `anon_rpc_worker_free`. Safe from any thread.
///
/// # Safety
///
/// `bundle` is null or valid for reads of `bundle_len` bytes; `init`
/// likewise for `init_len`; `out_worker` is valid for writes; `out_error`
/// is null or valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_worker_from_bundle(
    bundle: *const u8,
    bundle_len: usize,
    init: *const u8,
    init_len: usize,
    out_worker: *mut u64,
    out_error: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_error, || {
            let init = json::bundle_init(input(init, init_len)?)?;
            let bundle = input(bundle, bundle_len)?.to_vec();
            require(out_worker)?;
            let worker = {
                let _runtime = RUNTIME.enter();
                AnonRpcWorker::from_bundle(bundle, init)
            };
            output(out_worker, handles::insert(Object::Worker(worker)))
        })
    }
}

/// The starter `start` describes, and for a specifier start the provider
/// that every worker it starts reads through.
fn starter(start: WorkerStart, bundle: &[u8]) -> Result<(Starter, Option<Arc<Provider>>), Failure> {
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

/// Start a replacing worker (§5.1 of the anon-rpc specification) and return
/// at once. It starts a worker at the first call and starts a new one when
/// the worker's route stops carrying calls.
///
/// `init` is `init_len` bytes of JSON: `{"start": ..., "call_timeout_ms":
/// 90000, "ready_timeout_ms": 180000}`, where only `start` is required.
/// `start` names exactly one way to start each worker: `{"tor": {...}}`
/// takes what `anon_rpc_worker_tor` takes, `{"specifier": {...}}` what
/// `anon_rpc_worker_new` takes, and `{"bundle": {...}}` what
/// `anon_rpc_worker_from_bundle` takes, with the `bundle_len` bytes at
/// `bundle`, which must be empty for any other start.
///
/// On success `*out_worker` receives a worker handle, freed with
/// `anon_rpc_worker_free`, whose `anon_rpc_worker_accept_log` fails with
/// `unsupported`. For a specifier start `*out_provider` receives a provider
/// handle, freed with `anon_rpc_provider_free`, that every worker started
/// reads its specifier through; otherwise it receives 0. Safe from any
/// thread.
///
/// # Safety
///
/// `bundle` is null or valid for reads of `bundle_len` bytes; `init`
/// likewise for `init_len`; `out_worker` and `out_provider` are valid for
/// writes; `out_error` is null or valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_worker_replacing(
    bundle: *const u8,
    bundle_len: usize,
    init: *const u8,
    init_len: usize,
    out_worker: *mut u64,
    out_provider: *mut u64,
    out_error: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_error, || {
            let init = json::replacing_init(input(init, init_len)?)?;
            let options = init.options().map_err(AbiError::from)?;
            let (start, provider) = starter(init.start, input(bundle, bundle_len)?)?;
            require(out_worker)?;
            require(out_provider)?;
            let worker = {
                let _runtime = RUNTIME.enter();
                AnonRpcWorker::replacing(move || start(), options)
            };
            out_provider.write(provider.map_or(0, |p| handles::insert(Object::Provider(p))));
            output(out_worker, handles::insert(Object::Worker(worker)))
        })
    }
}

/// Create a worker pool (§5.2 of the anon-rpc specification): replacing
/// workers for isolation groups under one budget of live workers.
///
/// `init` is `init_len` bytes of JSON: `{"start": ..., "max_workers": 4,
/// "spare": 1, "idle_close_ms": 120000, "call_timeout_ms": 90000,
/// "ready_timeout_ms": 180000}`, where `start` and `max_workers` are
/// required; `start` and `bundle` are as for `anon_rpc_worker_replacing`.
/// Fails with `unsupported` when `max_workers` is 0 or `spare` exceeds it.
///
/// On success `*out_pool` receives a pool handle, freed with
/// `anon_rpc_pool_free`, and `*out_provider` a provider handle or 0, as for
/// `anon_rpc_worker_replacing`. Safe from any thread.
///
/// # Safety
///
/// `bundle` is null or valid for reads of `bundle_len` bytes; `init`
/// likewise for `init_len`; `out_pool` and `out_provider` are valid for
/// writes; `out_error` is null or valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_pool_new(
    bundle: *const u8,
    bundle_len: usize,
    init: *const u8,
    init_len: usize,
    out_pool: *mut u64,
    out_provider: *mut u64,
    out_error: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_error, || {
            let init = json::pool_init(input(init, init_len)?)?;
            let options = init.options().map_err(AbiError::from)?;
            let (start, provider) = starter(init.start, input(bundle, bundle_len)?)?;
            require(out_pool)?;
            require(out_provider)?;
            let pool = {
                let _runtime = RUNTIME.enter();
                WorkerPool::new(move || start(), options).map_err(AbiError::from)?
            };
            out_provider.write(provider.map_or(0, |p| handles::insert(Object::Provider(p))));
            output(out_pool, handles::insert(Object::Pool(pool)))
        })
    }
}

/// Return the pool's isolation group named by `group`, `group_len` bytes of
/// JSON: `{"key": ..., "idle_close_ms": 60000}`, where `idle_close_ms`
/// replaces the pool's for a group this call makes. On success
/// `*out_worker` receives a worker handle, freed with
/// `anon_rpc_worker_free`. Every handle for one key names one group until
/// it closes; `anon_rpc_worker_close` closes it and frees its place, and
/// freeing a handle leaves it open. Fails with `closed` once the pool is
/// closed. Safe from any thread.
///
/// # Safety
///
/// `group` is null or valid for reads of `group_len` bytes; `out_worker`
/// is valid for writes; `out_error` is null or valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_pool_group(
    pool: u64,
    group: *const u8,
    group_len: usize,
    out_worker: *mut u64,
    out_error: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_error, || {
            let pool = handles::get(pool, handles::pool)?;
            let group = json::pool_group(input(group, group_len)?)?;
            require(out_worker)?;
            let worker = match group.idle_close().map_err(AbiError::from)? {
                Some(idle_close) => pool.group_with_idle_close(&group.key, idle_close),
                None => pool.group(&group.key),
            }
            .map_err(AbiError::from)?;
            output(out_worker, handles::insert(Object::Group(worker)))
        })
    }
}

/// Close every group and spare of the pool. Calls waiting for a place and
/// later calls on its groups fail with `closed`. Closing twice has no
/// further effect. Safe from any thread.
#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_pool_close(pool: u64) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            handles::get(pool, handles::pool)?.close();
            Ok(())
        })
    }
}

/// Free the pool handle, which closes the pool. Safe from any thread.
#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_pool_free(pool: u64) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            handles::remove(pool, handles::pool)?;
            Ok(())
        })
    }
}

/// Start waiting for the worker's next RPC request. `*out_operation`
/// receives an operation handle whose result is `{"id": 1, "method": ...,
/// "params": ...}`; the caller frees it with `anon_rpc_operation_free`. The
/// operation fails with `closed` once the worker no longer reads through
/// the provider: after it has its bundle, or once it closes. Safe from any
/// thread.
///
/// # Safety
///
/// `out_operation` is valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_provider_next(
    provider: u64,
    out_operation: *mut u64,
) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            let provider = handles::get(provider, handles::provider)?;
            require(out_operation)?;
            let operation = Operation::start(async move { provider.next().await });
            start(operation, out_operation)
        })
    }
}

/// Answer request `id` with `response_len` bytes of JSON at `response`:
/// `{"result": ...}`, the JSON-RPC result, or `{"error": message}`, which
/// fails the worker's read with `network-error`. A response that is neither
/// fails the read with `network-error` too, and the call with
/// `unsupported`. Answering a request the worker has stopped waiting for
/// succeeds; answering an id never issued, or twice, fails with
/// `unsupported`. Safe from any thread.
///
/// # Safety
///
/// `response` is null or valid for reads of `response_len` bytes;
/// `out_error` is null or valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_provider_respond(
    provider: u64,
    id: u64,
    response: *const u8,
    response_len: usize,
    out_error: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_error, || {
            let provider = handles::get(provider, handles::provider)?;
            match json::provider_response(input(response, response_len)?) {
                Ok(response) => provider.respond(id, response)?,
                // The read must not wait for an answer that will never parse.
                Err(error) => {
                    provider.respond(id, Err(invalid_provider_response()))?;
                    return Err(error.into());
                }
            }
            Ok(())
        })
    }
}

fn invalid_provider_response() -> anon_rpc::Error {
    anon_rpc::Error::provider("invalid provider response")
}

/// Free the provider handle. Requests outstanding and later fail with
/// `network-error`, which fails a worker still reading its specifier, and
/// waits for the next request fail with `closed`. Safe from any thread.
#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_provider_free(provider: u64) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            handles::remove(provider, handles::provider)?.free();
            Ok(())
        })
    }
}

/// Create an RPC provider that posts JSON-RPC requests over the plain
/// network, not anonymized. `init` is `init_len` bytes of JSON, `{"url":
/// ...}`. On success `*out_provider` receives an HTTP provider handle,
/// freed with `anon_rpc_http_provider_free`. Safe from any thread.
///
/// # Safety
///
/// `init` is null or valid for reads of `init_len` bytes; `out_provider`
/// is valid for writes; `out_error` is null or valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_http_provider_new(
    init: *const u8,
    init_len: usize,
    out_provider: *mut u64,
    out_error: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_error, || {
            let url = json::http_provider_url(input(init, init_len)?)?;
            require(out_provider)?;
            let provider = Arc::new(HttpRpcProvider::new(url));
            output(
                out_provider,
                handles::insert(Object::HttpProvider(provider)),
            )
        })
    }
}

/// Start one JSON-RPC request. `call` is `call_len` bytes of JSON,
/// `{"method": ..., "params": ...}`. `*out_operation` receives an operation
/// handle whose result is the JSON-RPC result; the caller frees it with
/// `anon_rpc_operation_free`. A JSON-RPC error, an HTTP error status or an
/// unreachable endpoint fails the operation with `network-error`. Safe from
/// any thread.
///
/// # Safety
///
/// `call` is null or valid for reads of `call_len` bytes; `out_operation`
/// is valid for writes; `out_error` is null or valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_http_provider_request(
    provider: u64,
    call: *const u8,
    call_len: usize,
    out_operation: *mut u64,
    out_error: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_error, || {
            let provider = handles::get(provider, handles::http_provider)?;
            let call = json::rpc_call(input(call, call_len)?)?;
            require(out_operation)?;
            let operation = Operation::start(async move {
                let result = provider.request(&call.method, call.params).await?;
                Ok(Done::RpcResult(result))
            });
            start(operation, out_operation)
        })
    }
}

/// Free the HTTP provider handle. Requests in flight keep their own
/// operations. Safe from any thread.
#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_http_provider_free(provider: u64) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            handles::remove(provider, handles::http_provider)?;
            Ok(())
        })
    }
}

/// Start waiting for the worker to be ready. `*out_operation` receives an
/// operation handle whose result is `null`; the caller frees it with
/// `anon_rpc_operation_free`. Safe from any thread.
///
/// # Safety
///
/// `out_operation` is valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_worker_ready(
    worker: u64,
    out_operation: *mut u64,
) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            let worker = handles::get(worker, handles::worker)?;
            require(out_operation)?;
            let operation = Operation::start(async move {
                worker.ready().await?;
                Ok(Done::Ready)
            });
            start(operation, out_operation)
        })
    }
}

/// Start taking the worker's next log entry. `*out_operation` receives an
/// operation handle whose result is `{"level": ..., "args": [...]}`; the
/// caller frees it with `anon_rpc_operation_free`. An argument's strings,
/// numbers, booleans, `null` and arrays stand for themselves, and its
/// objects are tags: `{"undefined": true}`, `{"number": "NaN"}` (or
/// `"Infinity"`, `"-Infinity"`), `{"bytes": base64}` and `{"object":
/// [[key, value], ...]}`. Arguments and messages from an embedded worker
/// are its own, and may contain request content. Cancelling the operation
/// before it finishes consumes no entry. After the worker closes, retained
/// entries are still delivered, then the operation fails with `closed`.
/// Safe from any thread.
///
/// # Safety
///
/// `out_operation` is valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_worker_accept_log(
    worker: u64,
    out_operation: *mut u64,
) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            let worker = handles::get(worker, handles::worker)?;
            require(out_operation)?;
            let operation = Operation::start(async move {
                let entry = worker.accept_log().await?;
                Ok(Done::Log(entry))
            });
            start(operation, out_operation)
        })
    }
}

/// Start a fetch. `head` is `head_len` bytes of JSON: `{"method": "GET",
/// "url": ..., "headers": [[name, value], ...], "redirect": "follow",
/// "fields": {"map": [[name, value], ...]}}`, where only `url` is required
/// and `redirect` is `follow`, `manual` or `error`. `fields` are the
/// forwarded entries of the specification's §9.1, each value written as a
/// worker config value is; a name §9.1 models fails the call with
/// `unsupported`. A Tor worker reads `anonOptions.isolationKey` (§9.3), a
/// string of 1 to 256 bytes, and calls with different keys share no circuit,
/// connection or TLS session.
///
/// `body_kind` is one of the `ANON_RPC_BODY_*` constants. For
/// `ANON_RPC_BODY_BYTES` the library copies `body_len` bytes from `body`.
/// For `ANON_RPC_BODY_STREAM`, `*out_request_body` receives a request body
/// handle that the caller writes, finishes and frees; otherwise it receives
/// 0 and may be null.
///
/// `*out_operation` receives an operation handle whose result is the
/// response head, `{"status": 200, "headers": [[name, value], ...], "url":
/// ..., "body": <body handle>}`, once the headers arrive. The caller frees
/// the operation with `anon_rpc_operation_free`, which cancels it if it has
/// not finished, and owns the body handle, which outlives the operation.
/// Safe from any thread.
///
/// # Safety
///
/// `head` is null or valid for reads of `head_len` bytes; `body` likewise
/// for `body_len`; `out_operation` is valid for writes;
/// `out_request_body` is valid for writes when `body_kind` is
/// `ANON_RPC_BODY_STREAM` and otherwise null or valid; `out_error` is null
/// or valid for writes.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn anon_rpc_worker_fetch(
    worker: u64,
    head: *const u8,
    head_len: usize,
    body_kind: u32,
    body: *const u8,
    body_len: usize,
    out_operation: *mut u64,
    out_request_body: *mut u64,
    out_error: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_error, || {
            put(out_request_body, 0);
            let worker = handles::get(worker, handles::worker)?;
            let head = input(head, head_len)?;
            require(out_operation)?;
            let (request_body, writer) = match body_kind {
                ANON_RPC_BODY_NONE => (Body::empty(), None),
                ANON_RPC_BODY_BYTES => (Body::from(input(body, body_len)?.to_vec()), None),
                ANON_RPC_BODY_STREAM => {
                    require(out_request_body)?;
                    let (writer, body) = RequestBody::new();
                    (body, Some(Arc::new(writer)))
                }
                _ => return Err(AbiError::unsupported("unknown request body kind").into()),
            };
            let request = json::request(head, request_body)?;
            let operation = Operation::start(async move {
                let response = worker.fetch(request).await?;
                Ok(Done::Response(response))
            });
            if let Some(writer) = writer {
                writer.attach(operation.clone());
                out_request_body.write(handles::insert(Object::RequestBody(writer)));
            }
            start(operation, out_operation)
        })
    }
}

/// Start a fetch whose request and response cross whole, for a host that
/// cannot stream them, such as the React Native module. `request` is
/// `request_len` bytes of JSON: `{"head": <head>, "body": base64}`, where
/// `head` is the head `anon_rpc_worker_fetch` takes and `body` may be absent.
/// A body that is not base64 fails with `unsupported`.
///
/// `*out_operation` receives an operation handle whose result is the whole
/// response, `{"status": 200, "headers": [[name, value], ...], "url": ...,
/// "body": base64}`, once its body has arrived. The caller frees the
/// operation with `anon_rpc_operation_free`, which cancels it if it has not
/// finished. Safe from any thread.
///
/// # Safety
///
/// `request` is null or valid for reads of `request_len` bytes;
/// `out_operation` is valid for writes; `out_error` is null or valid for
/// writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_worker_fetch_buffered(
    worker: u64,
    request: *const u8,
    request_len: usize,
    out_operation: *mut u64,
    out_error: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_error, || {
            let worker = handles::get(worker, handles::worker)?;
            let request = json::buffered_request(input(request, request_len)?)?;
            require(out_operation)?;
            let operation = Operation::start(async move {
                let (parts, body) = worker.fetch(request).await?.into_parts();
                let body = body.collect().await?.to_bytes();
                Ok(Done::Buffered(parts, body))
            });
            start(operation, out_operation)
        })
    }
}

/// Close the worker: no new fetches are admitted, and in-flight operations
/// and unread bodies fail with `closed`. The handle stays valid, so that
/// retained log entries can still be taken, until `anon_rpc_worker_free`.
/// Closing twice has no further effect. Safe from any thread.
#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_worker_close(worker: u64) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            handles::get(worker, handles::worker)?.close();
            Ok(())
        })
    }
}

/// Close the worker and free its handle. Operations and bodies keep their
/// own handles, and fail with `closed`. Freeing the handle of a pool's
/// group leaves the group open, for the pool's other handles to it; only
/// `anon_rpc_worker_close` or closing the pool closes it. Safe from any
/// thread.
#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_worker_free(worker: u64) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            let (worker, group) = handles::remove(worker, handles::worker_or_group)?;
            if !group {
                worker.close();
            }
            Ok(())
        })
    }
}

/// Block until the operation finishes, then return its JSON result in
/// `*out_json` on success, or the error JSON `{"code": ..., "message":
/// ...}` with a §12 status on failure. The error JSON of a worker's own
/// failure also carries the code it failed with as `"worker_code"`. Waiting again returns the same
/// result. The caller frees the buffer with `anon_rpc_buffer_free`.
///
/// Blocks the calling thread, which must not be running an asynchronous
/// runtime's tasks. Any number of threads may wait at once.
///
/// # Safety
///
/// `out_json` is null or valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_operation_wait(
    operation: u64,
    out_json: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_json, || {
            let result = handles::get(operation, handles::operation)?.wait()?;
            put(out_json, AnonRpcBuffer::new(result));
            Ok(())
        })
    }
}

/// Cancel the operation unless it has finished: a blocked or later wait
/// fails with `cancelled`, and a fetch's transfer ends. Safe from any
/// thread.
#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_operation_cancel(operation: u64) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            handles::get(operation, handles::operation)?.cancel();
            Ok(())
        })
    }
}

/// Free the operation handle, cancelling the operation unless it has
/// finished. A response body handle already returned stays valid. Safe from
/// any thread.
#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_operation_free(operation: u64) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            handles::remove(operation, handles::operation)?.cancel();
            Ok(())
        })
    }
}

/// Block until response bytes arrive, then copy up to `capacity` of them to
/// `buffer` and store their count in `*out_len`. A count of 0 marks the end
/// of the body. A failed transfer returns its §12 status and error JSON in
/// `*out_error`, and so does every later read.
///
/// Blocks the calling thread, which must not be running an asynchronous
/// runtime's tasks. Concurrent reads of one body take turns.
///
/// # Safety
///
/// `buffer` is valid for writes of `capacity` bytes, which must be at least
/// 1; `out_len` is valid for writes; `out_error` is null or valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_body_read(
    body: u64,
    buffer: *mut u8,
    capacity: usize,
    out_len: *mut usize,
    out_error: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_error, || {
            put(out_len, 0);
            let body = handles::get(body, handles::body)?;
            require(out_len)?;
            if buffer.is_null() || capacity == 0 {
                return Err(
                    AbiError::unsupported("a read needs a buffer of at least one byte").into(),
                );
            }
            let n = body.read(buffer, capacity)?;
            out_len.write(n);
            Ok(())
        })
    }
}

/// Cancel the body's transfer: a blocked or later read fails with
/// `cancelled`. Safe from any thread.
#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_body_cancel(body: u64) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            handles::get(body, handles::body)?.cancel();
            Ok(())
        })
    }
}

/// Free the body handle, cancelling a transfer that has not ended. Safe
/// from any thread.
#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_body_free(body: u64) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            handles::remove(body, handles::body)?.cancel();
            Ok(())
        })
    }
}

/// Block until the request takes `len` bytes from `data`. The bytes are
/// copied. Fails once the fetch has ended, with the fetch's error or
/// `cancelled`, and with `unsupported` after
/// `anon_rpc_request_body_finish`.
///
/// Blocks the calling thread, which must not be running an asynchronous
/// runtime's tasks. Write from one thread at a time.
///
/// # Safety
///
/// `data` is null or valid for reads of `len` bytes; `out_error` is null or
/// valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_request_body_write(
    request_body: u64,
    data: *const u8,
    len: usize,
    out_error: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_error, || {
            let writer = handles::get(request_body, handles::request_body)?;
            writer.write(input(data, len)?)?;
            Ok(())
        })
    }
}

/// End the request body. Safe from any thread.
#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_request_body_finish(request_body: u64) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            handles::get(request_body, handles::request_body)?.finish();
            Ok(())
        })
    }
}

/// Free the request body handle. A body not yet finished ends in an error,
/// which fails its fetch. Safe from any thread.
#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_request_body_free(request_body: u64) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            handles::remove(request_body, handles::request_body)?.abandon();
            Ok(())
        })
    }
}

/// Free a buffer the library returned. An empty buffer is ignored. Safe
/// from any thread.
///
/// # Safety
///
/// `buffer` came from this library and has not been freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_buffer_free(buffer: AnonRpcBuffer) {
    if buffer.ptr.is_null() {
        return;
    }
    // SAFETY: the caller's contract; `AnonRpcBuffer::new` leaked a boxed
    // slice of exactly `len` bytes.
    let bytes = unsafe { Box::from_raw(ptr::slice_from_raw_parts_mut(buffer.ptr, buffer.len)) };
    let _ = catch_unwind(AssertUnwindSafe(|| drop(bytes)));
}
