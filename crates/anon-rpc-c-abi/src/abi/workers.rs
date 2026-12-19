//! Worker constructors: Tor and replacing workers, and the refused
//! specifier and bundle workers.

#[allow(clippy::wildcard_imports)]
use super::*;

/// Start a worker over a native Tor client and begin bootstrapping in the
/// background. Returns at once.
///
/// `config` is `config_len` bytes of JSON, `{"state_dir": ..., "cache_dir":
/// ..., "data_root": ..., "cache_root": ...}`, every field optional. A
/// directory left out defaults to one inside the `anon-rpc` directory
/// under the app's data or cache root, or under the platform's directory
/// without one. On success `*out_worker` receives a worker handle, which
/// the caller frees with `anon_rpc_worker_free`. Safe from any thread.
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

/// Refused: this build runs no worker bundles, so a worker from a specifier
/// contract fails with `unsupported` once `init` parses. `init` is
/// `init_len` bytes of JSON as before: `{"address": "0x...", "config": ...,
/// "specifier_chain_id": 1, "expected_worker_hash": "0x...", "storage_dir":
/// ..., "data_root": ..., "allow_private_networks": false}`. Nothing is
/// written to `*out_worker` or `*out_provider`. Safe from any thread.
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
            json::worker_init(input(init, init_len)?)?;
            require(out_worker)?;
            require(out_provider)?;
            Ok(())
        })
    }
}

/// Refused: this build runs no worker bundles, so a worker from bundle
/// bytes fails with `unsupported` once `init` parses. `init` is `init_len`
/// bytes of JSON as before: `{"config": ..., "storage_dir": ...,
/// "data_root": ..., "allow_private_networks": false}`. Nothing is written
/// to `*out_worker`. Safe from any thread.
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
            json::bundle_init(input(init, init_len)?)?;
            input(bundle, bundle_len)?;
            require(out_worker)?;
            Ok(())
        })
    }
}

/// Start a replacing worker (§5.1 of the anon-rpc specification) and return
/// at once. It starts a worker at the first call and starts a new one when
/// the worker's route stops carrying calls.
///
/// `init` is `init_len` bytes of JSON: `{"start": ..., "call_timeout_ms":
/// 90000, "ready_timeout_ms": 180000}`, where only `start` is required.
/// `start` holds exactly one way to start each worker: `{"tor": {...}}`
/// takes what `anon_rpc_worker_tor` takes. A `{"specifier": {...}}` or
/// `{"bundle": {...}}` start fails with `unsupported`: this build runs no
/// worker bundles. `bundle_len` must be 0 for a Tor start.
///
/// On success `*out_worker` receives a worker handle, freed with
/// `anon_rpc_worker_free`, whose `anon_rpc_worker_accept_log` fails with
/// `unsupported`, and `*out_provider` receives 0. Safe from any thread.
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
            let (options, start, provider) =
                replacing_init(input(init, init_len)?, input(bundle, bundle_len)?)?;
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
