//! Worker constructors: Tor, specifier, bundle and replacing workers.

#[allow(clippy::wildcard_imports)]
use super::*;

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
