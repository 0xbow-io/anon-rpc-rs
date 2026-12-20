use super::{
    AnonRpcBuffer, AnonRpcStatus, AnonRpcWorker, Object, RUNTIME, export, handles, input, json,
    output, provider, replacing_init, require,
};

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
