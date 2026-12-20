use super::{
    AnonRpcBuffer, AnonRpcStatus, AnonRpcWorker, Object, export, handles, input, json, output,
    replacing_init, require,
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
            let worker = AnonRpcWorker::tor(config);
            output(out_worker, handles::insert(Object::Worker(worker)))
        })
    }
}

/// # Safety
///
/// `out_worker` is valid for writes; `out_error` is null or valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_worker_direct(
    out_worker: *mut u64,
    out_error: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_error, || {
            require(out_worker)?;
            let worker = AnonRpcWorker::direct_for_tests();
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
            json::worker_init(input(init, init_len)?)?;
            require(out_worker)?;
            require(out_provider)?;
            Ok(())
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
            json::bundle_init(input(init, init_len)?)?;
            input(bundle, bundle_len)?;
            require(out_worker)?;
            Ok(())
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
            let worker = AnonRpcWorker::replacing(move || start(), options);
            out_provider.write(provider.map_or(0, |p| handles::insert(Object::Provider(p))));
            output(out_worker, handles::insert(Object::Worker(worker)))
        })
    }
}
