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
/// `init` is null or valid for reads of `init_len` bytes; `out_worker` is
/// valid for writes; `out_error` is null or valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_worker_replacing(
    init: *const u8,
    init_len: usize,
    out_worker: *mut u64,
    out_error: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_error, || {
            let (options, start) = replacing_init(input(init, init_len)?)?;
            require(out_worker)?;
            let worker = AnonRpcWorker::replacing_on_loop(move |net| start.worker_on(net), options);
            output(out_worker, handles::insert(Object::Worker(worker)))
        })
    }
}

/// # Safety
///
/// `config` is null or valid for reads of `config_len` bytes; `out_worker`
/// is valid for writes; `out_error` is null or valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_worker_nym(
    config: *const u8,
    config_len: usize,
    out_worker: *mut u64,
    out_error: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_error, || {
            let config = json::nym_config(input(config, config_len)?)?;
            require(out_worker)?;
            let worker = AnonRpcWorker::nym(config);
            output(out_worker, handles::insert(Object::Worker(worker)))
        })
    }
}

/// # Safety
///
/// `config` is null or valid for reads of `config_len` bytes; `out_worker`
/// is valid for writes; `out_error` is null or valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_worker_nox(
    config: *const u8,
    config_len: usize,
    out_worker: *mut u64,
    out_error: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_error, || {
            let config = json::nox_config(input(config, config_len)?)?;
            require(out_worker)?;
            let worker = AnonRpcWorker::nox(config);
            output(out_worker, handles::insert(Object::Worker(worker)))
        })
    }
}
