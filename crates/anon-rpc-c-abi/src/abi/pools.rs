//! Worker pools and their isolation groups.

#[allow(clippy::wildcard_imports)]
use super::*;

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
