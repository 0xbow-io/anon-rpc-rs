use super::{
    AbiError, AnonRpcBuffer, AnonRpcStatus, Object, RUNTIME, WorkerPool, export, handles, input,
    json, output, pool_init, ptr, require,
};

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
            let (options, start, provider) =
                pool_init(input(init, init_len)?, input(bundle, bundle_len)?)?;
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

#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_pool_free(pool: u64) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            handles::remove(pool, handles::owned_pool)?;
            Ok(())
        })
    }
}
