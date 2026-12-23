use super::{
    AnonRpcBuffer, AnonRpcStatus, Object, export, handles, operation, output, ptr, put, require,
    slots,
};
use crate::queue::{self, Queue};

/// # Safety
///
/// `out_queue` is valid for writes; `out_error` is null or valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_queue_new(
    out_queue: *mut u64,
    out_error: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_error, || {
            require(out_queue)?;
            output(out_queue, handles::insert(Object::Queue(Queue::new())))
        })
    }
}

/// # Safety
///
/// `tokens` is valid for writes of `capacity` tokens, which must be at least
/// 1; `out_len` is valid for writes; `out_error` is null or valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_queue_wait(
    queue: u64,
    tokens: *mut u64,
    capacity: usize,
    timeout_ms: u32,
    out_len: *mut usize,
    out_error: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_error, || {
            put(out_len, 0);
            require(out_len)?;
            let tokens = slots(tokens, capacity)?;
            let n = queue::wait(queue, tokens, timeout_ms)?;
            out_len.write(n);
            Ok(())
        })
    }
}

/// # Safety
///
/// `out_error` is null or valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_operation_notify(
    operation: u64,
    queue: u64,
    token: u64,
    out_error: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_error, || {
            operation::notify(operation, queue, |queue| queue.ticket(token))
        })
    }
}

/// # Safety
///
/// `out_error` is null or valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn anon_rpc_body_notify(
    body: u64,
    queue: u64,
    token: u64,
    out_error: *mut AnonRpcBuffer,
) -> AnonRpcStatus {
    // SAFETY: the caller's contract.
    unsafe {
        export(out_error, || {
            operation::notify_body(body, queue, |queue| queue.ticket(token))
        })
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_queue_close(queue: u64) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            handles::with(queue, |object| handles::queue(object).map(Queue::close))?;
            Ok(())
        })
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn anon_rpc_queue_free(queue: u64) -> AnonRpcStatus {
    // SAFETY: no output buffer.
    unsafe {
        export(ptr::null_mut(), || {
            drop(handles::remove(queue, handles::owned_queue)?);
            Ok(())
        })
    }
}
