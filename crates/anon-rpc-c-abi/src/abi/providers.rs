//! The provider a specifier worker reads through, and the plain HTTP provider.

#[allow(clippy::wildcard_imports)]
use super::*;

/// Start waiting for the worker's next RPC request. `*out_operation`
/// receives an operation handle whose result is `{"id": 1, "method": ...,
/// "params": ...}`; the caller frees it with `anon_rpc_operation_free`. The
/// operation fails with `closed` when the worker stops reading through the
/// provider: after it has its bundle, or after it closes. Safe from any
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

/// Free the provider handle. Outstanding and later requests fail with
/// `network-error`, which fails a worker still reading its specifier.
/// Operations waiting for the next request fail with `closed`. Safe from
/// any thread.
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

/// Free the HTTP provider handle. Requests in flight keep their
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
