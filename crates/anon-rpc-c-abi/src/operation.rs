use std::{
    future::Future,
    ptr::copy_nonoverlapping,
    sync::{Arc, Mutex},
};

use anon_rpc::{Body, LogEntry};
use anon_rpc_wire::host;
use bytes::{Buf as _, Bytes};
use http::Response;

use crate::{RUNTIME, error::AbiError, error::lock, json};

/// What a finished operation produced.
pub(crate) enum Done {
    Ready,
    Log(LogEntry),
    Response(Response<Body>),
    /// A response with the whole of its body.
    Buffered(http::response::Parts, Bytes),
    ProviderRequest {
        id: u64,
        method: String,
        params: serde_json::Value,
    },
    RpcResult(serde_json::Value),
}

/// A call running on the library's runtime, which a caller waits for.
pub(crate) struct Operation {
    operation: Arc<host::Operation<Done, AbiError>>,
    /// The JSON result, rendered by the first wait.
    delivered: Mutex<Option<Result<Vec<u8>, AbiError>>>,
}

impl Operation {
    pub(crate) fn start<F>(work: F) -> Arc<Self>
    where
        F: Future<Output = Result<Done, AbiError>> + Send + 'static,
    {
        let operation = host::Operation::start(
            |task| {
                RUNTIME.spawn(task);
            },
            work,
        );
        Arc::new(Self {
            operation,
            delivered: Mutex::new(None),
        })
    }

    /// Block until the operation finishes and return its JSON result. A
    /// fetch's response body becomes a handle the first time.
    pub(crate) fn wait(&self) -> Result<Vec<u8>, AbiError> {
        RUNTIME.block_on(self.operation.finished());
        let mut delivered = lock(&self.delivered);
        if let Some(outcome) = self.operation.take() {
            *delivered = Some(outcome.map(json::render));
        }
        delivered.clone().unwrap_or_else(|| {
            Err(AbiError::new(
                anon_rpc::ErrorCode::InternalError,
                "the operation ended without a result",
            ))
        })
    }

    /// Cancel the operation unless it has finished.
    pub(crate) fn cancel(&self) {
        self.operation.cancel();
    }
}

/// A response body that a caller reads into buffers it supplies.
pub(crate) struct ResponseBody {
    body: host::ResponseBody,
    /// Bytes of the last chunk that the caller's buffer could not hold.
    pending: Mutex<Bytes>,
}

impl ResponseBody {
    pub(crate) fn new(body: Body) -> Self {
        Self {
            body: host::ResponseBody::new(body),
            pending: Mutex::new(Bytes::new()),
        }
    }

    /// Block until bytes arrive and copy up to `capacity` of them to `buffer`.
    /// Returns 0 at the end of the body.
    ///
    /// # Safety
    ///
    /// `buffer` is valid for writes of `capacity` bytes.
    pub(crate) unsafe fn read(&self, buffer: *mut u8, capacity: usize) -> Result<usize, AbiError> {
        let mut pending = lock(&self.pending);
        if pending.is_empty() {
            match RUNTIME.block_on(self.body.next())? {
                Some(chunk) => *pending = chunk,
                None => return Ok(0),
            }
        }
        let n = pending.len().min(capacity);
        // SAFETY: the caller guarantees `buffer` holds `capacity` bytes, and
        // `n <= capacity`.
        unsafe { copy_nonoverlapping(pending.as_ptr(), buffer, n) };
        pending.advance(n);
        Ok(n)
    }

    /// Cancel the transfer: a blocked or later read fails with `cancelled`.
    pub(crate) fn cancel(&self) {
        self.body.cancel();
        // After the token, which ends a read blocked under this lock.
        lock(&self.pending).clear();
    }
}

/// The writable end of a streamed request body.
pub(crate) struct RequestBody(pub(crate) host::RequestBody);

impl RequestBody {
    /// Block until the request takes `data`.
    pub(crate) fn write(&self, data: &[u8]) -> Result<(), AbiError> {
        Ok(RUNTIME.block_on(self.0.write(Bytes::copy_from_slice(data)))?)
    }

    /// End the body.
    pub(crate) fn finish(&self) {
        self.0.finish();
    }

    /// Fail the request unless its body was finished.
    pub(crate) fn abandon(&self) {
        self.0.abandon();
    }
}
