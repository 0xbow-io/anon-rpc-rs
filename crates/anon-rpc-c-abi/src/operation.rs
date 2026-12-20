use std::{
    future::Future,
    ptr::copy_nonoverlapping,
    sync::{Arc, Mutex},
};

use anon_rpc::{Body, LogEntry};
use anon_rpc_wire::host;

use crate::{RUNTIME, error::AbiError, error::lock, json};

pub(crate) enum Done {
    Ready,
    Log(LogEntry),
    Response(anon_rpc::Response),
    Buffered(anon_rpc::Parts, Vec<u8>),
    ProviderRequest {
        id: u64,
        method: String,
        params: anon_rpc_wire::Value,
    },
    RpcResult(anon_rpc_wire::Value),
}

pub(crate) struct Operation {
    operation: Arc<host::Operation<Done, AbiError>>,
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

    pub(crate) fn wait(&self) -> Result<Vec<u8>, AbiError> {
        RUNTIME.block_on(self.operation.finished())?;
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

    pub(crate) fn cancel(&self) {
        self.operation.cancel();
    }
}

#[derive(Default)]
struct Pending {
    bytes: Vec<u8>,
    at: usize,
}

impl Pending {
    fn held(&self) -> &[u8] {
        self.bytes.get(self.at..).unwrap_or_default()
    }
}

pub(crate) struct ResponseBody {
    body: host::ResponseBody,
    pending: Mutex<Pending>,
}

impl ResponseBody {
    pub(crate) fn new(body: Body) -> Self {
        Self {
            body: host::ResponseBody::new(body),
            pending: Mutex::new(Pending::default()),
        }
    }

    /// # Safety
    ///
    /// `buffer` is valid for writes of `capacity` bytes.
    pub(crate) unsafe fn read(&self, buffer: *mut u8, capacity: usize) -> Result<usize, AbiError> {
        let mut pending = lock(&self.pending);
        if pending.held().is_empty() {
            match RUNTIME.block_on(self.body.next())? {
                Some(chunk) => {
                    *pending = Pending {
                        bytes: chunk,
                        at: 0,
                    }
                }
                None => return Ok(0),
            }
        }
        let held = pending.held();
        let n = held.len().min(capacity);
        // SAFETY: the caller guarantees `buffer` holds `capacity` bytes, and
        // `n <= capacity <= held.len()`.
        unsafe { copy_nonoverlapping(held.as_ptr(), buffer, n) };
        pending.at += n;
        Ok(n)
    }

    pub(crate) fn cancel(&self) {
        self.body.cancel();
        *lock(&self.pending) = Pending::default();
    }
}

pub(crate) struct RequestBody(pub(crate) host::RequestBody);

impl RequestBody {
    pub(crate) fn write(&self, data: &[u8]) -> Result<(), AbiError> {
        Ok(RUNTIME.block_on(self.0.write(data.to_vec()))?)
    }

    pub(crate) fn finish(&self) {
        self.0.finish();
    }

    pub(crate) fn abandon(&self) {
        self.0.abandon();
    }
}
