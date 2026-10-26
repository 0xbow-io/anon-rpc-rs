use std::{
    future::Future,
    io, mem,
    ptr::copy_nonoverlapping,
    sync::{Arc, Mutex, TryLockError},
};

use anon_rpc::{Body, ErrorCode, LogEntry};
use bytes::{Buf as _, Bytes};
use http::Response;
use http_body_util::BodyExt as _;
use tokio::sync::{mpsc, watch};
use tokio_util::sync::CancellationToken;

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

enum State {
    Pending,
    Done(Result<Done, AbiError>),
    /// The JSON result, rendered by the first wait.
    Delivered(Result<Vec<u8>, AbiError>),
}

/// A call running on the library's runtime, which a caller waits for.
pub(crate) struct Operation {
    cancel: CancellationToken,
    finished: watch::Sender<bool>,
    state: Mutex<State>,
}

impl Operation {
    pub(crate) fn start<F>(work: F) -> Arc<Self>
    where
        F: Future<Output = Result<Done, AbiError>> + Send + 'static,
    {
        let operation = Arc::new(Self {
            cancel: CancellationToken::new(),
            finished: watch::Sender::new(false),
            state: Mutex::new(State::Pending),
        });
        let completion = Completion(operation.clone());
        let cancel = operation.cancel.clone();
        RUNTIME.spawn(async move {
            let outcome = tokio::select! {
                biased;
                () = cancel.cancelled() => Err(AbiError::cancelled()),
                outcome = work => outcome,
            };
            completion.0.finish(outcome);
        });
        operation
    }

    fn finish(&self, outcome: Result<Done, AbiError>) {
        let mut state = lock(&self.state);
        if matches!(*state, State::Pending) {
            *state = State::Done(outcome);
            drop(state);
            self.finished.send_replace(true);
        }
    }

    /// Block until the operation finishes and return its JSON result. A
    /// fetch's response body becomes a handle the first time.
    pub(crate) fn wait(&self) -> Result<Vec<u8>, AbiError> {
        let mut finished = self.finished.subscribe();
        RUNTIME.block_on(async {
            let _ = finished.wait_for(|finished| *finished).await;
        });
        let mut state = lock(&self.state);
        if let State::Done(_) = &*state {
            let State::Done(outcome) = mem::replace(&mut *state, State::Pending) else {
                unreachable!()
            };
            *state = State::Delivered(outcome.map(json::render));
        }
        match &*state {
            State::Delivered(result) => result.clone(),
            State::Pending | State::Done(_) => unreachable!("a finished operation has a result"),
        }
    }

    /// Cancel the operation unless it has finished.
    pub(crate) fn cancel(&self) {
        self.cancel.cancel();
    }

    fn failure(&self) -> Option<AbiError> {
        match &*lock(&self.state) {
            State::Done(Err(error)) | State::Delivered(Err(error)) => Some(error.clone()),
            _ => None,
        }
    }
}

/// Finishes its operation with `internal-error` if its task ends without a
/// result, as when the task panics.
struct Completion(Arc<Operation>);

impl Drop for Completion {
    fn drop(&mut self) {
        self.0.finish(Err(AbiError::new(
            ErrorCode::InternalError,
            "the operation ended without a result",
        )));
    }
}

/// A response body that a caller reads into buffers it supplies.
pub(crate) struct ResponseBody {
    cancel: CancellationToken,
    state: Mutex<BodyState>,
}

struct BodyState {
    body: Option<Body>,
    /// Bytes of the last frame that the caller's buffer could not hold.
    pending: Bytes,
    failed: Option<AbiError>,
}

impl ResponseBody {
    pub(crate) fn new(body: Body) -> Self {
        Self {
            cancel: CancellationToken::new(),
            state: Mutex::new(BodyState {
                body: Some(body),
                pending: Bytes::new(),
                failed: None,
            }),
        }
    }

    /// Block until bytes arrive and copy up to `capacity` of them to `buffer`.
    /// Returns 0 at the end of the body.
    ///
    /// # Safety
    ///
    /// `buffer` is valid for writes of `capacity` bytes.
    pub(crate) unsafe fn read(&self, buffer: *mut u8, capacity: usize) -> Result<usize, AbiError> {
        let mut state = lock(&self.state);
        loop {
            if self.cancel.is_cancelled() {
                state.body = None;
                return Err(AbiError::cancelled());
            }
            if !state.pending.is_empty() {
                let n = state.pending.len().min(capacity);
                // SAFETY: the caller guarantees `buffer` holds `capacity`
                // bytes, and `n <= capacity`.
                unsafe { copy_nonoverlapping(state.pending.as_ptr(), buffer, n) };
                state.pending.advance(n);
                return Ok(n);
            }
            if let Some(error) = &state.failed {
                return Err(error.clone());
            }
            let Some(body) = state.body.as_mut() else {
                return Ok(0);
            };
            let frame = RUNTIME.block_on(async {
                tokio::select! {
                    biased;
                    () = self.cancel.cancelled() => None,
                    frame = body.frame() => Some(frame),
                }
            });
            match frame {
                None => continue,
                Some(None) => state.body = None,
                Some(Some(Err(error))) => {
                    state.body = None;
                    state.failed = Some(error.into());
                }
                Some(Some(Ok(frame))) => {
                    if let Ok(data) = frame.into_data() {
                        state.pending = data;
                    }
                }
            }
        }
    }

    /// Cancel the transfer: a blocked or later read fails with `cancelled`.
    pub(crate) fn cancel(&self) {
        self.cancel.cancel();
        // A blocked read holds the lock and drops the body itself.
        let state = match self.state.try_lock() {
            Ok(state) => Some(state),
            Err(TryLockError::Poisoned(poisoned)) => Some(poisoned.into_inner()),
            Err(TryLockError::WouldBlock) => None,
        };
        if let Some(mut state) = state {
            state.body = None;
        }
    }
}

type Chunk = io::Result<Bytes>;

/// The writable end of a streamed request body.
pub(crate) struct RequestBody {
    sender: Mutex<Option<mpsc::Sender<Chunk>>>,
    operation: Mutex<Option<Arc<Operation>>>,
}

impl RequestBody {
    /// A writer and the request body it feeds.
    pub(crate) fn new() -> (Self, Body) {
        let (sender, receiver) = mpsc::channel::<Chunk>(1);
        let chunks = futures_util::stream::unfold(receiver, |mut receiver| async move {
            let chunk = receiver.recv().await?;
            Some((chunk, receiver))
        });
        let writer = Self {
            sender: Mutex::new(Some(sender)),
            operation: Mutex::new(None),
        };
        (writer, Body::from_stream(chunks))
    }

    /// Record the fetch this body belongs to, whose failure a write reports.
    pub(crate) fn attach(&self, operation: Arc<Operation>) {
        *lock(&self.operation) = Some(operation);
    }

    /// Block until the request takes `data`.
    pub(crate) fn write(&self, data: &[u8]) -> Result<(), AbiError> {
        let sender = lock(&self.sender)
            .clone()
            .ok_or_else(|| AbiError::unsupported("the request body is already finished"))?;
        if data.is_empty() {
            return Ok(());
        }
        let chunk = Bytes::copy_from_slice(data);
        RUNTIME.block_on(sender.send(Ok(chunk))).map_err(|_| {
            lock(&self.operation)
                .as_ref()
                .and_then(|operation| operation.failure())
                .unwrap_or_else(|| {
                    AbiError::new(ErrorCode::Cancelled, "the request no longer reads its body")
                })
        })
    }

    /// End the body.
    pub(crate) fn finish(&self) {
        lock(&self.sender).take();
    }

    /// Fail the request unless its body was finished.
    pub(crate) fn abandon(&self) {
        if let Some(sender) = lock(&self.sender).take() {
            RUNTIME.spawn(async move {
                let _ = sender
                    .send(Err(io::Error::other("request body abandoned")))
                    .await;
            });
        }
    }
}
