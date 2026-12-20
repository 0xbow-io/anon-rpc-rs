use std::{
    future::Future,
    io,
    pin::Pin,
    sync::{
        Arc, Mutex, MutexGuard, PoisonError,
        atomic::{AtomicBool, Ordering},
    },
};

use anon_rpc::{Body, Error, ErrorCode};
use bytes::Bytes;
use futures_util::future::BoxFuture;
use tokio::sync::{mpsc, watch};
use tokio_util::sync::CancellationToken;

pub fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

fn cancelled() -> Error {
    Error::new(ErrorCode::Cancelled, "operation cancelled")
}

pub struct Operation<T, E> {
    cancel: CancellationToken,
    finished: watch::Sender<bool>,
    result: Mutex<Option<Result<T, E>>>,
}

impl<T: Send + 'static, E: From<Error> + Send + 'static> Operation<T, E> {
    pub fn start<F>(spawn: impl FnOnce(BoxFuture<'static, ()>), work: F) -> Arc<Self>
    where
        F: Future<Output = Result<T, E>> + Send + 'static,
    {
        let operation = Arc::new(Self {
            cancel: CancellationToken::new(),
            finished: watch::Sender::new(false),
            result: Mutex::new(None),
        });
        let completion = Completion(operation.clone());
        let cancel = operation.cancel.clone();
        spawn(Box::pin(async move {
            let outcome = tokio::select! {
                biased;
                () = cancel.cancelled() => Err(cancelled().into()),
                outcome = work => outcome,
            };
            completion.0.finish(outcome);
        }));
        operation
    }

    fn finish(&self, outcome: Result<T, E>) {
        let mut result = lock(&self.result);
        if !*self.finished.borrow() {
            *result = Some(outcome);
            drop(result);
            self.finished.send_replace(true);
        }
    }

    pub async fn finished(&self) {
        let _ = self
            .finished
            .subscribe()
            .wait_for(|finished| *finished)
            .await;
    }

    pub fn take(&self) -> Option<Result<T, E>> {
        lock(&self.result).take()
    }

    pub fn cancel(&self) {
        self.cancel.cancel();
    }
}

struct Completion<T: Send + 'static, E: From<Error> + Send + 'static>(Arc<Operation<T, E>>);

impl<T: Send + 'static, E: From<Error> + Send + 'static> Drop for Completion<T, E> {
    fn drop(&mut self) {
        let lost = Error::new(
            ErrorCode::InternalError,
            "the operation ended without a result",
        );
        self.0.finish(Err(lost.into()));
    }
}

type Chunk = io::Result<Bytes>;

pub struct RequestBody {
    sender: Mutex<Option<mpsc::Sender<Chunk>>>,
    abandoned: Arc<AtomicBool>,
    failure: Arc<Mutex<Option<Error>>>,
}

impl RequestBody {
    pub fn new() -> (Self, Body) {
        let (sender, receiver) = mpsc::channel::<Chunk>(1);
        let abandoned = Arc::new(AtomicBool::new(false));
        let chunks = futures_util::stream::unfold(
            (receiver, abandoned.clone()),
            |(mut receiver, abandoned)| async move {
                let chunk = match receiver.recv().await {
                    Some(chunk) => chunk,
                    None if abandoned.swap(false, Ordering::SeqCst) => {
                        Err(io::Error::other("request body abandoned"))
                    }
                    None => return None,
                };
                Some((chunk, (receiver, abandoned)))
            },
        );
        let writer = Self {
            sender: Mutex::new(Some(sender)),
            abandoned,
            failure: Arc::default(),
        };
        (writer, Body::from_stream(Chunks(Box::pin(chunks))))
    }

    pub fn fetch_failure(&self) -> FetchFailure {
        FetchFailure(self.failure.clone())
    }

    pub async fn write(&self, data: Bytes) -> Result<(), Error> {
        let failed = || lock(&self.failure).clone();
        if let Some(error) = failed() {
            return Err(error);
        }
        let sender = lock(&self.sender).clone().ok_or_else(|| {
            Error::new(
                ErrorCode::Unsupported,
                "the request body is already finished",
            )
        })?;
        if data.is_empty() {
            return Ok(());
        }
        sender.send(Ok(data)).await.map_err(|_| {
            failed().unwrap_or_else(|| {
                Error::new(ErrorCode::Cancelled, "the request no longer reads its body")
            })
        })
    }

    pub fn finish(&self) {
        lock(&self.sender).take();
    }

    pub fn abandon(&self) {
        let sender = lock(&self.sender).take();
        if sender.is_some() {
            self.abandoned.store(true, Ordering::SeqCst);
        }
    }
}

struct Chunks(Pin<Box<dyn futures_util::Stream<Item = Chunk> + Send>>);

impl anon_rpc::Stream for Chunks {
    type Item = Result<Vec<u8>, Error>;

    fn poll_next(
        mut self: Pin<&mut Self>,
        cx: &mut std::task::Context<'_>,
    ) -> std::task::Poll<Option<Self::Item>> {
        self.0.as_mut().poll_next(cx).map(|chunk| {
            chunk.map(|chunk| {
                chunk
                    .map(Vec::from)
                    .map_err(|_| Error::new(ErrorCode::NetworkError, "request body stream failed"))
            })
        })
    }
}

pub struct FetchFailure(Arc<Mutex<Option<Error>>>);

impl FetchFailure {
    pub fn set(&self, error: &Error) {
        *lock(&self.0) = Some(error.clone());
    }
}

impl Drop for RequestBody {
    fn drop(&mut self) {
        self.abandon();
    }
}

pub struct ResponseBody {
    cancel: CancellationToken,
    state: tokio::sync::Mutex<Reading>,
}

struct Reading {
    body: Option<Body>,
    failed: Option<Error>,
}

impl ResponseBody {
    pub fn new(body: Body) -> Self {
        Self {
            cancel: CancellationToken::new(),
            state: tokio::sync::Mutex::new(Reading {
                body: Some(body),
                failed: None,
            }),
        }
    }

    pub async fn next(&self) -> Result<Option<Bytes>, Error> {
        let mut state = self.state.lock().await;
        // Bound: each pass takes one frame of the body, which a peer sends finitely many of
        // before it ends or fails, or ends the read on cancellation.
        loop {
            if self.cancel.is_cancelled() {
                state.body = None;
                return Err(cancelled());
            }
            if let Some(error) = &state.failed {
                return Err(error.clone());
            }
            let Some(body) = state.body.as_mut() else {
                return Ok(None);
            };
            let chunk = tokio::select! {
                biased;
                () = self.cancel.cancelled() => continue,
                chunk = body.next_chunk() => chunk,
            };
            match chunk {
                None => state.body = None,
                Some(Err(error)) => {
                    state.body = None;
                    state.failed = Some(error);
                }
                Some(Ok(data)) => {
                    if !data.is_empty() {
                        return Ok(Some(Bytes::from(data)));
                    }
                }
            }
        }
    }

    pub fn cancel(&self) {
        self.cancel.cancel();
        if let Ok(mut state) = self.state.try_lock() {
            state.body = None;
        }
    }
}
