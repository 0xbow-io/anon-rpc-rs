//! The operations both native bindings run for a host: a call it waits on
//! and can cancel, a request body it writes, and a response body it reads.
//! Each binding brings its runtime: these types own none and never block.

use std::{
    future::Future,
    io,
    sync::{
        Arc, Mutex, MutexGuard, PoisonError,
        atomic::{AtomicBool, Ordering},
    },
};

use anon_rpc::{Body, Error, ErrorCode};
use bytes::Bytes;
use futures_util::future::BoxFuture;
use http_body_util::BodyExt as _;
use tokio::sync::{mpsc, watch};
use tokio_util::sync::CancellationToken;

/// Lock `mutex`, ignoring poison: a panic is reported as `internal-error`
/// and leaves the guarded state consistent.
pub fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

fn cancelled() -> Error {
    Error::new(ErrorCode::Cancelled, "operation cancelled")
}

/// A call running on a binding's runtime, which a host waits for or
/// cancels. Cancelling wins over a result that arrives at the same time.
pub struct Operation<T, E> {
    cancel: CancellationToken,
    finished: watch::Sender<bool>,
    result: Mutex<Option<Result<T, E>>>,
}

impl<T: Send + 'static, E: From<Error> + Send + 'static> Operation<T, E> {
    /// Start `work` with `spawn`.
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

    /// Wait until the operation finishes.
    pub async fn finished(&self) {
        let _ = self
            .finished
            .subscribe()
            .wait_for(|finished| *finished)
            .await;
    }

    /// The result of a finished operation, the first time.
    pub fn take(&self) -> Option<Result<T, E>> {
        lock(&self.result).take()
    }

    /// Cancel the operation unless it has finished.
    pub fn cancel(&self) {
        self.cancel.cancel();
    }
}

/// Finishes its operation with `internal-error` if its task ends without a
/// result, as when the task panics.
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

/// The writable end of a streamed request body. Dropping it before
/// [`finish`](Self::finish) fails the body.
pub struct RequestBody {
    sender: Mutex<Option<mpsc::Sender<Chunk>>>,
    abandoned: Arc<AtomicBool>,
    failure: Arc<Mutex<Option<Error>>>,
}

impl RequestBody {
    /// A writer and the request body it feeds.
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
        (writer, Body::from_stream(chunks))
    }

    /// Where the fetch this body belongs to records its failure, for later
    /// writes to report.
    pub fn fetch_failure(&self) -> FetchFailure {
        FetchFailure(self.failure.clone())
    }

    /// Wait until the request takes `data`. After the fetch has failed, a
    /// write reports that failure; an empty write sends nothing.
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

    /// End the body.
    pub fn finish(&self) {
        lock(&self.sender).take();
    }

    /// Fail the request unless its body was finished.
    pub fn abandon(&self) {
        let sender = lock(&self.sender).take();
        if sender.is_some() {
            self.abandoned.store(true, Ordering::SeqCst);
        }
    }
}

/// The failure of the fetch a [`RequestBody`] belongs to.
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

/// A response body read chunk by chunk. A failure repeats on every later
/// read; cancelling fails a blocked or later read with `cancelled`.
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

    /// The next nonempty chunk, or `None` at the end of the body.
    pub async fn next(&self) -> Result<Option<Bytes>, Error> {
        let mut state = self.state.lock().await;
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
            let frame = tokio::select! {
                biased;
                () = self.cancel.cancelled() => continue,
                frame = body.frame() => frame,
            };
            match frame {
                None => state.body = None,
                Some(Err(error)) => {
                    state.body = None;
                    state.failed = Some(error);
                }
                Some(Ok(frame)) => {
                    if let Ok(data) = frame.into_data()
                        && !data.is_empty()
                    {
                        return Ok(Some(data));
                    }
                }
            }
        }
    }

    /// Cancel the transfer.
    pub fn cancel(&self) {
        self.cancel.cancel();
        // A blocked read holds the lock and drops the body itself.
        if let Ok(mut state) = self.state.try_lock() {
            state.body = None;
        }
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Mutex;

    use anon_rpc::{Body, ErrorCode};
    use bytes::Bytes;
    use futures_util::future::BoxFuture;
    use http_body_util::BodyExt as _;

    use super::{Operation, RequestBody, ResponseBody};

    #[tokio::test]
    async fn a_body_error_repeats_on_every_later_read() {
        let chunks = futures_util::stream::iter([
            Ok(Bytes::from_static(b"first")),
            Err(std::io::Error::other("broken")),
        ]);
        let body = ResponseBody::new(Body::from_stream(chunks));
        assert_eq!(body.next().await.unwrap().unwrap(), "first");
        let first = body.next().await.unwrap_err();
        let again = body.next().await.unwrap_err();
        assert_eq!(
            (first.code(), first.to_string()),
            (again.code(), again.to_string())
        );
    }

    #[tokio::test]
    async fn dropping_an_unfinished_writer_fails_the_body() {
        let (writer, body) = RequestBody::new();
        writer.write(Bytes::from_static(b"part")).await.unwrap();
        let read = tokio::spawn(body.collect());
        drop(writer);
        assert!(read.await.unwrap().is_err());

        let (writer, body) = RequestBody::new();
        writer.finish();
        drop(writer);
        assert!(body.collect().await.is_ok());
    }

    #[tokio::test]
    async fn cancelling_wins_over_a_result_that_is_ready() {
        let task = Mutex::new(None::<BoxFuture<'static, ()>>);
        let operation = Operation::<(), anon_rpc::Error>::start(
            |future| *task.lock().unwrap() = Some(future),
            async { Ok(()) },
        );
        operation.cancel();
        let task = task.lock().unwrap().take().unwrap();
        task.await;
        operation.finished().await;
        let error = operation.take().unwrap().unwrap_err();
        assert_eq!(error.code(), ErrorCode::Cancelled);
        assert!(operation.take().is_none());
    }
}
