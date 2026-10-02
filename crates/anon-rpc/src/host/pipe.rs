//! A body the guest writes chunk by chunk, which ends only when the writer
//! says so.

use std::{
    future::poll_fn,
    sync::{Arc, Mutex},
    task::Poll,
};

use bytes::Bytes;
use tokio::sync::{mpsc, oneshot};

use crate::{Body, Error, ErrorCode, worker::Termination};

/// How a pipe ended, once its writer has said.
type Outcome = Arc<Mutex<Option<Result<(), Error>>>>;

/// The writing end of a pipe.
#[derive(Clone)]
pub(crate) struct Writer {
    sender: mpsc::Sender<Bytes>,
    outcome: Outcome,
}

impl Writer {
    /// Hand `bytes` to the reader, waiting while it is one chunk behind.
    pub(crate) async fn write(&self, bytes: Bytes) -> Result<(), Error> {
        self.sender
            .send(bytes)
            .await
            .map_err(|_| Error::new(ErrorCode::Cancelled, "the body's reader went away"))
    }

    /// End the body after the bytes written.
    pub(crate) fn finish(self) {
        self.outcome
            .lock()
            .expect("pipe lock")
            .get_or_insert(Ok(()));
    }

    /// End the body with `error`.
    pub(crate) fn fail(self, error: Error) {
        self.outcome
            .lock()
            .expect("pipe lock")
            .get_or_insert(Err(error));
    }
}

/// A pipe: its writer, the body it feeds, and a receiver that completes when
/// that body is dropped. The body fails with the worker's error once the
/// worker ends, and with `internal-error` if every writer goes away without
/// ending it.
pub(crate) fn pipe(termination: Termination) -> (Writer, Body, oneshot::Receiver<()>) {
    let (sender, receiver) = mpsc::channel(1);
    let (dropped, gone) = oneshot::channel::<()>();
    let outcome = Outcome::default();
    let writer = Writer {
        sender,
        outcome: outcome.clone(),
    };
    let state = Some((receiver, termination, outcome, dropped));
    let chunks = futures_util::stream::unfold(state, |state| async move {
        let (mut receiver, mut termination, outcome, dropped) = state?;
        let terminated = poll_fn(|cx| match termination.poll(cx) {
            Some(error) => Poll::Ready(error),
            None => Poll::Pending,
        });
        let next = tokio::select! {
            biased;
            error = terminated => Some(Err(error)),
            chunk = receiver.recv() => match chunk {
                Some(chunk) => {
                    return Some((Ok(chunk), Some((receiver, termination, outcome, dropped))));
                }
                None => match outcome.lock().expect("pipe lock").take() {
                    Some(Ok(())) => None,
                    Some(Err(error)) => Some(Err(error)),
                    None => Some(Err(Error::new(
                        ErrorCode::InternalError,
                        "the worker abandoned the body",
                    ))),
                },
            },
        };
        next.map(|item| (item, None))
    });
    (writer, Body::from_errors(chunks), gone)
}
