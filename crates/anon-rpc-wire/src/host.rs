use std::{
    future::{Future, poll_fn},
    pin::{Pin, pin},
    sync::{
        Arc, Mutex, MutexGuard, PoisonError,
        atomic::{AtomicBool, Ordering},
    },
    task::{Context, Poll, Waker},
};

use anon_rpc::{Body, BoxFuture, Error, ErrorCode};
use channel::mpsc;

pub const WAITERS_MAX: usize = 64;

pub fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

fn cancelled() -> Error {
    Error::new(ErrorCode::Cancelled, "operation cancelled")
}

fn crowded() -> Error {
    Error::new(
        ErrorCode::QueueFull,
        format!("more than {WAITERS_MAX} callers wait on one operation"),
    )
}

#[derive(Default)]
struct Waiters {
    next_id: u64,
    slots: Vec<(u64, Waker)>,
}

impl Waiters {
    fn register(&mut self, id: &mut Option<u64>, waker: &Waker) -> Result<(), Error> {
        if let Some(slot) = id.and_then(|id| self.slots.iter_mut().find(|slot| slot.0 == id)) {
            if !slot.1.will_wake(waker) {
                slot.1.clone_from(waker);
            }
            return Ok(());
        }
        if self.slots.len() == WAITERS_MAX {
            return Err(crowded());
        }
        let fresh = self.next_id;
        self.next_id += 1;
        self.slots.push((fresh, waker.clone()));
        *id = Some(fresh);
        Ok(())
    }

    fn remove(&mut self, id: Option<u64>) {
        if let Some(id) = id {
            self.slots.retain(|slot| slot.0 != id);
        }
    }

    fn wake_all(&mut self) {
        // Bound: one pass per registered waiter, at most WAITERS_MAX.
        for (_, waker) in self.slots.drain(..) {
            waker.wake();
        }
    }
}

#[derive(Default)]
struct Flag {
    raised: bool,
    waiters: Waiters,
}

#[derive(Default)]
pub(crate) struct Signal(Mutex<Flag>);

impl Signal {
    fn raise(&self) -> bool {
        let mut flag = lock(&self.0);
        let first = !flag.raised;
        flag.raised = true;
        flag.waiters.wake_all();
        first
    }

    fn is_raised(&self) -> bool {
        lock(&self.0).raised
    }

    fn poll_raised(&self, id: &mut Option<u64>, cx: &mut Context<'_>) -> Poll<Result<(), Error>> {
        let mut flag = lock(&self.0);
        if flag.raised {
            flag.waiters.remove(id.take());
            return Poll::Ready(Ok(()));
        }
        match flag.waiters.register(id, cx.waker()) {
            Ok(()) => Poll::Pending,
            Err(error) => Poll::Ready(Err(error)),
        }
    }

    fn forget(&self, id: Option<u64>) {
        lock(&self.0).waiters.remove(id);
    }

    async fn raised(&self) -> Result<(), Error> {
        let mut waiting = Waiting {
            signal: self,
            id: None,
        };
        poll_fn(|cx| waiting.poll(cx)).await
    }
}

struct Waiting<'a> {
    signal: &'a Signal,
    id: Option<u64>,
}

impl Waiting<'_> {
    fn poll(&mut self, cx: &mut Context<'_>) -> Poll<Result<(), Error>> {
        self.signal.poll_raised(&mut self.id, cx)
    }
}

impl Drop for Waiting<'_> {
    fn drop(&mut self) {
        self.signal.forget(self.id.take());
    }
}

async fn unless_cancelled<T>(
    cancel: &Signal,
    work: impl Future<Output = Result<T, Error>>,
) -> Result<T, Error> {
    let mut work = pin!(work);
    let mut waiting = Waiting {
        signal: cancel,
        id: None,
    };
    poll_fn(|cx| match waiting.poll(cx) {
        Poll::Ready(Ok(())) => Poll::Ready(Err(cancelled())),
        Poll::Ready(Err(error)) => Poll::Ready(Err(error)),
        Poll::Pending => work.as_mut().poll(cx),
    })
    .await
}

pub struct Operation<T, E> {
    cancel: Signal,
    finished: Signal,
    result: Mutex<Option<Result<T, E>>>,
}

impl<T: Send + 'static, E: From<Error> + Send + 'static> Operation<T, E> {
    pub fn start<F>(spawn: impl FnOnce(BoxFuture<'static, ()>), work: F) -> Arc<Self>
    where
        F: Future<Output = Result<T, E>> + Send + 'static,
    {
        let operation = Arc::new(Self {
            cancel: Signal::default(),
            finished: Signal::default(),
            result: Mutex::new(None),
        });
        let completion = Completion(operation.clone());
        spawn(Box::pin(async move {
            let cancel = &completion.0.cancel;
            let outcome = match unless_cancelled(cancel, async { Ok(work.await) }).await {
                Ok(outcome) => outcome,
                Err(error) => Err(error.into()),
            };
            completion.0.finish(outcome);
        }));
        operation
    }

    fn finish(&self, outcome: Result<T, E>) {
        let mut result = lock(&self.result);
        if !self.finished.is_raised() {
            *result = Some(outcome);
            drop(result);
            self.finished.raise();
        }
    }

    pub async fn finished(&self) -> Result<(), Error> {
        self.finished.raised().await
    }

    pub fn take(&self) -> Option<Result<T, E>> {
        lock(&self.result).take()
    }

    pub fn cancel(&self) {
        self.cancel.raise();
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

type Chunk = Result<Vec<u8>, Error>;

pub const BODY_CHUNKS_MAX: u32 = 1;

pub struct RequestBody {
    sender: Mutex<Option<mpsc::Sender<Chunk>>>,
    abandoned: Arc<AtomicBool>,
    failure: Arc<Mutex<Option<Error>>>,
}

impl RequestBody {
    pub fn new() -> (Self, Body) {
        let (sender, receiver) = mpsc::channel::<Chunk>(BODY_CHUNKS_MAX);
        let abandoned = Arc::new(AtomicBool::new(false));
        let chunks = Chunks {
            receiver,
            abandoned: abandoned.clone(),
        };
        let writer = Self {
            sender: Mutex::new(Some(sender)),
            abandoned,
            failure: Arc::default(),
        };
        (writer, Body::from_stream(chunks))
    }

    pub fn fetch_failure(&self) -> FetchFailure {
        FetchFailure(self.failure.clone())
    }

    pub async fn write(&self, data: Vec<u8>) -> Result<(), Error> {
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

struct Chunks {
    receiver: mpsc::Receiver<Chunk>,
    abandoned: Arc<AtomicBool>,
}

impl anon_rpc::Stream for Chunks {
    type Item = Chunk;

    fn poll_next(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Option<Chunk>> {
        match self.receiver.poll_recv(cx) {
            Poll::Ready(None) if self.abandoned.swap(false, Ordering::SeqCst) => {
                Poll::Ready(Some(Err(Error::new(
                    ErrorCode::NetworkError,
                    "request body stream failed",
                ))))
            }
            other => other,
        }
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
    cancel: Signal,
    state: Mutex<Reading>,
}

struct Reading {
    body: Option<Body>,
    busy: bool,
    failed: Option<Error>,
    turns: Waiters,
}

struct Turn<'a> {
    body: &'a ResponseBody,
    id: Option<u64>,
}

impl Turn<'_> {
    fn poll(&mut self, cx: &mut Context<'_>) -> Poll<Result<(), Error>> {
        let mut state = lock(&self.body.state);
        if !state.busy {
            state.turns.remove(self.id.take());
            return Poll::Ready(Ok(()));
        }
        match state.turns.register(&mut self.id, cx.waker()) {
            Ok(()) => Poll::Pending,
            Err(error) => Poll::Ready(Err(error)),
        }
    }
}

impl Drop for Turn<'_> {
    fn drop(&mut self) {
        lock(&self.body.state).turns.remove(self.id.take());
    }
}

enum Step {
    Done(Result<Option<Vec<u8>>, Error>),
    Read(Body),
}

impl ResponseBody {
    pub fn new(body: Body) -> Self {
        Self {
            cancel: Signal::default(),
            state: Mutex::new(Reading {
                body: Some(body),
                busy: false,
                failed: None,
                turns: Waiters::default(),
            }),
        }
    }

    pub async fn next(&self) -> Result<Option<Vec<u8>>, Error> {
        let mut turn = Turn {
            body: self,
            id: None,
        };
        // Bound: each pass takes one frame of the body, which a peer sends finitely many of
        // before it ends or fails, or ends the read on cancellation; a pass that waits for
        // another reader's turn ends when that reader puts the body back.
        loop {
            let mut body = match self.step() {
                Some(Step::Done(outcome)) => return outcome,
                Some(Step::Read(body)) => body,
                None => {
                    poll_fn(|cx| turn.poll(cx)).await?;
                    continue;
                }
            };
            let chunk = unless_cancelled(&self.cancel, async { Ok(body.next_chunk().await) }).await;
            if let Some(outcome) = self.put_back(body, chunk) {
                return outcome;
            }
        }
    }

    fn step(&self) -> Option<Step> {
        let mut state = lock(&self.state);
        if state.busy {
            return None;
        }
        if self.cancel.is_raised() {
            state.body = None;
            return Some(Step::Done(Err(cancelled())));
        }
        if let Some(error) = &state.failed {
            return Some(Step::Done(Err(error.clone())));
        }
        let Some(body) = state.body.take() else {
            return Some(Step::Done(Ok(None)));
        };
        state.busy = true;
        Some(Step::Read(body))
    }

    fn put_back(
        &self,
        body: Body,
        chunk: Result<Option<Result<Vec<u8>, Error>>, Error>,
    ) -> Option<Result<Option<Vec<u8>>, Error>> {
        let mut state = lock(&self.state);
        state.busy = false;
        let outcome = match chunk {
            Err(error) => {
                state.body = None;
                Some(Err(error))
            }
            Ok(None) => None,
            Ok(Some(Err(error))) => {
                state.failed = Some(error);
                None
            }
            Ok(Some(Ok(data))) => {
                state.body = Some(body);
                (!data.is_empty()).then_some(Ok(Some(data)))
            }
        };
        state.turns.wake_all();
        outcome
    }

    pub fn cancel(&self) {
        self.cancel.raise();
        let mut state = lock(&self.state);
        if !state.busy {
            state.body = None;
        }
    }
}
