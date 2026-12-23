use std::{
    future::{Future, poll_fn},
    pin::{Pin, pin},
    sync::{
        Arc, OnceLock,
        atomic::{AtomicBool, AtomicU8, Ordering},
    },
    task::{Context, Poll, Waker},
};

use anon_rpc::{Body, BoxFuture, Error, ErrorCode};
use channel::{mpsc, oneshot};

pub const WAITERS_MAX: usize = 64;

pub const BODY_CHUNKS_MAX: u32 = 1;

fn cancelled() -> Error {
    Error::new(ErrorCode::Cancelled, "operation cancelled")
}

fn lost() -> Error {
    Error::new(
        ErrorCode::InternalError,
        "the operation ended without a result",
    )
}

pub struct Canceller {
    raised: AtomicBool,
    sender: mpsc::Sender<()>,
}

impl Canceller {
    pub fn cancel(&self) {
        if self.raised.swap(true, Ordering::AcqRel) {
            return;
        }
        let sent = self
            .sender
            .poll_send(&mut Some(()), &mut Context::from_waker(Waker::noop()));
        assert!(sent.is_ready(), "the one cancel finds its queue empty");
    }
}

enum Watch {
    Open(mpsc::Receiver<()>),
    Raised,
    Never,
}

pub struct Cancel(Watch);

pub fn cancellation() -> (Canceller, Cancel) {
    let (sender, receiver) = mpsc::channel(1);
    let canceller = Canceller {
        raised: AtomicBool::new(false),
        sender,
    };
    (canceller, Cancel(Watch::Open(receiver)))
}

impl Cancel {
    fn poll_raised(&mut self, cx: &mut Context<'_>) -> Poll<()> {
        let Watch::Open(receiver) = &mut self.0 else {
            return match self.0 {
                Watch::Raised => Poll::Ready(()),
                Watch::Open(_) | Watch::Never => Poll::Pending,
            };
        };
        match receiver.poll_recv(cx) {
            Poll::Ready(Some(())) => {
                self.0 = Watch::Raised;
                Poll::Ready(())
            }
            Poll::Ready(None) => {
                self.0 = Watch::Never;
                Poll::Pending
            }
            Poll::Pending => Poll::Pending,
        }
    }

    pub fn is_raised(&mut self) -> bool {
        self.poll_raised(&mut Context::from_waker(Waker::noop()))
            .is_ready()
    }

    pub async fn guard<T>(
        &mut self,
        work: impl Future<Output = Result<T, Error>>,
    ) -> Result<T, Error> {
        let mut work = pin!(work);
        poll_fn(|cx| match self.poll_raised(cx) {
            Poll::Ready(()) => Poll::Ready(Err(cancelled())),
            Poll::Pending => work.as_mut().poll(cx),
        })
        .await
    }
}

enum Settling<T, E> {
    Waiting(oneshot::Receiver<Result<T, E>>),
    Settled(Option<Result<T, E>>),
}

pub struct Outcome<T, E>(Settling<T, E>);

impl<T, E: From<Error>> Outcome<T, E> {
    pub async fn finished(&mut self) {
        if let Settling::Waiting(receiver) = &mut self.0 {
            let outcome = receiver.await.unwrap_or_else(|_| Err(lost().into()));
            self.0 = Settling::Settled(Some(outcome));
        }
    }

    pub fn take(&mut self) -> Option<Result<T, E>> {
        match &mut self.0 {
            Settling::Settled(outcome) => outcome.take(),
            Settling::Waiting(_) => None,
        }
    }
}

pub struct Operation<T, E> {
    canceller: Canceller,
    outcome: Outcome<T, E>,
}

impl<T: Send + 'static, E: From<Error> + Send + 'static> Operation<T, E> {
    pub fn start<F>(
        spawn: impl FnOnce(BoxFuture<'static, ()>) -> Result<(), Error>,
        work: F,
    ) -> Self
    where
        F: Future<Output = Result<T, E>> + Send + 'static,
    {
        let (canceller, mut cancel) = cancellation();
        let (sender, receiver) = oneshot::channel();
        let spawned = spawn(Box::pin(async move {
            let outcome = match cancel.guard(async { Ok(work.await) }).await {
                Ok(outcome) => outcome,
                Err(error) => Err(error.into()),
            };
            let _ = sender.send(outcome);
        }));
        let settling = match spawned {
            Ok(()) => Settling::Waiting(receiver),
            Err(error) => Settling::Settled(Some(Err(error.into()))),
        };
        Self {
            canceller,
            outcome: Outcome(settling),
        }
    }

    pub fn cancel(&self) {
        self.canceller.cancel();
    }

    pub async fn finished(&mut self) {
        self.outcome.finished().await;
    }

    pub fn take(&mut self) -> Option<Result<T, E>> {
        self.outcome.take()
    }

    pub fn into_parts(self) -> (Canceller, Outcome<T, E>) {
        (self.canceller, self.outcome)
    }
}

const OPEN: u8 = 0;
const FINISHED: u8 = 1;
const ABANDONED: u8 = 2;

struct Shared {
    ended: AtomicU8,
    failure: OnceLock<Error>,
}

pub struct RequestBody {
    sender: mpsc::Sender<Vec<u8>>,
    shared: Arc<Shared>,
}

impl RequestBody {
    pub fn new() -> (Self, Body) {
        let (sender, receiver) = mpsc::channel(BODY_CHUNKS_MAX);
        let shared = Arc::new(Shared {
            ended: AtomicU8::new(OPEN),
            failure: OnceLock::new(),
        });
        let chunks = Chunks {
            receiver,
            shared: shared.clone(),
            done: false,
        };
        (Self { sender, shared }, Body::from_stream(chunks))
    }

    pub fn fetch_failure(&self) -> FetchFailure {
        FetchFailure(self.shared.clone())
    }

    pub async fn write(&self, data: Vec<u8>) -> Result<(), Error> {
        if let Some(error) = self.shared.failure.get() {
            return Err(error.clone());
        }
        if self.shared.ended.load(Ordering::Acquire) != OPEN {
            return Err(Error::new(
                ErrorCode::Unsupported,
                "the request body is already finished",
            ));
        }
        if data.is_empty() {
            return Ok(());
        }
        self.sender.send(data).await.map_err(|_| {
            self.shared.failure.get().cloned().unwrap_or_else(|| {
                Error::new(ErrorCode::Cancelled, "the request no longer reads its body")
            })
        })
    }

    pub fn finish(&self) {
        self.end(FINISHED);
    }

    pub fn abandon(&self) {
        self.end(ABANDONED);
    }

    fn end(&self, how: u8) {
        let ended =
            self.shared
                .ended
                .compare_exchange(OPEN, how, Ordering::AcqRel, Ordering::Acquire);
        if ended.is_ok() {
            let wake = self.sender.clone();
            let _ = wake.poll_send(
                &mut Some(Vec::new()),
                &mut Context::from_waker(Waker::noop()),
            );
        }
    }
}

impl Drop for RequestBody {
    fn drop(&mut self) {
        self.abandon();
    }
}

struct Chunks {
    receiver: mpsc::Receiver<Vec<u8>>,
    shared: Arc<Shared>,
    done: bool,
}

impl anon_rpc::Stream for Chunks {
    type Item = Result<Vec<u8>, Error>;

    fn poll_next(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Option<Self::Item>> {
        if self.done {
            return Poll::Ready(None);
        }
        // Bound: each pass takes one queued chunk; only `end` queues an empty one, and it
        // runs once, so a second empty pass cannot follow the first.
        let closed = loop {
            match self.receiver.poll_recv(cx) {
                Poll::Ready(Some(data)) if !data.is_empty() => return Poll::Ready(Some(Ok(data))),
                Poll::Ready(Some(_)) => {}
                Poll::Ready(None) => break true,
                Poll::Pending => break false,
            }
        };
        match self.shared.ended.load(Ordering::Acquire) {
            OPEN if !closed => Poll::Pending,
            FINISHED => {
                self.done = true;
                Poll::Ready(None)
            }
            _ => {
                self.done = true;
                Poll::Ready(Some(Err(Error::new(
                    ErrorCode::NetworkError,
                    "request body stream failed",
                ))))
            }
        }
    }
}

pub struct FetchFailure(Arc<Shared>);

impl FetchFailure {
    pub fn set(&self, error: &Error) {
        let _ = self.0.failure.set(error.clone());
    }
}

pub struct ResponseBody {
    body: Option<Body>,
    failed: Option<Error>,
    cancel: Cancel,
    canceller: Option<Canceller>,
    cancelled: bool,
}

impl ResponseBody {
    pub fn new(body: Body) -> Self {
        let (canceller, cancel) = cancellation();
        Self {
            body: Some(body),
            failed: None,
            cancel,
            canceller: Some(canceller),
            cancelled: false,
        }
    }

    pub fn canceller(&mut self) -> Option<Canceller> {
        self.canceller.take()
    }

    pub fn cancel(&mut self) {
        self.cancelled = true;
        self.body = None;
    }

    pub fn drop_if_cancelled(&mut self, cx: &mut Context<'_>) {
        if !self.cancelled && self.cancel.poll_raised(cx).is_ready() {
            self.cancel();
        }
    }

    pub async fn next(&mut self) -> Result<Option<Vec<u8>>, Error> {
        // Bound: each pass takes one frame of the body, which a peer sends finitely many of
        // before it ends or fails, or ends the read on cancellation.
        loop {
            if self.cancelled || self.cancel.is_raised() {
                self.cancel();
                return Err(cancelled());
            }
            if let Some(error) = &self.failed {
                return Err(error.clone());
            }
            let Some(body) = self.body.as_mut() else {
                return Ok(None);
            };
            match self
                .cancel
                .guard(async { Ok(body.next_chunk().await) })
                .await
            {
                Err(error) => {
                    self.cancel();
                    return Err(error);
                }
                Ok(None) => self.body = None,
                Ok(Some(Err(error))) => {
                    self.body = None;
                    self.failed = Some(error);
                }
                Ok(Some(Ok(data))) if !data.is_empty() => return Ok(Some(data)),
                Ok(Some(Ok(_))) => {}
            }
        }
    }
}
