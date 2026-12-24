use std::future::Future;
use std::pin::pin;
use std::sync::{Arc, LazyLock};
use std::task::{Context, Poll, Wake, Waker};
use std::thread::{self, Thread};

use anon_rpc::{AnonRpcWorker, BoxFuture, Error, ErrorCode, HostLoop};
use poll_loop::{Net as _, Runtime, RuntimeConfig};

pub(crate) const LOOP_NAME: &str = "anon-rpc-c-abi";
pub(crate) const LOOPS_PREFIX: &str = "anon-rpc-";

static LOOP: LazyLock<Option<Runtime>> = LazyLock::new(|| {
    Runtime::start(RuntimeConfig {
        name: LOOP_NAME.to_owned(),
        storage_dir: None,
    })
    .ok()
});

#[derive(Clone)]
pub(crate) enum Home {
    Worker(HostLoop),
    Host,
}

impl Home {
    pub(crate) fn of(worker: &AnonRpcWorker) -> Home {
        worker.host_loop().map_or(Home::Host, Home::Worker)
    }

    pub(crate) fn spawn(&self, task: BoxFuture<'static, ()>) -> Result<(), Error> {
        match self {
            Home::Worker(host) => host.spawn(task),
            Home::Host => match LOOP.as_ref().map(|runtime| runtime.spawn(task)) {
                Some(Ok(())) => Ok(()),
                Some(Err(_)) => Err(Error::new(
                    ErrorCode::QueueFull,
                    "the library's loop is full",
                )),
                None => Err(Error::new(
                    ErrorCode::Closed,
                    "the library's loop did not start",
                )),
            },
        }
    }
}

pub(crate) fn on_a_loop() -> bool {
    thread::current()
        .name()
        .is_some_and(|name| name.starts_with(LOOPS_PREFIX))
}

pub(crate) struct Parker(pub(crate) Thread);

impl Wake for Parker {
    fn wake(self: Arc<Self>) {
        self.0.unpark();
    }

    fn wake_by_ref(self: &Arc<Self>) {
        self.0.unpark();
    }
}

pub(crate) fn poll_now<F: Future>(future: F) -> Poll<F::Output> {
    pin!(future)
        .as_mut()
        .poll(&mut Context::from_waker(Waker::noop()))
}

pub(crate) fn block_on<F: Future>(future: F) -> F::Output {
    assert!(
        !on_a_loop(),
        "a blocking export never waits on a loop that runs its operation"
    );
    let mut future = pin!(future);
    let waker = Waker::from(Arc::new(Parker(thread::current())));
    let mut context = Context::from_waker(&waker);
    // Bound: a blocking export waits by contract; each pass follows a wake, and the future's end returns.
    loop {
        if let Poll::Ready(output) = future.as_mut().poll(&mut context) {
            return output;
        }
        thread::park();
    }
}
