use std::future::Future;
use std::pin::pin;
use std::sync::{Arc, LazyLock};
use std::task::{Context, Poll, Wake, Waker};
use std::thread::{self, Thread};

use anon_rpc::{AnonRpcWorker, BoxFuture, Error, ErrorCode, Net};
use poll_loop::{Runtime, RuntimeConfig};

pub(crate) const LOOP_NAME: &str = "anon-rpc-c-abi";
pub(crate) const LOOPS_PREFIX: &str = "anon-rpc-";

static LOOP: LazyLock<Option<Runtime>> = LazyLock::new(|| {
    Runtime::start(RuntimeConfig {
        name: LOOP_NAME.to_owned(),
        storage_dir: None,
    })
    .ok()
});

pub(crate) fn spawn(task: BoxFuture<'static, ()>) {
    if let Some(runtime) = LOOP.as_ref() {
        let _ = runtime.spawn(task);
    }
}

#[derive(Clone)]
pub(crate) enum Home {
    Worker(Arc<dyn Net>),
    Host,
}

impl Home {
    pub(crate) fn of(worker: &AnonRpcWorker) -> Home {
        worker.network_loop().map_or(Home::Host, Home::Worker)
    }

    pub(crate) fn spawn(&self, task: BoxFuture<'static, ()>) -> Result<(), Error> {
        match self {
            Home::Worker(net) => net
                .spawn(task)
                .map_err(|_| Error::new(ErrorCode::QueueFull, "the worker's network loop is full")),
            Home::Host => {
                spawn(task);
                Ok(())
            }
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
