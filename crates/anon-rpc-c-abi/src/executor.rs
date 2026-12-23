use std::future::Future;
use std::pin::pin;
use std::sync::{Arc, LazyLock};
use std::task::{Context, Poll, Wake, Waker};
use std::thread::{self, Thread};

use anon_rpc::BoxFuture;
use poll_loop::{Net as _, Runtime, RuntimeConfig};

pub(crate) const LOOP_NAME: &str = "anon-rpc-c-abi";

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
        thread::current().name() != Some(LOOP_NAME),
        "a blocking export never waits on the loop that runs its operation"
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
