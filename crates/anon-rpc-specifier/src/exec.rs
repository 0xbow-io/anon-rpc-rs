use std::{
    future::{Future, poll_fn},
    pin::pin,
    sync::Arc,
    task::{Context, Poll, Wake, Waker},
    thread::Thread,
};

use poll_loop::Net;

struct Unpark(Thread);

impl Wake for Unpark {
    fn wake(self: Arc<Self>) {
        self.0.unpark();
    }

    fn wake_by_ref(self: &Arc<Self>) {
        self.0.unpark();
    }
}

pub(crate) fn block_on<F: Future>(future: F) -> F::Output {
    let waker = Waker::from(Arc::new(Unpark(std::thread::current())));
    let mut cx = Context::from_waker(&waker);
    let mut future = pin!(future);
    // Bound: every future the binary runs ends at a deadline on the loop's clock, and each pass waits for a wake.
    loop {
        if let Poll::Ready(output) = future.as_mut().poll(&mut cx) {
            return output;
        }
        std::thread::park();
    }
}

pub(crate) async fn within<F: Future>(
    net: &dyn Net,
    timeout_ms: u64,
    work: F,
) -> Option<F::Output> {
    let mut sleep = net.sleep_until_ms(net.now_ms().saturating_add(timeout_ms));
    let mut work = pin!(work);
    poll_fn(|cx| {
        if let Poll::Ready(output) = work.as_mut().poll(cx) {
            return Poll::Ready(Some(output));
        }
        sleep.as_mut().poll(cx).map(|_| None)
    })
    .await
}

pub(crate) async fn sleep_ms(net: &dyn Net, delay_ms: u64) {
    let _ = net
        .sleep_until_ms(net.now_ms().saturating_add(delay_ms))
        .await;
}
