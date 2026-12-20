use std::future::Future;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::pin::Pin;
use std::sync::LazyLock;
use std::task::{Context, Poll};

use anon_rpc::{BoxFuture, ErrorCode};
use node_api::{Env, JsResult, Promise, Thrown, ToJs};
use poll_loop::{Net as _, Runtime, RuntimeConfig};

const LOOP_NAME: &str = "anon-rpc-node";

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

struct Guarded<F>(Pin<Box<F>>);

impl<F: Future> Future for Guarded<F> {
    type Output = Option<F::Output>;

    fn poll(mut self: Pin<&mut Self>, context: &mut Context<'_>) -> Poll<Self::Output> {
        let work = self.0.as_mut();
        match catch_unwind(AssertUnwindSafe(|| work.poll(context))) {
            Ok(Poll::Ready(output)) => Poll::Ready(Some(output)),
            Ok(Poll::Pending) => Poll::Pending,
            Err(_) => Poll::Ready(None),
        }
    }
}

pub(crate) fn promise<T: ToJs + Send + 'static>(
    env: Env,
    work: impl Future<Output = JsResult<T>> + Send + 'static,
) -> JsResult<Promise> {
    let (deferred, promise) = node_api::deferred(env)?;
    spawn(Box::pin(async move {
        let outcome = Guarded(Box::pin(work)).await.unwrap_or_else(|| {
            Err::<T, Thrown>(crate::reject(
                ErrorCode::InternalError,
                "the add-on panicked",
            ))
        });
        deferred.resolve(outcome);
    }));
    Ok(promise)
}
