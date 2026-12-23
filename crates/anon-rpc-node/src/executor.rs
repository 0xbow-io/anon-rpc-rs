use std::future::Future;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::pin::Pin;
use std::sync::LazyLock;
use std::task::{Context, Poll};

use anon_rpc::{AnonRpcWorker, BoxFuture, Error, ErrorCode, HostLoop};
use channel::oneshot;
use node_api::{Deferred, Env, JsResult, Promise, Thrown, ToJs};
use poll_loop::{Net as _, Runtime, RuntimeConfig};

const LOOP_NAME: &str = "anon-rpc-node";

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
    Addon,
}

impl Home {
    pub(crate) fn of(worker: &AnonRpcWorker) -> Home {
        worker.host_loop().map_or(Home::Addon, Home::Worker)
    }

    pub(crate) fn spawn(&self, task: BoxFuture<'static, ()>) -> Result<(), Error> {
        match self {
            Home::Worker(host) => host.spawn(task),
            Home::Addon => match LOOP.as_ref().map(|runtime| runtime.spawn(task)) {
                Some(Ok(())) => Ok(()),
                Some(Err(_)) => Err(Error::new(
                    ErrorCode::QueueFull,
                    "the add-on's loop is full",
                )),
                None => Err(Error::new(
                    ErrorCode::Closed,
                    "the add-on's loop did not start",
                )),
            },
        }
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
    home: &Home,
    work: impl Future<Output = JsResult<T>> + Send + 'static,
) -> JsResult<Promise> {
    let (deferred, promise) = node_api::deferred(env)?;
    let (handover, handed) = oneshot::channel::<Deferred>();
    let spawned = home.spawn(Box::pin(async move {
        let Ok(deferred) = handed.await else {
            return;
        };
        let outcome = Guarded(Box::pin(work)).await.unwrap_or_else(|| {
            Err::<T, Thrown>(crate::reject(
                ErrorCode::InternalError,
                "the add-on panicked",
            ))
        });
        deferred.resolve(outcome);
    }));
    match spawned {
        Ok(()) => {
            if let Err(deferred) = handover.send(deferred) {
                deferred.resolve(Err::<T, Thrown>(crate::reject(
                    ErrorCode::InternalError,
                    "the loop dropped the call",
                )));
            }
        }
        Err(error) => deferred.resolve(Err::<T, Thrown>(crate::failure(&error))),
    }
    Ok(promise)
}
