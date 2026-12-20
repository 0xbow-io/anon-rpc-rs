use std::{
    collections::{HashMap, HashSet},
    future::Future,
    pin::Pin,
    sync::{Arc, Mutex},
    time::Duration,
};

use http::{Request, Response, Uri};
use tokio::{sync::watch, time::Instant};
use tokio_util::sync::CancellationToken;

use crate::{AnonRpcWorker, Body, Error, ErrorCode, RequestFields, Value};

pub(crate) type BoxFuture<'a, T> = Pin<Box<dyn Future<Output = T> + Send + 'a>>;

pub(crate) type Start = Arc<
    dyn Fn(CancellationToken) -> BoxFuture<'static, Result<AnonRpcWorker, Error>> + Send + Sync,
>;

#[derive(Clone, Debug, Default)]
#[non_exhaustive]
pub struct ReplacingOptions {
    pub call_timeout: Option<Duration>,
    pub ready_timeout: Option<Duration>,
}

impl AnonRpcWorker {
    pub fn replacing<F>(start: F, options: ReplacingOptions) -> AnonRpcWorker
    where
        F: Fn() -> AnonRpcWorker + Send + Sync + 'static,
    {
        let Ok(runtime) = tokio::runtime::Handle::try_current() else {
            panic!("AnonRpcWorker::replacing must be called from within a Tokio runtime");
        };
        let start: Start = Arc::new(move |_| {
            let worker = start();
            Box::pin(async move { Ok(worker) })
        });
        AnonRpcWorker::with_replacing(Replacing::new(start, options, runtime))
    }
}

#[derive(Clone)]
pub(crate) struct Replacing {
    inner: Arc<Inner>,
}

struct Inner {
    start: Start,
    options: ReplacingOptions,
    runtime: tokio::runtime::Handle,
    state: Mutex<State>,
}

#[derive(Default)]
struct State {
    current: Option<Arc<Slot>>,
    closed: bool,
}

struct Slot {
    lifetime: CancellationToken,
    worker: Mutex<Option<AnonRpcWorker>>,
    started: watch::Sender<Option<Result<AnonRpcWorker, Error>>>,
    health: Mutex<RouteHealth>,
}

impl Replacing {
    pub(crate) fn new(
        start: Start,
        options: ReplacingOptions,
        runtime: tokio::runtime::Handle,
    ) -> Replacing {
        Replacing {
            inner: Arc::new(Inner {
                start,
                options,
                runtime,
                state: Mutex::default(),
            }),
        }
    }

    pub(crate) fn ready(&self) -> BoxFuture<'_, Result<(), Error>> {
        Box::pin(async move {
            self.slot()?.worker().await?;
            Ok(())
        })
    }

    pub(crate) fn fetch(
        &self,
        request: Request<Body>,
    ) -> BoxFuture<'_, Result<Response<Body>, Error>> {
        Box::pin(async move {
            let slot = self.slot()?;
            let worker = slot.worker().await?;
            worker.check(&request)?;
            let sent = Instant::now();
            let options = &self.inner.options;
            let deadline = options.call_timeout.map(|timeout| sent + timeout);
            let mut call = Call::sent(slot.clone(), host_of(request.uri()), is_keyed(&request));
            match head(worker.fetch(request), deadline).await {
                Some(Ok(response)) => {
                    call.settle(Outcome::Answered);
                    Ok(match deadline {
                        Some(deadline) => response.map(|body| body.until(deadline)),
                        None => response,
                    })
                }
                Some(Err(error)) => {
                    call.settle(Outcome::Failed);
                    if worker.has_ended() {
                        slot.retire();
                    }
                    Err(error)
                }
                None => {
                    call.settle(Outcome::Timeout);
                    Err(Error::new(
                        ErrorCode::Timeout,
                        "the worker did not answer in time",
                    ))
                }
            }
        })
    }

    pub(crate) fn close(&self) {
        let current = {
            let mut state = self.inner.state.lock().expect("replacing lock");
            state.closed = true;
            state.current.take()
        };
        if let Some(slot) = current {
            slot.retire();
        }
    }

    fn slot(&self) -> Result<Arc<Slot>, Error> {
        let mut state = self.inner.state.lock().expect("replacing lock");
        if state.closed {
            return Err(Error::closed());
        }
        if let Some(slot) = &state.current
            && !slot.lifetime.is_cancelled()
        {
            return Ok(slot.clone());
        }
        let slot = self.start();
        state.current = Some(slot.clone());
        Ok(slot)
    }

    fn start(&self) -> Arc<Slot> {
        let slot = Arc::new(Slot {
            lifetime: CancellationToken::new(),
            worker: Mutex::new(None),
            started: watch::Sender::new(None),
            health: Mutex::default(),
        });
        let start = self.inner.start.clone();
        let ready_timeout = self.inner.options.ready_timeout;
        let task = slot.clone();
        self.inner.runtime.spawn(async move {
            let lifetime = task.lifetime.clone();
            let starting = async {
                let worker = start(lifetime.clone()).await?;
                {
                    let mut held = task.worker.lock().expect("slot lock");
                    if lifetime.is_cancelled() {
                        worker.close();
                        return Err(Error::closed());
                    }
                    *held = Some(worker.clone());
                }
                worker.ready().await?;
                Ok(worker)
            };
            let starting = async {
                match ready_timeout {
                    Some(deadline) => tokio::time::timeout(deadline, starting)
                        .await
                        .unwrap_or_else(|_| {
                            Err(Error::new(
                                ErrorCode::Timeout,
                                "the worker did not start in time",
                            ))
                        }),
                    None => starting.await,
                }
            };
            let outcome = tokio::select! {
                biased;
                () = lifetime.cancelled() => Err(Error::closed()),
                outcome = starting => outcome,
            };
            if outcome.is_err() {
                task.retire();
            }
            task.started.send_replace(Some(outcome));
        });
        slot
    }
}

impl Slot {
    async fn worker(&self) -> Result<AnonRpcWorker, Error> {
        let mut started = self.started.subscribe();
        let outcome = started
            .wait_for(Option::is_some)
            .await
            .map_err(|_| Error::closed())?;
        outcome.clone().expect("start settled")
    }

    fn retire(&self) {
        self.lifetime.cancel();
        if let Some(worker) = self.worker.lock().expect("slot lock").take() {
            worker.close();
        }
    }
}

async fn head(
    response: impl Future<Output = Result<Response<Body>, Error>>,
    deadline: Option<Instant>,
) -> Option<Result<Response<Body>, Error>> {
    match deadline {
        Some(deadline) => tokio::time::timeout_at(deadline, response).await.ok(),
        None => Some(response.await),
    }
}

struct Call {
    slot: Arc<Slot>,
    host: String,
    keyed: bool,
    answers_at_send: u64,
    settled: bool,
}

impl Call {
    fn sent(slot: Arc<Slot>, host: String, keyed: bool) -> Call {
        let answers_at_send = if keyed {
            0
        } else {
            slot.health.lock().expect("health lock").sent(&host)
        };
        Call {
            slot,
            host,
            keyed,
            answers_at_send,
            settled: false,
        }
    }

    fn settle(&mut self, outcome: Outcome) {
        self.settled = true;
        if self.keyed {
            return;
        }
        let replace = self.slot.health.lock().expect("health lock").settled(
            &self.host,
            outcome,
            self.answers_at_send,
        );
        if replace {
            self.slot.retire();
        }
    }
}

impl Drop for Call {
    fn drop(&mut self) {
        if !self.settled {
            self.settle(Outcome::Abandoned);
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Outcome {
    Answered,
    Failed,
    Timeout,
    Abandoned,
}

#[derive(Default)]
pub(crate) struct RouteHealth {
    waiting: HashMap<String, usize>,
    failed_hosts: HashSet<String>,
    failures: u32,
    answers: u64,
}

impl RouteHealth {
    pub(crate) fn sent(&mut self, host: &str) -> u64 {
        *self.waiting.entry(host.to_owned()).or_default() += 1;
        self.answers
    }

    pub(crate) fn settled(&mut self, host: &str, outcome: Outcome, answers_at_send: u64) -> bool {
        if let Some(left) = self.waiting.get_mut(host) {
            *left -= 1;
            if *left == 0 {
                self.waiting.remove(host);
            }
        }
        match outcome {
            Outcome::Abandoned => return false,
            Outcome::Answered => {
                self.answers += 1;
                self.failures = 0;
                self.failed_hosts.clear();
                return false;
            }
            Outcome::Failed | Outcome::Timeout => {}
        }
        self.failures += 1;
        self.failed_hosts.insert(host.to_owned());
        if self.failures < if self.answers > 0 { 2 } else { 1 } {
            return false;
        }
        if outcome == Outcome::Timeout && self.answers == answers_at_send {
            return true;
        }
        self.waiting
            .keys()
            .all(|other| self.failed_hosts.contains(other))
    }
}

fn is_keyed(request: &Request<Body>) -> bool {
    request
        .extensions()
        .get::<RequestFields>()
        .and_then(|fields| fields.delivered().ok())
        .is_some_and(|entries| {
            matches!(
                crate::fetch::anon_options(&entries).1,
                Some(Value::String(_))
            )
        })
}

pub(crate) fn host_of(uri: &Uri) -> String {
    match uri.authority() {
        Some(authority) => {
            let authority = authority.as_str();
            authority[authority.rfind('@').map_or(0, |at| at + 1)..].to_ascii_lowercase()
        }
        None => uri.to_string().to_ascii_lowercase(),
    }
}
