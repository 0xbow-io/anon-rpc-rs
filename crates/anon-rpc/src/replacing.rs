//! A worker replaced when its route stops carrying calls (SPEC §5.1).
//!
//! A worker keeps the route it picks when it starts. That route can stop
//! carrying calls without the worker failing, and a worker that has failed
//! stays failed. Either way, the only recovery is a new worker, which picks
//! its route again.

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

/// Starts a worker. The token is that worker's lifetime: it is cancelled
/// when the worker is retired or closed.
pub(crate) type Start = Arc<
    dyn Fn(CancellationToken) -> BoxFuture<'static, Result<AnonRpcWorker, Error>> + Send + Sync,
>;

/// Told of a hash refusal before the calls waiting for the worker fail
/// with it.
pub(crate) type Refused = Arc<dyn Fn(&Error) + Send + Sync>;

/// The deadlines of a replacing worker, [`AnonRpcWorker::replacing`].
#[derive(Clone, Debug, Default)]
#[non_exhaustive]
pub struct ReplacingOptions {
    /// How long a call can take once the worker is ready, to the end of its
    /// response body. A call with no response head by then fails with
    /// [`ErrorCode::Timeout`] and counts against the route, as a failed call
    /// does; a body still being read then fails with
    /// [`ErrorCode::Timeout`], and the route counts nothing more. Allow for a
    /// cold route: the first call to a new host can take tens of seconds.
    /// Without it, only calls that fail count, and a route that stops
    /// answering after the worker's first answer is never replaced. A worker
    /// that is not replacing has no call deadline.
    pub call_timeout: Option<Duration>,
    /// How long starting a worker and its `ready` together can take before
    /// the worker is closed and the calls waiting on it fail with
    /// [`ErrorCode::Timeout`]; the next call starts another.
    pub ready_timeout: Option<Duration>,
}

impl AnonRpcWorker {
    /// A worker that runs its calls on a worker from `start`, started at the
    /// first call, and replaces it with a new one from `start` when its
    /// route stops carrying calls, as the anon-rpc specification's
    /// `ReplacingWorker` does (§5.1).
    ///
    /// A call's route is its `anonOptions.isolationKey` (§9.3), or the one
    /// route of calls without a key, since a worker that isolates by key
    /// keeps a route per key. A worker is replaced when a call has failed or
    /// timed out with none on its route answering since (the second such
    /// call, once the worker has answered on any route), and either no call
    /// on its route to another host is still waiting or the call timed out
    /// with no call on its route answering meanwhile. A call that answers
    /// with any status shows its route works; one whose future is dropped,
    /// whose forwarded entries the worker refuses before sending it, or that
    /// fails with a Tor exit failure ([`Error::is_tor_exit_failure`]) under a
    /// key, counts for nothing. Replacing closes the old worker, which fails
    /// the calls still on it with [`ErrorCode::Closed`]. A worker that
    /// fails to start, or is not ready within
    /// [`ready_timeout`](ReplacingOptions::ready_timeout), is closed, and the
    /// next call starts another, unless it refused a specifier that pins a
    /// bundle other than its `expected_worker_hash`: that error then fails
    /// every later call, and no worker starts again, until the replacing
    /// worker is closed.
    ///
    /// No call is sent twice. A host can send a call that failed with a Tor
    /// exit failure again under a new random key (§9.3).
    /// [`accept_log`](Self::accept_log) fails with
    /// [`ErrorCode::Unsupported`]. Clones share one replacing worker;
    /// dropping the last clone closes it.
    ///
    /// # Panics
    ///
    /// Panics when called outside a Tokio runtime.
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
        AnonRpcWorker::with_replacing(Replacing::new(start, options, runtime, None))
    }
}

/// The state of a replacing worker, shared by its clones.
#[derive(Clone)]
pub(crate) struct Replacing {
    inner: Arc<Inner>,
}

struct Inner {
    start: Start,
    refused: Option<Refused>,
    options: ReplacingOptions,
    runtime: tokio::runtime::Handle,
    state: Mutex<State>,
}

#[derive(Default)]
struct State {
    current: Option<Arc<Slot>>,
    closed: bool,
    /// The hash refusal that fails every later call (§5.1).
    refused: Option<Error>,
}

/// One worker of a replacing worker, from its start until it is retired.
struct Slot {
    lifetime: CancellationToken,
    /// The worker once `start` has returned it, to close on retirement.
    worker: Mutex<Option<AnonRpcWorker>>,
    /// The worker once it is ready, or why it did not start.
    started: watch::Sender<Option<Result<AnonRpcWorker, Error>>>,
    health: Mutex<RouteHealth>,
}

impl Replacing {
    pub(crate) fn new(
        start: Start,
        options: ReplacingOptions,
        runtime: tokio::runtime::Handle,
        refused: Option<Refused>,
    ) -> Replacing {
        Replacing {
            inner: Arc::new(Inner {
                start,
                refused,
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
            // Forwarded entries the worker refuses say nothing about its route.
            worker.check(&request)?;
            // The deadline runs from here: waiting for a worker to start is
            // not the route's fault.
            let sent = Instant::now();
            let options = &self.inner.options;
            let deadline = options.call_timeout.map(|timeout| sent + timeout);
            let mut call = Call::sent(slot.clone(), host_of(request.uri()), route_of(&request));
            match head(worker.fetch(request), deadline).await {
                Some(Ok(response)) => {
                    call.settle(Outcome::Answered);
                    Ok(match deadline {
                        Some(deadline) => response.map(|body| body.until(deadline)),
                        None => response,
                    })
                }
                Some(Err(error)) => {
                    call.settle(if error.is_tor_exit_failure() {
                        Outcome::ExitFailure
                    } else {
                        Outcome::Failed
                    });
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

    /// Close the worker in use; pending and later calls fail with `closed`.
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

    /// The worker in use, or a new one when there is none or it was retired.
    fn slot(&self) -> Result<Arc<Slot>, Error> {
        let mut state = self.inner.state.lock().expect("replacing lock");
        if state.closed {
            return Err(Error::closed());
        }
        if let Some(refused) = &state.refused {
            return Err(refused.clone());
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
        let inner = Arc::downgrade(&self.inner);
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
            // The deadline covers `start` as well as `ready`: either may wait.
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
            if let Err(error) = &outcome {
                // A refused hash stays refused: the specifier is not read
                // again until the replacing worker closes.
                if error.is_hash_refusal()
                    && let Some(inner) = inner.upgrade()
                {
                    let mut state = inner.state.lock().expect("replacing lock");
                    if !state.closed {
                        state.refused.get_or_insert_with(|| error.clone());
                    }
                    drop(state);
                    if let Some(refused) = &inner.refused {
                        refused(error);
                    }
                }
                task.retire();
            }
            task.started.send_replace(Some(outcome));
        });
        slot
    }
}

impl Slot {
    /// The worker once it is ready.
    async fn worker(&self) -> Result<AnonRpcWorker, Error> {
        let mut started = self.started.subscribe();
        let outcome = started
            .wait_for(Option::is_some)
            .await
            .map_err(|_| Error::closed())?;
        outcome.clone().expect("start settled")
    }

    /// Close the worker; a replacing worker's next call starts another.
    fn retire(&self) {
        self.lifetime.cancel();
        if let Some(worker) = self.worker.lock().expect("slot lock").take() {
            worker.close();
        }
    }
}

/// The response to `response`, unless `deadline` passes first.
async fn head(
    response: impl Future<Output = Result<Response<Body>, Error>>,
    deadline: Option<Instant>,
) -> Option<Result<Response<Body>, Error>> {
    match deadline {
        Some(deadline) => tokio::time::timeout_at(deadline, response).await.ok(),
        None => Some(response.await),
    }
}

/// A call in flight on a slot. Dropped unsettled, it was abandoned.
struct Call {
    slot: Arc<Slot>,
    host: String,
    route: Option<String>,
    answers_at_send: u64,
    settled: bool,
}

impl Call {
    fn sent(slot: Arc<Slot>, host: String, route: Option<String>) -> Call {
        let answers_at_send = slot
            .health
            .lock()
            .expect("health lock")
            .sent(&host, route.as_deref());
        Call {
            slot,
            host,
            route,
            answers_at_send,
            settled: false,
        }
    }

    fn settle(&mut self, outcome: Outcome) {
        self.settled = true;
        let replace = self.slot.health.lock().expect("health lock").settled(
            &self.host,
            outcome,
            self.answers_at_send,
            self.route.as_deref(),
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

/// How a call ended, for [`RouteHealth`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Outcome {
    /// A response arrived, whatever its status.
    Answered,
    /// The worker's fetch failed.
    Failed,
    /// The worker's fetch failed with a Tor exit failure
    /// ([`Error::is_tor_exit_failure`]): the circuit's exit did not open the
    /// stream.
    ExitFailure,
    /// No response head arrived within the call deadline.
    Timeout,
    /// The caller gave the call up.
    Abandoned,
}

/// Whether one of a worker's routes has stopped carrying calls. A call's
/// route is its `anonOptions.isolationKey` (§9.3), or the one route of calls
/// without a key: a worker that isolates by key keeps a route per key, and
/// one key's route can stop carrying calls while the others answer.
///
/// A route has stopped when a call on it has failed or timed out with none
/// on it answering since (the second such call, once the worker has answered
/// on any route), and either no call on it to another host is still waiting
/// or the call timed out with no call on it answering meanwhile. When one
/// host fails while another might still answer, that endpoint has the
/// problem, and replacing the worker cuts off the calls that work. A route
/// that answered nothing for a whole call deadline has shown that no host
/// still answers.
///
/// An exit failure on a keyed route counts for nothing: the exit failed, not
/// the route, and the host can move the call to a new key, as Tor moves a
/// stream to a new circuit. Without a key it counts as a failure.
#[derive(Default)]
pub(crate) struct RouteHealth {
    routes: HashMap<Option<String>, Route>,
    answered: bool,
}

/// One route's calls since the worker started.
#[derive(Default)]
struct Route {
    waiting: HashMap<String, usize>,
    failed_hosts: HashSet<String>,
    failures: u32,
    answers: u64,
}

impl RouteHealth {
    /// One call to `host` on route `key` has been sent; pass the result to
    /// `settled`.
    pub(crate) fn sent(&mut self, host: &str, key: Option<&str>) -> u64 {
        let route = self.routes.entry(key.map(str::to_owned)).or_default();
        *route.waiting.entry(host.to_owned()).or_default() += 1;
        route.answers
    }

    /// One call has ended; true when the worker must be replaced.
    pub(crate) fn settled(
        &mut self,
        host: &str,
        outcome: Outcome,
        answers_at_send: u64,
        key: Option<&str>,
    ) -> bool {
        let key = key.map(str::to_owned);
        let route = self.routes.entry(key.clone()).or_default();
        if let Some(left) = route.waiting.get_mut(host) {
            *left -= 1;
            if *left == 0 {
                route.waiting.remove(host);
            }
        }
        let keyed = key.is_some();
        let replace = route.judge(host, outcome, keyed, answers_at_send, &mut self.answered);
        // A route with nothing pending and nothing against it holds no state,
        // so one key per call does not grow the map.
        if route.waiting.is_empty() && route.failures == 0 {
            self.routes.remove(&key);
        }
        replace
    }
}

impl Route {
    fn judge(
        &mut self,
        host: &str,
        outcome: Outcome,
        keyed: bool,
        answers_at_send: u64,
        answered: &mut bool,
    ) -> bool {
        match outcome {
            Outcome::Abandoned => return false,
            Outcome::ExitFailure if keyed => return false,
            Outcome::Answered => {
                *answered = true;
                self.answers += 1;
                self.failures = 0;
                self.failed_hosts.clear();
                return false;
            }
            Outcome::Failed | Outcome::Timeout | Outcome::ExitFailure => {}
        }
        self.failures += 1;
        self.failed_hosts.insert(host.to_owned());
        if self.failures < if *answered { 2 } else { 1 } {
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

/// The route `request` goes over: its `anonOptions.isolationKey` when that
/// is a string, and the route of calls without a key otherwise. The worker
/// judges the key.
pub(crate) fn route_of(request: &Request<Body>) -> Option<String> {
    let entries = request
        .extensions()
        .get::<RequestFields>()?
        .delivered()
        .ok()?;
    match crate::fetch::anon_options(&entries).1 {
        Some(Value::String(key)) => Some(key.clone()),
        _ => None,
    }
}

/// The authority of `uri` without its userinfo, in lowercase: what calls to
/// one endpoint share.
pub(crate) fn host_of(uri: &Uri) -> String {
    match uri.authority() {
        Some(authority) => {
            let authority = authority.as_str();
            authority[authority.rfind('@').map_or(0, |at| at + 1)..].to_ascii_lowercase()
        }
        None => uri.to_string().to_ascii_lowercase(),
    }
}
