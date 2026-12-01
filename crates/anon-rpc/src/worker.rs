use std::{
    fmt,
    future::Future,
    pin::{Pin, pin},
    sync::{Arc, Mutex, OnceLock},
    task::{Context, Poll},
};

use futures_util::StreamExt as _;
use http::{HeaderMap, HeaderValue, Request, Response, header::USER_AGENT};
use rustls::ClientConfig;
use tokio::sync::watch;
use tokio_util::sync::{CancellationToken, WaitForCancellationFutureOwned};

#[cfg(feature = "tor")]
use crate::TorConfig;
use crate::{
    Body, Error, ErrorCode, LogEntry, RequestFields,
    fetch::{self, Isolation, Pool},
    host::Guest,
    log::LogQueue,
    pool::Group,
    replacing::Replacing,
    tor::{Plain, SharedClient, Tor, TorError},
};

/// An anon-rpc worker's `fetch` for an existing HTTP client: Tor-anonymized
/// from [`AnonRpcWorker::tor`], or served by a sandboxed worker bundle from
/// [`AnonRpcWorker::new`] or [`AnonRpcWorker::from_bundle`].
///
/// Each Tor worker is a separate isolation group: its requests never share a
/// Tor circuit or an HTTP connection with another worker's. Clones share one
/// worker; dropping the last clone closes it, except for a group of a
/// [`WorkerPool`](crate::WorkerPool), which the pool keeps until it closes.
#[derive(Clone)]
pub struct AnonRpcWorker {
    handle: Arc<Handle>,
}

impl fmt::Debug for AnonRpcWorker {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AnonRpcWorker").finish_non_exhaustive()
    }
}

#[cfg(test)]
impl AnonRpcWorker {
    /// Whether a standalone worker's state is still held, as its sandbox
    /// thread holds it until the thread ends.
    pub(crate) fn liveness(&self) -> impl Fn() -> bool + use<> {
        let shared = match &*self.handle {
            Handle::Own(shared) => Arc::downgrade(shared),
            _ => unreachable!("a pooled worker"),
        };
        move || shared.strong_count() > 0
    }
}

enum Handle {
    /// A standalone worker.
    Own(Arc<Shared>),
    /// A worker replaced when its route stops carrying calls (§5.1).
    Replacing(Replacing),
    /// One isolation group of a pool (§5.2).
    Group(Arc<Group>),
}

impl Drop for Handle {
    fn drop(&mut self) {
        match self {
            Handle::Own(shared) => shared.close(),
            Handle::Replacing(replacing) => replacing.close(),
            Handle::Group(_) => {}
        }
    }
}

/// Worker state shared with its background tasks and response bodies.
pub(crate) struct Shared {
    terminated: CancellationToken,
    terminal: OnceLock<Error>,
    ready: watch::Sender<Option<Result<(), Error>>>,
    route: Mutex<Option<Route>>,
    pub(crate) logs: LogQueue,
    pub(crate) pool: Pool,
    pub(crate) isolation: Isolation,
    pub(crate) tls: Arc<ClientConfig>,
    /// The sandboxed guest that serves an embedded worker's fetches.
    guest: Option<Guest>,
}

/// How a ready worker reaches the network.
#[derive(Clone)]
pub(crate) struct Route {
    pub(crate) tor: Arc<dyn Tor>,
    pub(crate) client: Arc<SharedClient>,
    /// TLS with the session cache of the worker, or of the call's isolation
    /// key.
    pub(crate) tls: Arc<ClientConfig>,
    /// A call's isolation key, whose client `tor` and cache `tls` are.
    pub(crate) isolation_key: Option<String>,
}

impl AnonRpcWorker {
    /// Start a worker over an Arti Tor client in this process and begin
    /// bootstrapping in the background. Returns at once.
    ///
    /// # Panics
    ///
    /// Panics when called outside a Tokio runtime.
    #[cfg(feature = "tor")]
    pub fn tor(config: TorConfig) -> AnonRpcWorker {
        if tokio::runtime::Handle::try_current().is_err() {
            panic!("AnonRpcWorker::tor must be called from within a Tokio runtime");
        }
        Self::start(
            async move { SharedClient::for_config(config) },
            fetch::worker_tls(&fetch::TLS),
        )
    }

    /// A worker that connects straight to each origin over TCP, for other
    /// crates' hermetic tests. It is never anonymous.
    #[cfg(feature = "test-route")]
    #[doc(hidden)]
    pub fn direct_for_tests() -> AnonRpcWorker {
        Self::start(
            async {
                Ok(SharedClient::new(Arc::new(Plain {
                    allow_private: true,
                })))
            },
            fetch::worker_tls(&fetch::TLS),
        )
    }

    /// A worker over the plain network, for the worker host's requests,
    /// which keeps no log. Unless `allow_private` is set, it reaches only
    /// globally routable addresses.
    pub(crate) fn plain(allow_private: bool) -> AnonRpcWorker {
        let shared = Shared::new(fetch::worker_tls(&fetch::TLS), None);
        shared.logs.close(Error::closed());
        let client = SharedClient::new(Arc::new(Plain { allow_private }));
        tokio::spawn(shared.clone().boot(async { Ok(client) }));
        Self::with_shared(shared)
    }

    #[cfg(any(feature = "tor", feature = "test-route", test))]
    pub(crate) fn start<F>(client: F, tls: Arc<ClientConfig>) -> AnonRpcWorker
    where
        F: Future<Output = Result<Arc<SharedClient>, Error>> + Send + 'static,
    {
        let shared = Shared::new(tls, None);
        tokio::spawn(shared.clone().boot(client));
        Self::with_shared(shared)
    }

    pub(crate) fn with_shared(shared: Arc<Shared>) -> AnonRpcWorker {
        AnonRpcWorker {
            handle: Arc::new(Handle::Own(shared)),
        }
    }

    pub(crate) fn with_replacing(replacing: Replacing) -> AnonRpcWorker {
        AnonRpcWorker {
            handle: Arc::new(Handle::Replacing(replacing)),
        }
    }

    pub(crate) fn with_group(group: Arc<Group>) -> AnonRpcWorker {
        AnonRpcWorker {
            handle: Arc::new(Handle::Group(group)),
        }
    }

    /// Wait until the worker is ready for traffic: until Tor has bootstrapped,
    /// or an embedded worker has called `signalReady()`. After a failure every
    /// caller receives the same error.
    ///
    /// A replacing worker or a pool group starts a worker if none is in use,
    /// and fails with the error a call waiting for that worker receives.
    pub async fn ready(&self) -> Result<(), Error> {
        match &*self.handle {
            Handle::Own(shared) => shared.ready().await,
            Handle::Replacing(replacing) => replacing.ready().await,
            Handle::Group(group) => group.ready().await,
        }
    }

    /// Send `request` and return the response once its headers arrive, with
    /// a body that streams the rest.
    ///
    /// A Tor worker sends it over Tor: a call made before the worker is ready
    /// waits for it, and redirects follow the [`Redirect`](crate::Redirect)
    /// extension on the request. An embedded worker queues it as a call for
    /// the worker, which can accept it before it is ready. Dropping the
    /// returned future cancels the transfer.
    ///
    /// The request goes with one `user-agent` header, its value empty, after
    /// its other headers, in place of any it has (SPEC §9.1).
    pub async fn fetch(&self, mut request: Request<Body>) -> Result<Response<Body>, Error> {
        let shared = match &*self.handle {
            Handle::Own(shared) => shared,
            Handle::Replacing(replacing) => return replacing.fetch(request).await,
            Handle::Group(group) => return group.fetch(request).await,
        };
        empty_user_agent(request.headers_mut());
        let response = async {
            match &shared.guest {
                Some(guest) => guest.fetch(shared, request).await,
                None => fetch::fetch(shared, request).await,
            }
        };
        tokio::select! {
            biased;
            () = shared.terminated.cancelled() => Err(shared.terminal_error()),
            response = response => response,
        }
    }

    /// Whether this worker has failed or closed, so a call on it can only
    /// fail.
    pub(crate) fn has_ended(&self) -> bool {
        match &*self.handle {
            Handle::Own(shared) => shared.terminated.is_cancelled(),
            Handle::Replacing(_) | Handle::Group(_) => false,
        }
    }

    /// End this worker with `error`, as a failed worker ends.
    #[cfg(test)]
    pub(crate) fn fail_for_tests(&self, error: Error) {
        if let Handle::Own(shared) = &*self.handle {
            shared.fail(error);
        }
    }

    /// The isolation keys this worker's calls have been made under.
    #[cfg(test)]
    pub(crate) fn isolation_keys(&self) -> Vec<String> {
        match &*self.handle {
            Handle::Own(shared) => shared.isolation.keys(),
            Handle::Replacing(_) | Handle::Group(_) => Vec::new(),
        }
    }

    /// Why this worker would refuse `request`'s forwarded entries (SPEC §9.1)
    /// or `anonOptions` (§9.3) before sending anything. A replacing worker or
    /// a pool group leaves the check to its worker.
    pub(crate) fn check(&self, request: &Request<Body>) -> Result<(), Error> {
        let Some(fields) = request.extensions().get::<RequestFields>() else {
            return Ok(());
        };
        match &*self.handle {
            Handle::Own(shared) if shared.guest.is_some() => fields.delivered().map(drop),
            Handle::Own(_) => fetch::isolation_key(Some(fields)).map(drop),
            Handle::Replacing(_) | Handle::Group(_) => Ok(()),
        }
    }

    /// The next log entry, waiting for one if none is retained.
    ///
    /// Up to 1,000 undelivered entries are retained, the oldest dropped
    /// first. Until the first call, each entry is also emitted as a
    /// `tracing` event with target `anon_rpc`. After the worker fails or
    /// closes, retained entries are still delivered; then the call fails with
    /// the failure or [`ErrorCode::Closed`](crate::ErrorCode::Closed).
    ///
    /// A replacing worker or a pool group has no log of its own and fails
    /// with [`ErrorCode::Unsupported`].
    pub async fn accept_log(&self) -> Result<LogEntry, Error> {
        match &*self.handle {
            Handle::Own(shared) => shared.logs.take().await,
            Handle::Replacing(_) | Handle::Group(_) => Err(Error::new(
                ErrorCode::Unsupported,
                "a replacing worker has no log of its own",
            )),
        }
    }

    /// Close the worker: no new fetches are admitted, and in-flight fetches
    /// and unread response bodies fail with
    /// [`ErrorCode::Closed`](crate::ErrorCode::Closed). Closing twice has no
    /// further effect.
    ///
    /// Closing a pool group frees its place in the pool's budget.
    pub fn close(&self) {
        match &*self.handle {
            Handle::Own(shared) => shared.close(),
            Handle::Replacing(replacing) => replacing.close(),
            Handle::Group(group) => group.close(),
        }
    }
}

/// Replace every `user-agent` header in `headers` with one, its value empty,
/// after the others, which keep their order.
fn empty_user_agent(headers: &mut HeaderMap) {
    if headers.contains_key(USER_AGENT) {
        let mut name = None;
        for (next, value) in std::mem::take(headers) {
            if next.is_some() {
                name = next;
            }
            let name = name.clone().expect("the first header has a name");
            if name != USER_AGENT {
                headers.append(name, value);
            }
        }
    }
    headers.append(USER_AGENT, HeaderValue::from_static(""));
}

/// [`AnonRpcWorker::fetch`] as a `tower` service, for clients that take one.
/// The service is always ready.
impl tower_service::Service<Request<Body>> for AnonRpcWorker {
    type Response = Response<Body>;
    type Error = Error;
    type Future = Pin<Box<dyn Future<Output = Result<Response<Body>, Error>> + Send>>;

    fn poll_ready(&mut self, _cx: &mut Context<'_>) -> Poll<Result<(), Error>> {
        Poll::Ready(Ok(()))
    }

    fn call(&mut self, request: Request<Body>) -> Self::Future {
        let worker = self.clone();
        Box::pin(async move { worker.fetch(request).await })
    }
}

impl Shared {
    pub(crate) fn new(tls: Arc<ClientConfig>, guest: Option<Guest>) -> Arc<Self> {
        Arc::new(Shared {
            terminated: CancellationToken::new(),
            terminal: OnceLock::new(),
            ready: watch::Sender::new(None),
            route: Mutex::new(None),
            logs: LogQueue::new(),
            pool: Pool::default(),
            isolation: Isolation::default(),
            tls,
            guest,
        })
    }

    async fn boot<F>(self: Arc<Self>, client: F)
    where
        F: Future<Output = Result<Arc<SharedClient>, Error>>,
    {
        let terminated = self.terminated.clone();
        tokio::select! {
            () = terminated.cancelled() => {}
            result = self.bootstrap(client) => match result {
                Ok(route) => {
                    // `terminate` records the error before it clears the
                    // route, so checking under the lock never leaves a route
                    // behind on a terminated worker.
                    let mut slot = self.route.lock().expect("route lock");
                    if self.terminal.get().is_some() {
                        return;
                    }
                    *slot = Some(route);
                    drop(slot);
                    self.settle(Ok(()));
                    self.logs.push(LogEntry::info("Tor is ready"));
                }
                Err(error) => self.fail(error),
            },
        }
    }

    async fn bootstrap<F>(self: &Arc<Self>, client: F) -> Result<Route, Error>
    where
        F: Future<Output = Result<Arc<SharedClient>, Error>>,
    {
        let client = client.await?;
        client.register(self);
        let mut recovered = false;
        loop {
            let base = client.tor().map_err(|error| client.error(error))?;
            let tor = base.isolated();
            match self.bootstrap_tor(&tor).await {
                Ok(()) => {
                    return Ok(Route {
                        tor,
                        tls: self.tls.clone(),
                        client,
                        isolation_key: None,
                    });
                }
                // Arti could not load the client's state: move it aside and
                // bootstrap a new client once more.
                Err(error) if error.corrupted() && !recovered => {
                    drop(tor);
                    recovered = true;
                    let Some(moves) = client.recover(base) else {
                        return Err(client.error(error));
                    };
                    for moved in moves {
                        self.logs.push(LogEntry::warn(moved));
                    }
                }
                Err(error) => return Err(client.error(error)),
            }
        }
    }

    /// Bootstrap `tor`, logging its status as it changes.
    async fn bootstrap_tor(&self, tor: &Arc<dyn Tor>) -> Result<(), TorError> {
        let mut events = tor.bootstrap_events();
        let mut bootstrap = pin!(tor.bootstrap());
        let mut last = None;
        loop {
            tokio::select! {
                result = &mut bootstrap => break result,
                Some(status) = events.next() => {
                    let status = status?;
                    if last.as_ref() != Some(&status) {
                        self.logs.push(LogEntry::info(format!("Tor bootstrap: {status}")));
                        last = Some(status);
                    }
                }
            }
        }
    }

    pub(crate) async fn ready(&self) -> Result<(), Error> {
        let mut ready = self.ready.subscribe();
        let state = ready
            .wait_for(Option::is_some)
            .await
            .map_err(|_| Error::closed())?;
        state.clone().expect("readiness settled")
    }

    /// The route to the network, once the worker is ready.
    pub(crate) async fn route(&self) -> Result<Route, Error> {
        self.ready().await?;
        self.route
            .lock()
            .expect("route lock")
            .clone()
            .ok_or_else(|| self.terminal_error())
    }

    pub(crate) fn termination(self: &Arc<Self>) -> Termination {
        Termination {
            shared: self.clone(),
            cancelled: Box::pin(self.terminated.clone().cancelled_owned()),
        }
    }

    pub(crate) fn terminated(&self) -> &CancellationToken {
        &self.terminated
    }

    pub(crate) fn terminal_error(&self) -> Error {
        self.terminal.get().cloned().unwrap_or_else(Error::closed)
    }

    fn close(&self) {
        self.terminate(Error::closed(), LogEntry::info("worker closed"));
    }

    /// End the worker with `error`; pending and later calls fail with it.
    pub(crate) fn fail(&self, error: Error) {
        let entry = LogEntry::error(format!("worker failed: {error}"));
        self.terminate(error, entry);
    }

    fn terminate(&self, error: Error, entry: LogEntry) {
        if self.terminal.set(error.clone()).is_err() {
            return;
        }
        self.logs.push(entry);
        self.logs.close(error.clone());
        self.settle(Err(error));
        self.route.lock().expect("route lock").take();
        self.pool.clear();
        self.isolation.clear();
        self.terminated.cancel();
    }

    /// Record the outcome of starting, unless one is already recorded.
    pub(crate) fn settle(&self, outcome: Result<(), Error>) {
        self.ready.send_if_modified(|ready| {
            let pending = ready.is_none();
            if pending {
                *ready = Some(outcome);
            }
            pending
        });
    }
}

/// Resolves with the worker's terminal error once it fails or closes.
pub(crate) struct Termination {
    shared: Arc<Shared>,
    cancelled: Pin<Box<WaitForCancellationFutureOwned>>,
}

impl Termination {
    pub(crate) fn poll(&mut self, cx: &mut Context<'_>) -> Option<Error> {
        match self.cancelled.as_mut().poll(cx) {
            Poll::Ready(()) => Some(self.shared.terminal_error()),
            Poll::Pending => None,
        }
    }
}
