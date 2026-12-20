use std::{
    collections::BTreeMap,
    fmt,
    future::{Future, poll_fn},
    pin::{Pin, pin},
    sync::Arc,
    task::{Context, Poll, Waker},
};

use channel::{mpsc, oneshot};
use http_url::Url;
use poll_loop::{BoxFuture, Net};
use tls_stream::TlsConfig;

#[cfg(feature = "tor")]
use crate::TorConfig;
use crate::{
    Error, ErrorCode, LogEntry, Request, Response,
    client::Conn,
    fetch::{self, Inner, Job, Route},
    log::{Logs, Retained, Taker},
    pool::Group,
    replacing::Replacing,
    tor::{Plain, SharedClient, Tor, TorError, next_event, offer},
};

pub(crate) const MAILBOX_MAX: u32 = 64;
pub(crate) const INNER_MAX: u32 = 256;
pub(crate) const PENDING_MAX: usize = 512;
pub(crate) const TASKS_MAX: usize = 896;
pub(crate) const IDLE_MAX: usize = 64;
pub(crate) const IDLE_AGE_MS: u64 = 15_000;
pub(crate) const ISOLATION_KEYS_MAX: usize = 4096;
pub(crate) const BOOTSTRAP_EVENTS_MAX: u32 = 1 << 20;

const _: () = assert!(TASKS_MAX + 64 <= poll_loop::TASKS_MAX as usize);
const _: () = assert!(PENDING_MAX <= TASKS_MAX);

#[derive(Clone)]
pub struct AnonRpcWorker {
    handle: Arc<Handle>,
}

impl fmt::Debug for AnonRpcWorker {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AnonRpcWorker").finish_non_exhaustive()
    }
}

enum Handle {
    Own(Own),
    Replacing(Replacing),
    Group(Arc<Group>),
    Failed(Error),
}

impl Drop for Handle {
    fn drop(&mut self) {
        match self {
            Handle::Own(own) => own.close(),
            Handle::Replacing(replacing) => replacing.close(),
            Handle::Group(_) | Handle::Failed(_) => {}
        }
    }
}

pub(crate) struct Own {
    mailbox: mpsc::Sender<Command>,
    closer: mpsc::Sender<Error>,
}

pub(crate) enum Command {
    Ready(oneshot::Sender<Result<(), Error>>),
    Fetch(Request, oneshot::Sender<Result<Response, Error>>),
    Log(Taker),
    Ended(oneshot::Sender<bool>),
    #[cfg(feature = "test-route")]
    Keys(oneshot::Sender<Vec<String>>),
}

pub(crate) type Pending<'a, T> = Pin<Box<dyn Future<Output = Result<T, Error>> + Send + 'a>>;

pub(crate) type ClientStart = BoxFuture<Result<(SharedClient, Vec<String>), Error>>;

#[derive(Clone)]
pub struct TlsRoots(Arc<TlsConfig>);

impl TlsRoots {
    pub fn mozilla() -> Result<TlsRoots, Error> {
        TlsConfig::mozilla()
            .map(TlsRoots)
            .map_err(|_| roots_error())
    }

    pub fn from_der_roots(bundle: &[u8]) -> Result<TlsRoots, Error> {
        TlsConfig::from_der_roots(bundle)
            .map(TlsRoots)
            .map_err(|_| roots_error())
    }
}

impl fmt::Debug for TlsRoots {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TlsRoots").finish_non_exhaustive()
    }
}

fn roots_error() -> Error {
    Error::new(ErrorCode::InternalError, "cannot load the TLS roots")
}

impl AnonRpcWorker {
    #[cfg(feature = "tor")]
    pub fn tor(config: TorConfig) -> AnonRpcWorker {
        match TlsRoots::mozilla() {
            Ok(roots) => AnonRpcWorker::tor_with_roots(config, &roots),
            Err(error) => AnonRpcWorker::failed(error),
        }
    }

    #[cfg(feature = "tor")]
    pub fn tor_with_roots(config: TorConfig, roots: &TlsRoots) -> AnonRpcWorker {
        AnonRpcWorker::on_runtime("anon-rpc-tor-worker", true, roots, move |_net| {
            Box::pin(crate::tor::for_config(config))
        })
    }

    #[cfg(feature = "test-route")]
    #[doc(hidden)]
    pub fn for_tests(
        tor: Arc<dyn Tor>,
        net: Option<Arc<dyn Net>>,
        roots: Option<&TlsRoots>,
    ) -> AnonRpcWorker {
        let config = poll_loop::RuntimeConfig {
            name: "anon-rpc-test-worker".to_owned(),
            storage_dir: None,
        };
        let net: Arc<dyn Net> = if let Some(net) = net {
            net
        } else if let Ok(runtime) = poll_loop::Runtime::start(config) {
            Arc::new(runtime)
        } else {
            return AnonRpcWorker::failed(Error::new(
                ErrorCode::InternalError,
                "cannot start the worker's network thread",
            ));
        };
        let roots = match roots.cloned().map_or_else(TlsRoots::mozilla, Ok) {
            Ok(roots) => roots,
            Err(error) => return AnonRpcWorker::failed(error),
        };
        let shared = SharedClient::fixed(tor, &*net);
        let client: ClientStart = Box::pin(async move { Ok((shared?, Vec::new())) });
        AnonRpcWorker::spawn(&net, client, true, &roots)
    }

    #[cfg(feature = "test-route")]
    #[doc(hidden)]
    pub fn direct_for_tests() -> AnonRpcWorker {
        AnonRpcWorker::with_mozilla("anon-rpc-test-worker", true, |net| {
            Box::pin(async move { plain_client(&net, true) })
        })
    }

    pub(crate) fn plain(allow_private: bool) -> AnonRpcWorker {
        AnonRpcWorker::with_mozilla("anon-rpc-plain-worker", false, move |net| {
            Box::pin(async move { plain_client(&net, allow_private) })
        })
    }

    fn with_mozilla(
        name: &str,
        logs_open: bool,
        client: impl FnOnce(Arc<dyn Net>) -> ClientStart,
    ) -> AnonRpcWorker {
        match TlsRoots::mozilla() {
            Ok(roots) => AnonRpcWorker::on_runtime(name, logs_open, &roots, client),
            Err(error) => AnonRpcWorker::failed(error),
        }
    }

    fn on_runtime(
        name: &str,
        logs_open: bool,
        roots: &TlsRoots,
        client: impl FnOnce(Arc<dyn Net>) -> ClientStart,
    ) -> AnonRpcWorker {
        let config = poll_loop::RuntimeConfig {
            name: name.to_owned(),
            storage_dir: None,
        };
        match poll_loop::Runtime::start(config) {
            Ok(runtime) => {
                let net: Arc<dyn Net> = Arc::new(runtime);
                AnonRpcWorker::spawn(&net, client(net.clone()), logs_open, roots)
            }
            Err(_) => AnonRpcWorker::failed(Error::new(
                ErrorCode::InternalError,
                "cannot start the worker's network thread",
            )),
        }
    }

    fn spawn(
        net: &Arc<dyn Net>,
        client: ClientStart,
        logs_open: bool,
        roots: &TlsRoots,
    ) -> AnonRpcWorker {
        let tls = Arc::clone(&roots.0);
        let (mailbox, commands) = mpsc::channel(MAILBOX_MAX);
        let (closer, close_queue) = mpsc::channel(1);
        let (inner, inners) = mpsc::channel(INNER_MAX);
        let (boot_term, term) = oneshot::channel();
        let context = fetch::Context {
            net: net.clone(),
            tls,
            inner: inner.clone(),
        };
        let mut worker = Worker::new(context);
        if !logs_open {
            worker.logs.close(Error::closed());
        }
        worker.terms.push(boot_term);
        let boot = boot(client, inner, closer.clone(), term);
        let channels = Channels {
            commands,
            closes: close_queue,
            inners,
        };
        let started = net
            .spawn(Box::pin(worker.run(channels)))
            .and_then(|()| net.spawn(Box::pin(boot)));
        if started.is_err() {
            return AnonRpcWorker::failed(Error::new(
                ErrorCode::QueueFull,
                "the network loop is full",
            ));
        }
        AnonRpcWorker::with_handle(Handle::Own(Own { mailbox, closer }))
    }

    fn failed(error: Error) -> AnonRpcWorker {
        AnonRpcWorker::with_handle(Handle::Failed(error))
    }

    fn with_handle(handle: Handle) -> AnonRpcWorker {
        AnonRpcWorker {
            handle: Arc::new(handle),
        }
    }

    pub(crate) fn same(&self, other: &AnonRpcWorker) -> bool {
        Arc::ptr_eq(&self.handle, &other.handle)
    }

    pub(crate) fn with_replacing(replacing: Replacing) -> AnonRpcWorker {
        AnonRpcWorker::with_handle(Handle::Replacing(replacing))
    }

    pub(crate) fn with_group(group: Arc<Group>) -> AnonRpcWorker {
        AnonRpcWorker::with_handle(Handle::Group(group))
    }

    pub async fn ready(&self) -> Result<(), Error> {
        match &*self.handle {
            Handle::Own(own) => own.ask(Command::Ready).await?,
            Handle::Replacing(replacing) => replacing.ready().await,
            Handle::Group(group) => group.ready().await,
            Handle::Failed(error) => Err(error.clone()),
        }
    }

    pub async fn fetch(&self, request: Request) -> Result<Response, Error> {
        if let Handle::Own(own) = &*self.handle {
            return own.fetch(request).await;
        }
        self.fetching(request).await
    }

    pub(crate) fn fetching(&self, request: Request) -> Pending<'_, Response> {
        Box::pin(async move {
            match &*self.handle {
                Handle::Own(own) => own.fetch(request).await,
                Handle::Replacing(replacing) => replacing.fetch(request).await,
                Handle::Group(group) => group.fetch(request).await,
                Handle::Failed(error) => Err(error.clone()),
            }
        })
    }

    pub async fn accept_log(&self) -> Result<LogEntry, Error> {
        match &*self.handle {
            Handle::Own(own) => own.ask(Command::Log).await?,
            Handle::Replacing(_) | Handle::Group(_) => Err(Error::new(
                ErrorCode::Unsupported,
                "a replacing worker has no log of its own",
            )),
            Handle::Failed(error) => Err(error.clone()),
        }
    }

    pub fn close(&self) {
        match &*self.handle {
            Handle::Own(own) => own.close(),
            Handle::Replacing(replacing) => replacing.close(),
            Handle::Group(group) => group.close(),
            Handle::Failed(_) => {}
        }
    }

    pub(crate) async fn has_ended(&self) -> bool {
        match &*self.handle {
            Handle::Own(own) => own.ask(Command::Ended).await.unwrap_or(true),
            Handle::Replacing(_) | Handle::Group(_) => false,
            Handle::Failed(_) => true,
        }
    }

    pub(crate) fn check(&self, request: &Request) -> Result<(), Error> {
        match &*self.handle {
            Handle::Own(_) => fetch::isolation_key(request.fields.as_ref()).map(drop),
            Handle::Replacing(_) | Handle::Group(_) | Handle::Failed(_) => Ok(()),
        }
    }

    #[cfg(feature = "test-route")]
    #[doc(hidden)]
    pub async fn isolation_keys_for_tests(&self) -> Vec<String> {
        match &*self.handle {
            Handle::Own(own) => own.ask(Command::Keys).await.unwrap_or_default(),
            Handle::Replacing(_) | Handle::Group(_) | Handle::Failed(_) => Vec::new(),
        }
    }

    #[cfg(feature = "test-route")]
    #[doc(hidden)]
    pub fn fail_for_tests(&self, error: Error) {
        if let Handle::Own(own) = &*self.handle {
            offer(&own.closer, error);
        }
    }
}

impl Own {
    async fn fetch(&self, mut request: Request) -> Result<Response, Error> {
        empty_user_agent(&mut request.headers)?;
        self.ask(|reply| Command::Fetch(request, reply)).await?
    }

    async fn ask<T>(
        &self,
        command: impl FnOnce(oneshot::Sender<T>) -> Command,
    ) -> Result<T, Error> {
        let (reply, answer) = oneshot::channel();
        self.mailbox
            .send(command(reply))
            .await
            .map_err(|_| Error::closed())?;
        answer.await.map_err(|_| Error::closed())
    }

    fn close(&self) {
        offer(&self.closer, Error::closed());
    }
}

fn plain_client(
    net: &Arc<dyn Net>,
    allow_private: bool,
) -> Result<(SharedClient, Vec<String>), Error> {
    let plain = Arc::new(Plain {
        net: net.clone(),
        allow_private,
    });
    Ok((SharedClient::fixed(plain, &**net)?, Vec::new()))
}

fn empty_user_agent(headers: &mut crate::Headers) -> Result<(), Error> {
    headers.remove("user-agent");
    headers.append_bytes("user-agent", &[])
}

pub(crate) fn is_canceled<T>(sender: &mut oneshot::Sender<T>) -> bool {
    let mut cx = Context::from_waker(Waker::noop());
    sender.poll_canceled(&mut cx).is_ready()
}

async fn boot(
    client: ClientStart,
    inner: mpsc::Sender<Inner>,
    closer: mpsc::Sender<Error>,
    mut term: oneshot::Receiver<Error>,
) {
    let booted =
        crate::client::guarded(bootstrap(client, &inner, closer), &mut term, |_| false).await;
    if let Ok(booted) = booted {
        let _ = inner.send(Inner::Booted(booted)).await;
    }
}

async fn bootstrap(
    client: ClientStart,
    inner: &mpsc::Sender<Inner>,
    closer: mpsc::Sender<Error>,
) -> Result<Route, Error> {
    let (client, moves) = client.await?;
    for moved in moves {
        let _ = inner.send(Inner::Note(LogEntry::warn(moved))).await;
    }
    client.register(closer).await;
    let mut recovered = false;
    // Bound: the second turn comes only after a recovery, which runs once.
    loop {
        let base = match client.tor().await {
            Ok(base) => base,
            Err(error) => return Err(client.error(error).await),
        };
        let tor = base.isolated();
        match bootstrap_tor(&tor, inner).await {
            Ok(()) => {
                return Ok(Route {
                    tor,
                    client,
                    key: None,
                });
            }
            Err(error) if error.corrupted() && !recovered => {
                drop(tor);
                recovered = true;
                let Some(moves) = client.recover(base).await else {
                    return Err(client.error(error).await);
                };
                for moved in moves {
                    let _ = inner.send(Inner::Note(LogEntry::warn(moved))).await;
                }
            }
            Err(error) => return Err(client.error(error).await),
        }
    }
}

async fn bootstrap_tor(tor: &Arc<dyn Tor>, inner: &mpsc::Sender<Inner>) -> Result<(), TorError> {
    let mut events = tor.bootstrap_events();
    let mut bootstrap = pin!(tor.bootstrap());
    let mut last: Option<String> = None;
    for _ in 0..BOOTSTRAP_EVENTS_MAX {
        let mut next = pin!(next_event(&mut events));
        let step = poll_fn(|cx| {
            if let Poll::Ready(done) = bootstrap.as_mut().poll(cx) {
                return Poll::Ready(Step::Done(done));
            }
            next.as_mut().poll(cx).map(Step::Event)
        })
        .await;
        match step {
            Step::Done(done) => return done,
            Step::Event(Some(status)) => {
                let status = status?;
                if last.as_ref() != Some(&status) {
                    let entry = LogEntry::info(format!("Tor bootstrap: {status}"));
                    let _ = inner.send(Inner::Note(entry)).await;
                    last = Some(status);
                }
            }
            Step::Event(None) => return bootstrap.await,
        }
    }
    bootstrap.await
}

enum Step {
    Done(Result<(), TorError>),
    Event(Option<Result<String, TorError>>),
}

struct Channels {
    commands: mpsc::Receiver<Command>,
    closes: mpsc::Receiver<Error>,
    inners: mpsc::Receiver<Inner>,
}

enum Event {
    Close(Error),
    Inner(Inner),
    Command(Command),
    Gone,
}

impl Channels {
    async fn next(&mut self) -> Event {
        poll_fn(|cx| {
            if let Poll::Ready(Some(error)) = self.closes.poll_recv(cx) {
                return Poll::Ready(Event::Close(error));
            }
            if let Poll::Ready(Some(inner)) = self.inners.poll_recv(cx) {
                return Poll::Ready(Event::Inner(inner));
            }
            match self.commands.poll_recv(cx) {
                Poll::Ready(Some(command)) => Poll::Ready(Event::Command(command)),
                Poll::Ready(None) => Poll::Ready(Event::Gone),
                Poll::Pending => Poll::Pending,
            }
        })
        .await
    }
}

enum State {
    Booting,
    Ready(Route),
    Ended(Error),
}

struct Worker {
    context: fetch::Context,
    state: State,
    waiters: Vec<oneshot::Sender<Result<(), Error>>>,
    pending: Vec<(Request, oneshot::Sender<Result<Response, Error>>)>,
    logs: Logs,
    idle: Vec<Conn>,
    keys: BTreeMap<String, Arc<dyn Tor>>,
    terms: Vec<oneshot::Sender<Error>>,
}

impl Worker {
    fn new(context: fetch::Context) -> Worker {
        Worker {
            context,
            state: State::Booting,
            waiters: Vec::new(),
            pending: Vec::new(),
            logs: Logs::default(),
            idle: Vec::new(),
            keys: BTreeMap::new(),
            terms: Vec::new(),
        }
    }

    async fn run(mut self, mut channels: Channels) {
        // Bound: each turn handles one event, and the loop ends when every handle is gone.
        loop {
            match channels.next().await {
                Event::Close(error) => self.close(error),
                Event::Inner(inner) => self.inner(inner),
                Event::Command(command) => self.command(command),
                Event::Gone => break,
            }
        }
        self.terminate(Error::closed(), LogEntry::info("worker closed"));
    }

    fn close(&mut self, error: Error) {
        if error.code() == ErrorCode::Closed {
            self.terminate(error, LogEntry::info("worker closed"));
        } else {
            let entry = LogEntry::error(format!("worker failed: {error}"));
            self.terminate(error, entry);
        }
    }

    fn inner(&mut self, inner: Inner) {
        match inner {
            Inner::Booted(Ok(route)) => {
                if !matches!(self.state, State::Booting) {
                    return;
                }
                self.state = State::Ready(route);
                for waiter in self.waiters.drain(..) {
                    let _ = waiter.send(Ok(()));
                }
                self.logs.push(LogEntry::info("Tor is ready"));
                for (request, reply) in std::mem::take(&mut self.pending) {
                    self.dispatch(request, reply);
                }
            }
            Inner::Booted(Err(error)) => self.close(error),
            Inner::Checkout(url, key, reply) => {
                let _ = reply.send(self.checkout(&url, key.as_deref()));
            }
            Inner::Checkin(conn) => self.checkin(conn),
            Inner::Note(entry) => self.logs.push(entry),
            Inner::Span(component, elapsed_ms) => {
                self.logs.retain(Retained::Span(component, elapsed_ms));
            }
        }
    }

    fn command(&mut self, command: Command) {
        match command {
            Command::Ready(reply) => match &self.state {
                State::Booting if self.waiters.len() < PENDING_MAX => self.waiters.push(reply),
                State::Booting => {
                    let _ = reply.send(Err(queue_full()));
                }
                State::Ready(_) => {
                    let _ = reply.send(Ok(()));
                }
                State::Ended(error) => {
                    let _ = reply.send(Err(error.clone()));
                }
            },
            Command::Fetch(request, reply) => self.fetch(request, reply),
            Command::Log(taker) => self.logs.take(taker),
            Command::Ended(reply) => {
                let _ = reply.send(matches!(self.state, State::Ended(_)));
            }
            #[cfg(feature = "test-route")]
            Command::Keys(reply) => {
                let _ = reply.send(self.keys.keys().cloned().collect());
            }
        }
    }

    fn fetch(&mut self, request: Request, reply: oneshot::Sender<Result<Response, Error>>) {
        match &self.state {
            State::Ended(error) => {
                let _ = reply.send(Err(error.clone()));
            }
            State::Booting => {
                self.pending
                    .retain_mut(|(_, waiting)| !is_canceled(waiting));
                if self.pending.len() < PENDING_MAX {
                    self.pending.push((request, reply));
                } else {
                    let _ = reply.send(Err(queue_full()));
                }
            }
            State::Ready(_) => self.dispatch(request, reply),
        }
    }

    fn dispatch(&mut self, request: Request, reply: oneshot::Sender<Result<Response, Error>>) {
        let key = match fetch::isolation_key(request.fields.as_ref()) {
            Ok(key) => key,
            Err(error) => {
                let _ = reply.send(Err(error));
                return;
            }
        };
        let Some(route) = self.route(key) else {
            let _ = reply.send(Err(Error::closed()));
            return;
        };
        let url = match fetch::request_url(&request.url) {
            Ok(url) => url,
            Err(error) => {
                let _ = reply.send(Err(error));
                return;
            }
        };
        self.terms.retain_mut(|term| !is_canceled(term));
        if self.terms.len() >= TASKS_MAX {
            let _ = reply.send(Err(queue_full()));
            return;
        }
        let conn = self.checkout(&url, route.key.as_deref());
        let (term, stop) = oneshot::channel();
        self.terms.push(term);
        let job = Job {
            request,
            url,
            conn,
            reply,
            route,
            context: self.context.clone(),
            term: stop,
        };
        let spawned = self.context.net.spawn(Box::pin(fetch::run(job)));
        assert!(spawned.is_ok() || matches!(spawned, Err(poll_loop::NetError::Shutdown)));
    }

    fn route(&mut self, key: Option<String>) -> Option<Route> {
        let State::Ready(base) = &self.state else {
            return None;
        };
        let Some(key) = key else {
            return Some(base.clone());
        };
        if !self.keys.contains_key(&key) && self.keys.len() >= ISOLATION_KEYS_MAX {
            self.keys.clear();
            self.idle.retain(|conn| conn.origin.key.is_none());
        }
        let tor = self
            .keys
            .entry(key.clone())
            .or_insert_with(|| base.tor.isolated())
            .clone();
        Some(Route {
            tor,
            client: base.client.clone(),
            key: Some(key),
        })
    }

    fn checkout(&mut self, url: &Url, key: Option<&str>) -> Option<Conn> {
        let now_ms = self.context.net.now_ms();
        self.idle
            .retain(|conn| now_ms.saturating_sub(conn.since_ms) < IDLE_AGE_MS);
        // Bound: each turn removes one idle connection, and at most IDLE_MAX are kept.
        while let Some(at) = self
            .idle
            .iter()
            .rposition(|idle| idle.origin.serves(url, key))
        {
            let mut conn = self.idle.remove(at);
            if conn.is_open() {
                return Some(conn);
            }
        }
        None
    }

    fn checkin(&mut self, conn: Conn) {
        if !matches!(self.state, State::Ready(_)) {
            return;
        }
        if self.idle.len() >= IDLE_MAX {
            self.idle.remove(0);
        }
        self.idle.push(conn);
        assert!(self.idle.len() <= IDLE_MAX);
    }

    fn terminate(&mut self, error: Error, entry: LogEntry) {
        if matches!(self.state, State::Ended(_)) {
            return;
        }
        self.logs.push(entry);
        self.logs.close(error.clone());
        for waiter in self.waiters.drain(..) {
            let _ = waiter.send(Err(error.clone()));
        }
        for (_, reply) in self.pending.drain(..) {
            let _ = reply.send(Err(error.clone()));
        }
        for term in self.terms.drain(..) {
            let _ = term.send(error.clone());
        }
        self.idle.clear();
        self.keys.clear();
        self.state = State::Ended(error);
    }
}

fn queue_full() -> Error {
    Error::new(ErrorCode::QueueFull, "too many calls are waiting")
}
