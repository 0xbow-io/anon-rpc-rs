use std::{
    collections::BTreeMap,
    fmt,
    future::{Future, poll_fn},
    pin::{Pin, pin},
    sync::Arc,
    task::{Context, Poll, Waker},
};

use channel::{mpsc, oneshot};
use http_url::Host;
use poll_loop::{BoxFuture, Net};
use tls_stream::TlsConfig;

#[cfg(feature = "nox")]
use crate::NoxConfig;
#[cfg(feature = "nym")]
use crate::NymConfig;
#[cfg(feature = "tor")]
use crate::TorConfig;
use crate::{
    Error, ErrorCode, LogEntry, Request, Response,
    base::Base,
    fetch::{self, Caller, Inner, Route, Span, Term, Ticket, Trip},
    host::HostLoop,
    log::{Logs, Retained, Taker},
    network::{Network, NetworkError, Notes, Plain, SharedClient, next_event, offer},
    parked::Parked,
    pool::Group,
    replacing::Replacing,
    shelf::Shelf,
};

pub(crate) const MAILBOX_MAX: u32 = 64;
pub(crate) const INNER_MAX: u32 = 64;
pub(crate) const PENDING_MAX: usize = 512;
pub(crate) const TASKS_MAX: usize = 896;
pub(crate) const TERMS_HANDED_MAX: u32 = 8;
pub(crate) const IDLE_AGE_MS: u64 = 15_000;
pub(crate) const ISOLATION_KEYS_MAX: usize = 4096;
pub(crate) const BOOTSTRAP_EVENTS_MAX: u32 = 1 << 20;
pub(crate) const NOTES_PER_TURN_MAX: u32 = 64;
pub(crate) const BOOT_READ_MS_MAX: u64 = 1_000;

const _: () =
    assert!(TASKS_MAX + 64 + poll_loop::HOST_TASKS_MAX as usize <= poll_loop::TASKS_MAX as usize);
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
    context: fetch::Context,
    host: HostLoop,
    home: Home,
    parked: Parked,
}

pub(crate) enum Home {
    Started(poll_loop::Runtime),
    Joined,
}

pub(crate) enum Command {
    Ready(oneshot::Sender<Result<(), Error>>),
    Fetch(Box<Request>, TicketReply),
    Resume(Box<Trip>, TicketReply),
    Log(Taker),
    Ended(oneshot::Sender<bool>),
    Booting(oneshot::Sender<Option<Arc<dyn Network>>>),
    #[cfg(feature = "test-route")]
    Keys(oneshot::Sender<Vec<String>>),
}

pub(crate) type TicketReply = oneshot::Sender<Result<Ticket, Error>>;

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
        AnonRpcWorker::on_runtime("anon-rpc-tor-worker", (true, false), roots, move |net| {
            Box::pin(async move { crate::network::tor_client(&net, config) })
        })
    }

    #[cfg(feature = "tor")]
    #[doc(hidden)]
    pub fn tor_on(config: TorConfig, net: &Arc<dyn Net>) -> AnonRpcWorker {
        let joined = net.clone();
        let client: ClientStart =
            Box::pin(async move { crate::network::tor_client(&joined, config) });
        match TlsRoots::mozilla() {
            Ok(roots) => AnonRpcWorker::spawn(net, Home::Joined, client, true, &roots),
            Err(error) => AnonRpcWorker::failed(error),
        }
    }

    #[cfg(feature = "nym")]
    pub fn nym(config: NymConfig) -> AnonRpcWorker {
        match TlsRoots::mozilla() {
            Ok(roots) => AnonRpcWorker::nym_with_roots(config, &roots),
            Err(error) => AnonRpcWorker::failed(error),
        }
    }

    #[cfg(feature = "nym")]
    pub fn nym_with_roots(config: NymConfig, roots: &TlsRoots) -> AnonRpcWorker {
        let tls = Arc::clone(&roots.0);
        AnonRpcWorker::on_runtime("anon-rpc-nym-worker", (true, false), roots, move |net| {
            Box::pin(async move { crate::network::nym_client(&net, &tls, config) })
        })
    }

    #[cfg(feature = "nym")]
    #[doc(hidden)]
    pub fn nym_on(config: NymConfig, net: &Arc<dyn Net>) -> AnonRpcWorker {
        let roots = match TlsRoots::mozilla() {
            Ok(roots) => roots,
            Err(error) => return AnonRpcWorker::failed(error),
        };
        let (joined, tls) = (net.clone(), Arc::clone(&roots.0));
        let client: ClientStart =
            Box::pin(async move { crate::network::nym_client(&joined, &tls, config) });
        AnonRpcWorker::spawn(net, Home::Joined, client, true, &roots)
    }

    #[cfg(feature = "nox")]
    pub fn nox(config: NoxConfig) -> AnonRpcWorker {
        match TlsRoots::mozilla() {
            Ok(roots) => AnonRpcWorker::nox_with_roots(config, &roots),
            Err(error) => AnonRpcWorker::failed(error),
        }
    }

    #[cfg(feature = "nox")]
    pub fn nox_with_roots(config: NoxConfig, roots: &TlsRoots) -> AnonRpcWorker {
        let tls = Arc::clone(&roots.0);
        AnonRpcWorker::on_runtime("anon-rpc-nox-worker", (true, false), roots, move |net| {
            Box::pin(async move { crate::network::nox_client(&net, &tls, config) })
        })
    }

    #[cfg(feature = "nox")]
    #[doc(hidden)]
    pub fn nox_on(config: NoxConfig, net: &Arc<dyn Net>) -> AnonRpcWorker {
        let roots = match TlsRoots::mozilla() {
            Ok(roots) => roots,
            Err(error) => return AnonRpcWorker::failed(error),
        };
        let (joined, tls) = (net.clone(), Arc::clone(&roots.0));
        let client: ClientStart =
            Box::pin(async move { crate::network::nox_client(&joined, &tls, config) });
        AnonRpcWorker::spawn(net, Home::Joined, client, true, &roots)
    }

    #[doc(hidden)]
    pub fn direct_on(net: &Arc<dyn Net>) -> AnonRpcWorker {
        let joined = net.clone();
        let client: ClientStart = Box::pin(async move { plain_client(&joined, true) });
        match TlsRoots::mozilla() {
            Ok(roots) => AnonRpcWorker::spawn(net, Home::Joined, client, true, &roots),
            Err(error) => AnonRpcWorker::failed(error),
        }
    }

    #[doc(hidden)]
    pub fn host_loop(&self) -> Option<HostLoop> {
        match &*self.handle {
            Handle::Own(own) => Some(own.host.clone()),
            Handle::Replacing(replacing) => replacing.host_loop(),
            Handle::Group(_) | Handle::Failed(_) => None,
        }
    }

    #[cfg(feature = "test-route")]
    #[doc(hidden)]
    pub fn parked_for_tests(network: Arc<dyn Network>, net: &Arc<dyn Net>) -> AnonRpcWorker {
        let joined = net.clone();
        let client: ClientStart =
            Box::pin(async move { Ok((SharedClient::fixed(network, &*joined)?, Vec::new())) });
        match TlsRoots::mozilla() {
            Ok(roots) => {
                AnonRpcWorker::spawn_parked(net, Home::Joined, client, (true, true), &roots)
            }
            Err(error) => AnonRpcWorker::failed(error),
        }
    }

    #[cfg(feature = "test-route")]
    #[doc(hidden)]
    pub fn for_tests(
        network: Arc<dyn Network>,
        net: Option<Arc<dyn Net>>,
        roots: Option<&TlsRoots>,
    ) -> AnonRpcWorker {
        let config = poll_loop::RuntimeConfig {
            name: "anon-rpc-test-worker".to_owned(),
        };
        let mut home = Home::Joined;
        let net: Arc<dyn Net> = if let Some(net) = net {
            net
        } else if let Ok(runtime) = poll_loop::Runtime::start(config) {
            home = Home::Started(runtime.clone());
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
        let shared = SharedClient::fixed(network, &*net);
        let client: ClientStart = Box::pin(async move { Ok((shared?, Vec::new())) });
        AnonRpcWorker::spawn(&net, home, client, true, &roots)
    }

    #[cfg(feature = "test-route")]
    #[doc(hidden)]
    pub fn shared_for_tests(
        clients: &crate::network::SharedClients,
        pair: u32,
        net: &Arc<dyn Net>,
    ) -> AnonRpcWorker {
        let (clients, joined) = (clients.clone(), net.clone());
        let client: ClientStart =
            Box::pin(async move { Ok((clients.client(pair, &*joined)?, Vec::new())) });
        match TlsRoots::mozilla() {
            Ok(roots) => AnonRpcWorker::spawn(net, Home::Joined, client, true, &roots),
            Err(error) => AnonRpcWorker::failed(error),
        }
    }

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
            Ok(roots) => AnonRpcWorker::on_runtime(name, (logs_open, true), &roots, client),
            Err(error) => AnonRpcWorker::failed(error),
        }
    }

    fn on_runtime(
        name: &str,
        (logs_open, park): (bool, bool),
        roots: &TlsRoots,
        client: impl FnOnce(Arc<dyn Net>) -> ClientStart,
    ) -> AnonRpcWorker {
        let config = poll_loop::RuntimeConfig {
            name: name.to_owned(),
        };
        match poll_loop::Runtime::start(config) {
            Ok(runtime) => {
                let net: Arc<dyn Net> = Arc::new(runtime.clone());
                let client = client(net.clone());
                let home = Home::Started(runtime);
                AnonRpcWorker::spawn_parked(&net, home, client, (logs_open, park), roots)
            }
            Err(_) => AnonRpcWorker::failed(Error::new(
                ErrorCode::InternalError,
                "cannot start the worker's network thread",
            )),
        }
    }

    fn spawn(
        net: &Arc<dyn Net>,
        home: Home,
        client: ClientStart,
        logs_open: bool,
        roots: &TlsRoots,
    ) -> AnonRpcWorker {
        AnonRpcWorker::spawn_parked(net, home, client, (logs_open, false), roots)
    }

    fn spawn_parked(
        net: &Arc<dyn Net>,
        home: Home,
        client: ClientStart,
        (logs_open, park): (bool, bool),
        roots: &TlsRoots,
    ) -> AnonRpcWorker {
        let tls = Arc::clone(&roots.0);
        let (mailbox, commands) = mpsc::channel(MAILBOX_MAX);
        let (closer, close_queue) = mpsc::channel(1);
        let (inner, inners) = mpsc::channel(INNER_MAX);
        let (spans, spans_queue) = mpsc::channel(fetch::SPANS_MAX);
        let (terms, lazy_terms) = mpsc::channel(TERMS_HANDED_MAX);
        let (boot_term, term) = oneshot::channel();
        let context = fetch::Context {
            net: net.clone(),
            tls,
            inner: inner.clone(),
            spans,
            shelf: Arc::new(Shelf::new()),
            base: Arc::new(Base::new()),
            terms,
        };
        let mut worker = Worker::new(context.clone(), lazy_terms);
        if !logs_open {
            worker.logs.close(Error::closed());
        }
        worker.terms.push(boot_term);
        let boot = boot(net.clone(), client, inner, closer.clone(), term);
        let channels = Channels {
            commands,
            closes: close_queue,
            inners,
            spans: spans_queue,
        };
        let tasks: [BoxFuture<()>; 2] = [Box::pin(worker.run(channels)), Box::pin(boot)];
        let parked = if park {
            Parked::holding(tasks)
        } else {
            let started = tasks.into_iter().try_for_each(|task| net.spawn(task));
            if let Err(error) = started {
                return AnonRpcWorker::failed(crate::parked::start_error(&error));
            }
            Parked::running()
        };
        AnonRpcWorker::with_handle(Handle::Own(Own {
            mailbox,
            closer,
            context,
            host: HostLoop::new(net.clone()),
            home,
            parked,
        }))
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

    pub fn driver(&self) -> Result<poll_loop::Driver, Error> {
        let unsupported = || {
            Error::new(
                ErrorCode::Unsupported,
                "this worker has no network loop of its own to drive",
            )
        };
        match &*self.handle {
            Handle::Own(own) => {
                let Home::Started(runtime) = &own.home else {
                    return Err(unsupported());
                };
                own.parked.start(&*own.context.net)?;
                runtime.driver().map_err(|error| {
                    Error::new(
                        ErrorCode::Unsupported,
                        format!("no driver on this thread: {error}"),
                    )
                })
            }
            Handle::Replacing(_) | Handle::Group(_) => Err(unsupported()),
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

    pub(crate) async fn boot_waiting(&self) -> Option<NetworkError> {
        let Handle::Own(own) = &*self.handle else {
            return None;
        };
        let network = own.ask(Command::Booting).await.ok().flatten()?;
        network.boot_waiting().await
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
    pub fn closed_for_tests(&self) -> bool {
        match &*self.handle {
            Handle::Own(own) => own.context.shelf.is_closed(),
            Handle::Replacing(_) | Handle::Group(_) => false,
            Handle::Failed(_) => true,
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
        self.parked.start(&*self.context.net)?;
        empty_user_agent(&mut request.headers)?;
        match fetch::on_caller(&self.context, request).await {
            Caller::Done(result) => result,
            Caller::Loop(request) => {
                let request = Box::new(request);
                let ticket = self.ask(|reply| Command::Fetch(request, reply)).await??;
                fetch::ticketed(&self.context, ticket).await
            }
            Caller::Miss(trip) | Caller::Resume(trip) => {
                let ticket = if let Some((route, term)) = fetch::direct(&self.context, &trip) {
                    Ticket { trip, route, term }
                } else {
                    let trip = Box::new(trip);
                    self.ask(|reply| Command::Resume(trip, reply)).await??
                };
                fetch::ticketed(&self.context, ticket).await
            }
        }
    }

    async fn ask<T>(
        &self,
        command: impl FnOnce(oneshot::Sender<T>) -> Command,
    ) -> Result<T, Error> {
        self.parked.start(&*self.context.net)?;
        let (reply, answer) = oneshot::channel();
        let sent = self.mailbox.clone().send(command(reply)).await;
        let answered = match sent {
            Ok(()) => answer.await.ok(),
            Err(_) => None,
        };
        answered.ok_or_else(|| self.parked.failed().err().unwrap_or_else(Error::closed))
    }

    fn close(&self) {
        self.parked.close();
        self.context.shelf.close();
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
    net: Arc<dyn Net>,
    client: ClientStart,
    mut inner: mpsc::Sender<Inner>,
    closer: mpsc::Sender<Error>,
    mut term: oneshot::Receiver<Error>,
) {
    let mut lease = None;
    let booting = bootstrap(client, &mut inner, closer, &mut lease);
    let booted = crate::client::guarded(booting, &mut term, |_| false).await;
    let Ok(booted) = booted else {
        if let Some(lease) = lease {
            lease.end(Some(&*net)).await;
        }
        return;
    };
    let (booted, notes) = match booted {
        Ok((route, notes)) => (Ok(route), Some(notes)),
        Err(error) => (Err(error), None),
    };
    let _ = inner.send(Inner::Booted(Box::new(booted))).await;
    if let Some(mut notes) = notes {
        let forward = forward_notes(&mut notes, &mut inner);
        let _ = crate::client::guarded(forward, &mut term, |_| false).await;
    }
    if let Some(lease) = lease {
        let _ = (&mut term).await;
        lease.end(None).await;
    }
}

struct Lease {
    client: SharedClient,
    presence: Arc<()>,
    booting: Option<(Arc<dyn Network>, u64)>,
}

impl Lease {
    async fn end(self, halted: Option<&dyn Net>) {
        if let Some(net) = halted
            && let Some((base, generation)) = &self.booting
        {
            let bound = net.sleep_until_ms(net.now_ms().saturating_add(BOOT_READ_MS_MAX));
            let waiting = crate::replacing::head_or(base.boot_waiting(), Some(bound)).await;
            if matches!(waiting, Some(Some(_))) {
                self.client.retire(*generation, &self.presence).await;
            }
        }
        self.client.leave(self.presence).await;
    }
}

fn drain_notes(notes: &mut Notes, inner: &mpsc::Sender<Inner>, cx: &mut Context<'_>) {
    for _ in 0..NOTES_PER_TURN_MAX {
        match notes.as_mut().poll_next(cx) {
            Poll::Ready(Some(note)) => offer(inner, Inner::Note(note)),
            Poll::Ready(None) | Poll::Pending => return,
        }
    }
    cx.waker().wake_by_ref();
}

async fn forward_notes(notes: &mut Notes, inner: &mut mpsc::Sender<Inner>) {
    // Bound: each turn forwards one note, and the loop ends when the client closes.
    while let Some(note) = poll_fn(|cx| notes.as_mut().poll_next(cx)).await {
        if inner.send(Inner::Note(note)).await.is_err() {
            return;
        }
    }
}

async fn bootstrap(
    client: ClientStart,
    inner: &mut mpsc::Sender<Inner>,
    closer: mpsc::Sender<Error>,
    lease: &mut Option<Lease>,
) -> Result<(Route, Notes), Error> {
    let (client, moves) = client.await?;
    for moved in moves {
        let _ = inner.send(Inner::Note(LogEntry::warn(moved))).await;
    }
    let presence = Arc::new(());
    if !client.register(&presence, closer).await {
        return Err(Error::closed());
    }
    let lease = lease.insert(Lease {
        client: client.clone(),
        presence,
        booting: None,
    });
    let (mut recovered, mut restarted) = (false, false);
    // Bound: a recovery and a restart each run once, so the loop turns at most three times.
    loop {
        let (base, generation) = match client.network(&lease.presence).await {
            Ok(current) => (current.network, current.generation),
            Err(error) => return Err(client.error(error).await),
        };
        let network = if sim_canary!("worker-shares-the-client-isolation") {
            base.clone()
        } else {
            base.isolated()
        };
        lease.booting = Some((base, generation));
        let _ = inner.send(Inner::Booting(network.clone())).await;
        let mut notes = network.notes();
        let error = match bootstrap_network(&network, &mut notes, inner).await {
            Ok(()) => {
                lease.booting = None;
                return Ok((Route { network, client }, notes));
            }
            Err(error) => error,
        };
        drop(network);
        if !error.obsolete && !restarted && client.gone(generation).await {
            restarted = true;
            continue;
        }
        if !error.corrupted() || error.obsolete || recovered {
            if !error.obsolete {
                client.retire(generation, &lease.presence).await;
            }
            return Err(client.error(error).await);
        }
        recovered = true;
        let Some(moves) = client.recover(generation).await else {
            return Err(client.error(error).await);
        };
        for moved in moves {
            let _ = inner.send(Inner::Note(LogEntry::warn(moved))).await;
        }
    }
}

async fn bootstrap_network(
    network: &Arc<dyn Network>,
    notes: &mut Notes,
    inner: &mut mpsc::Sender<Inner>,
) -> Result<(), NetworkError> {
    let label = network.name().label();
    let mut events = network.bootstrap_events();
    let mut bootstrap = pin!(network.bootstrap());
    let mut last: Option<String> = None;
    for _ in 0..BOOTSTRAP_EVENTS_MAX {
        let mut next = pin!(next_event(&mut events));
        let step = poll_fn(|cx| {
            if let Poll::Ready(done) = bootstrap.as_mut().poll(cx) {
                return Poll::Ready(Step::Done(done));
            }
            drain_notes(notes, inner, cx);
            next.as_mut().poll(cx).map(Step::Event)
        })
        .await;
        match step {
            Step::Done(done) => return done,
            Step::Event(Some(status)) => {
                let status = status?;
                if last.as_ref() != Some(&status) {
                    let entry = LogEntry::info(format!("{label} bootstrap: {status}"));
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
    Done(Result<(), NetworkError>),
    Event(Option<Result<String, NetworkError>>),
}

struct Channels {
    commands: mpsc::Receiver<Command>,
    closes: mpsc::Receiver<Error>,
    inners: mpsc::Receiver<Inner>,
    spans: mpsc::Receiver<Span>,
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
            let mut quiet = Context::from_waker(Waker::noop());
            if let Poll::Ready(Some((phase, elapsed_ms))) = self.spans.poll_recv(&mut quiet) {
                return Poll::Ready(Event::Inner(Inner::Span(phase, elapsed_ms)));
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
    pending: Vec<(Box<Trip>, TicketReply)>,
    logs: Logs,
    keys: BTreeMap<String, Arc<dyn Network>>,
    booting: Option<Arc<dyn Network>>,
    terms: Vec<Term>,
    lazy_terms: mpsc::Receiver<Term>,
}

impl Worker {
    fn new(context: fetch::Context, lazy_terms: mpsc::Receiver<Term>) -> Worker {
        Worker {
            context,
            state: State::Booting,
            waiters: Vec::new(),
            pending: Vec::new(),
            logs: Logs::default(),
            keys: BTreeMap::new(),
            booting: None,
            terms: Vec::new(),
            lazy_terms,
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
            self.adopt_terms();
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
            Inner::Booted(booted) => match *booted {
                Ok(route) => self.booted(route),
                Err(error) => self.close(error),
            },
            Inner::Booting(network) if matches!(self.state, State::Booting) => {
                self.keys.clear();
                self.booting = Some(network);
                self.expect_first();
            }
            Inner::Booting(_) => {}
            Inner::Note(entry) => self.logs.push(entry),
            Inner::Span(phase, elapsed_ms) => {
                self.logs.retain(Retained::Span(phase, elapsed_ms));
            }
        }
    }

    fn adopt_terms(&mut self) {
        let mut quiet = Context::from_waker(Waker::noop());
        let mut pruned = false;
        // Bound: the channel holds at most TERMS_HANDED_MAX terms.
        for _ in 0..TERMS_HANDED_MAX {
            let Poll::Ready(Some(term)) = self.lazy_terms.poll_recv(&mut quiet) else {
                return;
            };
            if let State::Ended(error) = &self.state {
                let _ = term.send(error.clone());
                continue;
            }
            if !pruned {
                self.terms.retain_mut(|term| !is_canceled(term));
                pruned = true;
            }
            if self.terms.len() >= TASKS_MAX {
                let _ = term.send(queue_full());
            } else {
                self.terms.push(term);
            }
        }
    }

    fn booted(&mut self, route: Route) {
        if !matches!(self.state, State::Booting) {
            return;
        }
        self.booting = None;
        let label = route.network.name().label();
        self.context.base.set(route.clone());
        self.state = State::Ready(route);
        for waiter in self.waiters.drain(..) {
            let _ = waiter.send(Ok(()));
        }
        self.logs.push(LogEntry::info(format!("{label} is ready")));
        for (trip, reply) in std::mem::take(&mut self.pending) {
            self.resume(trip, reply);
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
            Command::Fetch(request, reply) => self.fetch(*request, reply),
            Command::Resume(trip, reply) => self.resume(trip, reply),
            Command::Log(taker) => self.logs.take(taker),
            Command::Ended(reply) => {
                let _ = reply.send(matches!(self.state, State::Ended(_)));
            }
            Command::Booting(reply) => {
                let _ = reply.send(self.booting.clone());
            }
            #[cfg(feature = "test-route")]
            Command::Keys(reply) => {
                let _ = reply.send(self.keys.keys().cloned().collect());
            }
        }
    }

    fn fetch(&mut self, request: Request, reply: TicketReply) {
        let checked = fetch::isolation_key(request.fields.as_ref())
            .and_then(|key| Ok((key, fetch::request_url(&request.url)?)));
        match checked {
            Ok((key, url)) => self.resume(Box::new(Trip::new(request, url, key)), reply),
            Err(error) => {
                let _ = reply.send(Err(error));
            }
        }
    }

    fn resume(&mut self, trip: Box<Trip>, reply: TicketReply) {
        match &self.state {
            State::Ended(error) => {
                let _ = reply.send(Err(error.clone()));
            }
            State::Booting => {
                self.pending
                    .retain_mut(|(_, waiting)| !is_canceled(waiting));
                if self.pending.len() < PENDING_MAX {
                    self.pending.push((trip, reply));
                } else {
                    let _ = reply.send(Err(queue_full()));
                }
                if self.pending.len() == 1 {
                    self.expect_first();
                }
            }
            State::Ready(_) => match self.route(trip.key.clone()) {
                Some(route) => self.launch(*trip, route, reply),
                None => {
                    let _ = reply.send(Err(Error::closed()));
                }
            },
        }
    }

    fn expect_first(&mut self) {
        let (Some(booting), Some((trip, _))) = (&self.booting, self.pending.first()) else {
            return;
        };
        if sim_canary!("boot-hides-the-waiting-call") {
            return;
        }
        let network = match &trip.key {
            Some(key) if !sim_canary!("boot-hint-ignores-the-key") => self
                .keys
                .entry(key.clone())
                .or_insert_with(|| booting.isolated()),
            _ => booting,
        };
        if let Host::Domain(host) = trip.url.host() {
            network.expect(host);
        }
    }

    fn launch(&mut self, trip: Trip, route: Route, reply: TicketReply) {
        self.terms.retain_mut(|term| !is_canceled(term));
        if self.terms.len() >= TASKS_MAX {
            let _ = reply.send(Err(queue_full()));
            return;
        }
        let (term, stop) = oneshot::channel();
        self.terms.push(term);
        let _ = reply.send(Ok(Ticket {
            trip,
            route,
            term: stop,
        }));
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
            self.context.shelf.forget_keyed();
        }
        let network = self
            .keys
            .entry(key)
            .or_insert_with(|| base.network.isolated())
            .clone();
        Some(Route {
            network,
            client: base.client.clone(),
        })
    }

    fn terminate(&mut self, error: Error, entry: LogEntry) {
        if matches!(self.state, State::Ended(_)) {
            return;
        }
        self.booting = None;
        self.logs.push(entry);
        self.logs.close(error.clone());
        for waiter in self.waiters.drain(..) {
            let _ = waiter.send(Err(error.clone()));
        }
        for (_, reply) in self.pending.drain(..) {
            let _ = reply.send(Err(error.clone()));
        }
        self.context.shelf.close();
        for term in self.terms.drain(..) {
            let _ = term.send(error.clone());
        }
        self.keys.clear();
        self.state = State::Ended(error);
        self.adopt_terms();
    }
}

fn queue_full() -> Error {
    Error::new(ErrorCode::QueueFull, "too many calls are waiting")
}
