#[cfg(any(feature = "nox", feature = "nym", feature = "tor"))]
mod dirs;
mod name;
#[cfg(feature = "nox")]
mod nox;
#[cfg(feature = "nym")]
mod nym;
#[cfg(any(
    feature = "nox",
    feature = "nym",
    feature = "tor",
    feature = "test-route"
))]
mod registry;
mod seam;
#[cfg(feature = "tor")]
mod tor;

use std::{
    future::poll_fn,
    net::SocketAddr,
    sync::{Arc, Weak},
};

use channel::{mpsc, oneshot};
use poll_loop::{BoxFuture, ByteStream, Net, NetError};

#[cfg(feature = "nox")]
pub use nox::NoxConfig;
#[cfg(feature = "nox")]
pub(crate) use nox::client as nox_client;
#[cfg(all(feature = "test-route", feature = "nox"))]
pub use nox::{nox_error, same_nox_client};
#[cfg(feature = "nym")]
pub(crate) use nym::client as nym_client;
#[cfg(feature = "nym")]
pub use nym::{NymConfig, NymCover};
#[cfg(all(feature = "test-route", feature = "nym"))]
pub use nym::{nym_error, same_nym_client};
#[cfg(feature = "tor")]
pub use tor::TorConfig;
#[cfg(feature = "tor")]
pub(crate) use tor::client as tor_client;
#[cfg(all(feature = "tor", feature = "test-route"))]
pub use tor::{failure_error, same_tor_client, tor_error};

pub use name::Name;
pub(crate) use name::is_kind_field;
pub use seam::{Events, Network, NetworkError, NoEvents, Notes};

use crate::{Error, ErrorCode, policy::is_global};

pub(crate) const CLIENT_MAILBOX_MAX: u32 = 64;
#[cfg(not(feature = "sim"))]
pub(crate) const CLIENT_WORKERS_MAX: usize = 4096;
#[cfg(feature = "sim")]
pub(crate) const CLIENT_WORKERS_MAX: usize = 3;

pub(crate) struct Plain {
    pub(crate) net: Arc<dyn Net>,
    pub(crate) allow_private: bool,
}

impl Network for Plain {
    fn name(&self) -> Name {
        Name::Direct
    }

    fn isolated(&self) -> Arc<dyn Network> {
        Arc::new(Plain {
            net: self.net.clone(),
            allow_private: self.allow_private,
        })
    }

    fn bootstrap(&self) -> BoxFuture<Result<(), NetworkError>> {
        Box::pin(async { Ok(()) })
    }

    fn bootstrap_events(&self) -> Events {
        Box::pin(NoEvents)
    }

    fn connect(
        &self,
        host: String,
        port: u16,
    ) -> BoxFuture<Result<Box<dyn ByteStream>, NetworkError>> {
        let net = self.net.clone();
        let allow_private = self.allow_private;
        Box::pin(async move { plain_connect(&*net, &host, port, allow_private).await })
    }
}

async fn plain_connect(
    net: &dyn Net,
    host: &str,
    port: u16,
    allow_private: bool,
) -> Result<Box<dyn ByteStream>, NetworkError> {
    let network =
        |message: String| NetworkError::new(Name::Direct, ErrorCode::NetworkError, message);
    let host = host.trim_start_matches('[').trim_end_matches(']');
    let addresses: Vec<SocketAddr> = net
        .resolve(host, port)
        .await
        .map_err(|e| network(format!("cannot resolve the destination: {e:?}")))?;
    let mut failure = None;
    for address in addresses {
        if !allow_private && !is_global(address.ip()) {
            continue;
        }
        match net.connect(address).await {
            Ok(stream) => return Ok(stream),
            Err(error) => failure = Some(network(connect_message(error))),
        }
    }
    Err(failure.unwrap_or(NetworkError::new(
        Name::Direct,
        ErrorCode::PermissionDenied,
        "the destination is not on a globally routable address, and private networks are not allowed",
    )))
}

fn connect_message(error: NetError) -> String {
    match error {
        NetError::Refused => "connection refused".to_owned(),
        NetError::Timeout => "connection timed out".to_owned(),
        other => format!("cannot connect: {other:?}"),
    }
}

pub(crate) fn classify(error: NetworkError) -> Error {
    let failure = Error::new(error.code, error.message);
    match error.kind {
        Some(kind) => error.network.with_kind(failure, &kind),
        None => failure,
    }
}

pub(crate) fn obsolete_network_error(network: Name) -> NetworkError {
    NetworkError {
        obsolete: true,
        ..NetworkError::new(
            network,
            ErrorCode::Unsupported,
            format!(
                "the {} network called this version obsolete",
                network.label()
            ),
        )
    }
}

#[derive(Clone)]
pub(crate) struct SharedClient {
    pub(super) name: Name,
    pub(super) mailbox: Arc<mpsc::Sender<ClientCommand>>,
}

pub(crate) struct Current {
    pub(crate) network: Arc<dyn Network>,
    pub(crate) generation: u64,
}

pub(crate) enum ClientCommand {
    Network(Weak<()>, oneshot::Sender<Result<Current, NetworkError>>),
    Recover(u64, oneshot::Sender<Option<Vec<String>>>),
    Retire(u64, Weak<()>, oneshot::Sender<()>),
    Gone(u64, oneshot::Sender<bool>),
    Register(Weak<()>, mpsc::Sender<Error>),
    Leave(oneshot::Sender<()>),
    Obsolete(oneshot::Sender<Error>),
}

pub(crate) trait Source: Send + 'static {
    fn create(&mut self) -> Result<Arc<dyn Network>, NetworkError>;

    fn recover(&mut self, current: &mut Option<Arc<dyn Network>>)
    -> BoxFuture<Option<Vec<String>>>;

    fn retire(&mut self, current: &mut Option<Arc<dyn Network>>) -> BoxFuture<()>;

    fn obsolete(&mut self);
}

struct Fixed(Name);

impl Source for Fixed {
    fn create(&mut self) -> Result<Arc<dyn Network>, NetworkError> {
        Err(NetworkError::new(
            self.0,
            ErrorCode::InternalError,
            "a fixed client is never emptied",
        ))
    }

    fn recover(
        &mut self,
        _current: &mut Option<Arc<dyn Network>>,
    ) -> BoxFuture<Option<Vec<String>>> {
        Box::pin(std::future::ready(None))
    }

    fn retire(&mut self, current: &mut Option<Arc<dyn Network>>) -> BoxFuture<()> {
        match current {
            Some(network) => network.close(),
            None => Box::pin(std::future::ready(())),
        }
    }

    fn obsolete(&mut self) {}
}

#[cfg(any(
    feature = "nox",
    feature = "nym",
    feature = "tor",
    feature = "test-route"
))]
pub(crate) fn retire_current(current: &mut Option<Arc<dyn Network>>) -> BoxFuture<()> {
    match current.take() {
        Some(network) => network.close(),
        None => Box::pin(std::future::ready(())),
    }
}

struct ClientActor<S> {
    name: Name,
    network: Option<Arc<dyn Network>>,
    source: S,
    generation: u64,
    workers: Vec<(Weak<()>, mpsc::Sender<Error>)>,
    obsolete: Option<Error>,
}

impl SharedClient {
    pub(crate) fn fixed(network: Arc<dyn Network>, net: &dyn Net) -> Result<SharedClient, Error> {
        let (client, actor) = {
            let name = network.name();
            SharedClient::actor(name, Some(network), Fixed(name))
        };
        net.spawn(actor)
            .map_err(|_| Error::new(ErrorCode::QueueFull, "the network loop is full"))?;
        Ok(client)
    }

    pub(crate) fn actor<S: Source>(
        name: Name,
        network: Option<Arc<dyn Network>>,
        source: S,
    ) -> (SharedClient, BoxFuture<()>) {
        let (mailbox, commands) = mpsc::channel(CLIENT_MAILBOX_MAX);
        let actor = ClientActor {
            name,
            network,
            source,
            generation: 0,
            workers: Vec::new(),
            obsolete: None,
        };
        (
            SharedClient {
                name,
                mailbox: Arc::new(mailbox),
            },
            Box::pin(actor.run(commands)),
        )
    }

    #[cfg(any(
        feature = "nox",
        feature = "nym",
        feature = "tor",
        feature = "test-route"
    ))]
    pub(crate) fn spawned<S: Source>(
        name: Name,
        source: S,
        net: &dyn Net,
    ) -> Result<SharedClient, Error> {
        let (client, actor) = SharedClient::actor(name, None, source);
        net.spawn(actor)
            .map_err(|_| Error::new(ErrorCode::QueueFull, "the network loop is full"))?;
        Ok(client)
    }

    async fn ask<T>(&self, command: impl FnOnce(oneshot::Sender<T>) -> ClientCommand) -> Option<T> {
        let (reply, answer) = oneshot::channel();
        (*self.mailbox).clone().send(command(reply)).await.ok()?;
        answer.await.ok()
    }

    pub(crate) async fn register(&self, presence: &Arc<()>, closer: mpsc::Sender<Error>) -> bool {
        let command = ClientCommand::Register(Arc::downgrade(presence), closer);
        (*self.mailbox).clone().send(command).await.is_ok()
    }

    pub(crate) async fn leave(&self, presence: Arc<()>) {
        drop(presence);
        let _ = self.ask(ClientCommand::Leave).await;
    }

    pub(crate) async fn network(&self, presence: &Arc<()>) -> Result<Current, NetworkError> {
        let presence = Arc::downgrade(presence);
        self.ask(|reply| ClientCommand::Network(presence, reply))
            .await
            .unwrap_or_else(|| {
                let message = format!("the {} client ended", self.name.label());
                Err(NetworkError::new(self.name, ErrorCode::Closed, message))
            })
    }

    pub(crate) async fn recover(&self, generation: u64) -> Option<Vec<String>> {
        self.ask(|reply| ClientCommand::Recover(generation, reply))
            .await
            .flatten()
    }

    pub(crate) async fn gone(&self, generation: u64) -> bool {
        self.ask(|reply| ClientCommand::Gone(generation, reply))
            .await
            .unwrap_or(false)
    }

    pub(crate) async fn retire(&self, generation: u64, presence: &Arc<()>) {
        let presence = Arc::downgrade(presence);
        let _ = self
            .ask(|reply| ClientCommand::Retire(generation, presence, reply))
            .await;
    }

    pub(crate) async fn error(&self, error: NetworkError) -> Error {
        if !error.obsolete {
            return classify(error);
        }
        self.ask(ClientCommand::Obsolete)
            .await
            .unwrap_or_else(|| self.name.obsolete())
    }
}

impl<S: Source> ClientActor<S> {
    async fn run(mut self, mut commands: mpsc::Receiver<ClientCommand>) {
        // Bound: each turn takes one command, and the loop ends when every handle is gone.
        while let Some(command) = commands.recv().await {
            match command {
                ClientCommand::Network(presence, reply) => {
                    self.drop_ended().await;
                    let _ = reply.send(self.current(&presence));
                }
                ClientCommand::Gone(generation, reply) => {
                    self.drop_ended().await;
                    let _ = reply.send(generation != self.generation);
                }
                ClientCommand::Recover(generation, reply) => {
                    let moves = self.recover(generation).await;
                    let _ = reply.send(moves);
                }
                ClientCommand::Retire(generation, presence, reply) => {
                    if generation == self.generation && self.held_only_by(&presence) {
                        self.retire().await;
                    }
                    let _ = reply.send(());
                }
                ClientCommand::Register(presence, closer) => self.register(presence, closer),
                ClientCommand::Leave(reply) => {
                    self.leave().await;
                    let _ = reply.send(());
                }
                ClientCommand::Obsolete(reply) => {
                    let _ = reply.send(self.end_obsolete());
                }
            }
        }
    }

    async fn drop_ended(&mut self) {
        let ended = self.network.as_ref().is_some_and(|network| network.ended());
        if ended && !sim_canary!("client-keeps-an-ended-driver") {
            self.retire().await;
        }
    }

    fn current(&mut self, presence: &Weak<()>) -> Result<Current, NetworkError> {
        if self.obsolete.is_some() {
            return Err(obsolete_network_error(self.name));
        }
        let registered = self
            .workers
            .iter()
            .any(|(worker, _)| worker.ptr_eq(presence));
        if !registered && !sim_canary!("register-drops-past-the-bound") {
            let message = format!("too many workers share this {} client", self.name.label());
            return Err(NetworkError::new(self.name, ErrorCode::QueueFull, message));
        }
        let network = if let Some(network) = &self.network {
            network.clone()
        } else {
            let network = self.source.create()?;
            self.network = Some(network.clone());
            network
        };
        Ok(Current {
            network,
            generation: self.generation,
        })
    }

    async fn recover(&mut self, generation: u64) -> Option<Vec<String>> {
        if generation != self.generation && !sim_canary!("client-recovers-every-report") {
            return Some(Vec::new());
        }
        self.generation += 1;
        self.source.recover(&mut self.network).await
    }

    async fn retire(&mut self) {
        self.generation += 1;
        self.source.retire(&mut self.network).await;
    }

    fn held_only_by(&mut self, presence: &Weak<()>) -> bool {
        self.workers.retain(|(worker, _)| worker.strong_count() > 0);
        let others = self
            .workers
            .iter()
            .any(|(worker, _)| !worker.ptr_eq(presence));
        !others || sim_canary!("client-retires-under-live-workers")
    }

    fn register(&mut self, presence: Weak<()>, closer: mpsc::Sender<Error>) {
        if let Some(error) = &self.obsolete {
            offer(&closer, error.clone());
            return;
        }
        self.workers
            .retain(|(presence, _)| presence.strong_count() > 0);
        if self.workers.len() < CLIENT_WORKERS_MAX {
            self.workers.push((presence, closer));
        }
    }

    async fn leave(&mut self) {
        self.workers
            .retain(|(presence, _)| presence.strong_count() > 0);
        let last = self.workers.is_empty() || sim_canary!("client-closes-on-every-leave");
        if last && !sim_canary!("client-outlives-its-workers") {
            self.retire().await;
        }
    }

    fn end_obsolete(&mut self) -> Error {
        if let Some(error) = &self.obsolete {
            return error.clone();
        }
        self.source.obsolete();
        let error = self.obsolete.insert(self.name.obsolete()).clone();
        for (_, closer) in &self.workers {
            offer(closer, error.clone());
        }
        error
    }
}

pub(crate) fn offer<T>(sender: &mpsc::Sender<T>, value: T) {
    let _ = sender.try_send(&mut Some(value));
}

pub(crate) async fn next_event(events: &mut Events) -> Option<Result<String, NetworkError>> {
    poll_fn(|cx| events.as_mut().poll_next(cx)).await
}

#[cfg(feature = "test-route")]
pub trait Clients: Send + Sync + 'static {
    fn start(&self, pair: u32) -> Result<Arc<dyn Network>, NetworkError>;

    fn move_aside(&self, pair: u32) -> Option<Vec<String>>;

    fn identity(&self, _pair: u32) -> Option<u64> {
        None
    }
}

#[cfg(feature = "test-route")]
#[derive(Clone)]
pub struct SharedClients {
    registry: Arc<registry::Registry<u32, u64>>,
    clients: Arc<dyn Clients>,
}

#[cfg(feature = "test-route")]
impl SharedClients {
    pub fn new(clients: Arc<dyn Clients>) -> SharedClients {
        SharedClients {
            registry: Arc::new(registry::Registry::new(Name::Tor)),
            clients,
        }
    }

    pub(crate) fn client(&self, pair: u32, net: &dyn Net) -> Result<SharedClient, Error> {
        let identity = self.clients.identity(pair);
        if let Some(found) = identity.as_ref()
            && let Some(shared) = self
                .registry
                .aliased(found, |key| self.clients.identity(*key))?
        {
            return Ok(shared);
        }
        self.registry.client(pair, identity, || {
            let source = PairSource {
                pair,
                clients: self.clients.clone(),
                registry: self.registry.clone(),
            };
            SharedClient::spawned(Name::Tor, source, net)
        })
    }
}

#[cfg(feature = "test-route")]
struct PairSource {
    pair: u32,
    clients: Arc<dyn Clients>,
    registry: Arc<registry::Registry<u32, u64>>,
}

#[cfg(feature = "test-route")]
impl Source for PairSource {
    fn create(&mut self) -> Result<Arc<dyn Network>, NetworkError> {
        if self.registry.is_obsolete() && !sim_canary!("registry-forgets-the-obsolete-version") {
            return Err(obsolete_network_error(Name::Tor));
        }
        self.clients.start(self.pair)
    }

    fn recover(
        &mut self,
        current: &mut Option<Arc<dyn Network>>,
    ) -> BoxFuture<Option<Vec<String>>> {
        let moves = current
            .as_ref()
            .and_then(|_| self.clients.move_aside(self.pair));
        Box::pin(std::future::ready(moves))
    }

    fn retire(&mut self, current: &mut Option<Arc<dyn Network>>) -> BoxFuture<()> {
        retire_current(current)
    }

    fn obsolete(&mut self) {
        self.registry.obsolete();
    }
}

#[cfg(all(
    feature = "test-route",
    any(feature = "nox", feature = "nym", feature = "tor")
))]
fn vector_net() -> Result<Arc<dyn Net>, Error> {
    let config = poll_loop::RuntimeConfig {
        name: "anon-rpc-client-vectors".to_owned(),
    };
    let runtime = poll_loop::Runtime::start(config)
        .map_err(|_| Error::new(ErrorCode::InternalError, "cannot start a network thread"))?;
    Ok(Arc::new(runtime))
}
