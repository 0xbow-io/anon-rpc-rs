#[cfg(feature = "tor")]
mod arti;
mod seam;

use std::{
    future::poll_fn,
    net::SocketAddr,
    sync::Arc,
    task::{Context, Poll, Waker},
};

use channel::{mpsc, oneshot};
use poll_loop::{BoxFuture, ByteStream, Net, NetError};

#[cfg(feature = "tor")]
pub use arti::TorConfig;
#[cfg(feature = "tor")]
pub(crate) use arti::for_config;
#[cfg(all(feature = "tor", feature = "test-route"))]
pub use arti::{SharedTorClient, blocked, tor_config_key};
#[cfg(all(feature = "tor", feature = "test-route"))]
pub use arti_client;

pub use seam::{Events, NoEvents, Tor, TorError};

use crate::{Error, ErrorCode, Value, policy::is_global};

pub(crate) const CLIENT_MAILBOX_MAX: u32 = 64;
pub(crate) const CLIENT_WORKERS_MAX: usize = 4096;

pub(crate) struct Plain {
    pub(crate) net: Arc<dyn Net>,
    pub(crate) allow_private: bool,
}

impl Tor for Plain {
    fn isolated(&self) -> Arc<dyn Tor> {
        Arc::new(Plain {
            net: self.net.clone(),
            allow_private: self.allow_private,
        })
    }

    fn bootstrap(&self) -> BoxFuture<Result<(), TorError>> {
        Box::pin(async { Ok(()) })
    }

    fn bootstrap_events(&self) -> Events {
        Box::pin(NoEvents)
    }

    fn connect(&self, host: String, port: u16) -> BoxFuture<Result<Box<dyn ByteStream>, TorError>> {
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
) -> Result<Box<dyn ByteStream>, TorError> {
    let network = |message: String| TorError::new(ErrorCode::NetworkError, message);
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
    Err(failure.unwrap_or(TorError::new(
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

pub(crate) fn classify(error: TorError) -> Error {
    let failure = Error::new(error.code, error.message);
    match error.kind {
        Some(kind) => failure.with_details(vec![("torKind".into(), Value::String(kind))]),
        None => failure,
    }
}

pub(crate) fn obsolete_error() -> Error {
    Error::new(
        ErrorCode::Unsupported,
        "the Tor network no longer supports this version of the Tor client; update anon-rpc to a release with a current arti-client",
    )
}

#[derive(Clone)]
pub(crate) struct SharedClient {
    mailbox: Arc<mpsc::Sender<ClientCommand>>,
}

pub(crate) enum ClientCommand {
    Tor(oneshot::Sender<Result<Arc<dyn Tor>, TorError>>),
    Recover(Arc<dyn Tor>, oneshot::Sender<Option<Vec<String>>>),
    Register(mpsc::Sender<Error>),
    Obsolete(oneshot::Sender<Error>),
}

pub(crate) trait Source: Send + 'static {
    fn create(&mut self) -> Result<Arc<dyn Tor>, TorError>;

    fn recover(
        &mut self,
        poisoned: Arc<dyn Tor>,
        current: &mut Option<Arc<dyn Tor>>,
    ) -> Option<Vec<String>>;

    fn obsolete(&mut self);
}

struct Fixed;

impl Source for Fixed {
    fn create(&mut self) -> Result<Arc<dyn Tor>, TorError> {
        Err(TorError::new(
            ErrorCode::InternalError,
            "a fixed client is never emptied",
        ))
    }

    fn recover(
        &mut self,
        _poisoned: Arc<dyn Tor>,
        _current: &mut Option<Arc<dyn Tor>>,
    ) -> Option<Vec<String>> {
        None
    }

    fn obsolete(&mut self) {}
}

struct ClientActor<S> {
    tor: Option<Arc<dyn Tor>>,
    source: S,
    workers: Vec<mpsc::Sender<Error>>,
    obsolete: Option<Error>,
}

impl SharedClient {
    pub(crate) fn fixed(tor: Arc<dyn Tor>, net: &dyn Net) -> Result<SharedClient, Error> {
        let (client, actor) = SharedClient::actor(Some(tor), Fixed);
        net.spawn(actor)
            .map_err(|_| Error::new(ErrorCode::QueueFull, "the network loop is full"))?;
        Ok(client)
    }

    pub(crate) fn actor<S: Source>(
        tor: Option<Arc<dyn Tor>>,
        source: S,
    ) -> (SharedClient, BoxFuture<()>) {
        let (mailbox, commands) = mpsc::channel(CLIENT_MAILBOX_MAX);
        let actor = ClientActor {
            tor,
            source,
            workers: Vec::new(),
            obsolete: None,
        };
        (
            SharedClient {
                mailbox: Arc::new(mailbox),
            },
            Box::pin(actor.run(commands)),
        )
    }

    async fn ask<T>(&self, command: impl FnOnce(oneshot::Sender<T>) -> ClientCommand) -> Option<T> {
        let (reply, answer) = oneshot::channel();
        self.mailbox.send(command(reply)).await.ok()?;
        answer.await.ok()
    }

    #[cfg(feature = "tor")]
    pub(crate) fn downgrade(&self) -> std::sync::Weak<mpsc::Sender<ClientCommand>> {
        Arc::downgrade(&self.mailbox)
    }

    #[cfg(feature = "tor")]
    pub(crate) fn upgrade(
        weak: &std::sync::Weak<mpsc::Sender<ClientCommand>>,
    ) -> Option<SharedClient> {
        weak.upgrade().map(|mailbox| SharedClient { mailbox })
    }

    #[cfg(all(feature = "tor", feature = "test-route"))]
    pub(crate) fn same(&self, other: &SharedClient) -> bool {
        Arc::ptr_eq(&self.mailbox, &other.mailbox)
    }

    pub(crate) async fn register(&self, closer: mpsc::Sender<Error>) {
        let _ = self.mailbox.send(ClientCommand::Register(closer)).await;
    }

    pub(crate) async fn tor(&self) -> Result<Arc<dyn Tor>, TorError> {
        self.ask(ClientCommand::Tor)
            .await
            .unwrap_or_else(|| Err(TorError::new(ErrorCode::Closed, "the Tor client ended")))
    }

    pub(crate) async fn recover(&self, poisoned: Arc<dyn Tor>) -> Option<Vec<String>> {
        self.ask(|reply| ClientCommand::Recover(poisoned, reply))
            .await
            .flatten()
    }

    pub(crate) async fn error(&self, error: TorError) -> Error {
        if !error.obsolete {
            return classify(error);
        }
        self.ask(ClientCommand::Obsolete)
            .await
            .unwrap_or_else(obsolete_error)
    }
}

impl<S: Source> ClientActor<S> {
    async fn run(mut self, mut commands: mpsc::Receiver<ClientCommand>) {
        // Bound: each turn takes one command, and the loop ends when every handle is gone.
        while let Some(command) = commands.recv().await {
            match command {
                ClientCommand::Tor(reply) => {
                    let _ = reply.send(self.current());
                }
                ClientCommand::Recover(poisoned, reply) => {
                    let _ = reply.send(self.source.recover(poisoned, &mut self.tor));
                }
                ClientCommand::Register(closer) => self.register(closer),
                ClientCommand::Obsolete(reply) => {
                    let _ = reply.send(self.end_obsolete());
                }
            }
        }
    }

    fn current(&mut self) -> Result<Arc<dyn Tor>, TorError> {
        if let Some(tor) = &self.tor {
            return Ok(tor.clone());
        }
        let tor = self.source.create()?;
        self.tor = Some(tor.clone());
        Ok(tor)
    }

    fn register(&mut self, closer: mpsc::Sender<Error>) {
        if let Some(error) = &self.obsolete {
            offer(&closer, error.clone());
            return;
        }
        self.workers.retain(is_open);
        if self.workers.len() < CLIENT_WORKERS_MAX {
            self.workers.push(closer);
        }
    }

    fn end_obsolete(&mut self) -> Error {
        let error = self.obsolete.get_or_insert_with(obsolete_error).clone();
        self.source.obsolete();
        for closer in self.workers.drain(..) {
            offer(&closer, error.clone());
        }
        error
    }
}

pub(crate) fn offer<T>(sender: &mpsc::Sender<T>, value: T) {
    let mut cx = Context::from_waker(Waker::noop());
    let _ = sender.poll_send(&mut Some(value), &mut cx);
}

fn is_open<T>(sender: &mpsc::Sender<T>) -> bool {
    let mut cx = Context::from_waker(Waker::noop());
    !matches!(sender.poll_send(&mut None, &mut cx), Poll::Ready(Err(_)))
}

pub(crate) async fn next_event(events: &mut Events) -> Option<Result<String, TorError>> {
    poll_fn(|cx| events.as_mut().poll_next(cx)).await
}
