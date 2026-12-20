use std::{
    collections::BTreeMap,
    ffi::OsString,
    path::{Path, PathBuf},
    pin::Pin,
    sync::{Arc, Weak},
    task::{Context, Poll, ready},
};

use arti_client::{
    DataStream, ErrorKind, HasKind as _, TorClient, TorClientConfig,
    config::TorClientConfigBuilder, status::BlockageKind,
};
use channel::{mpsc, oneshot};
use poll_loop::{BoxFuture, ByteStream, NetError};
use tor_rtcompat::PreferredRuntime;

use super::{ClientCommand, Events, SharedClient, Source, Tor, TorError, classify, offer};
use crate::{Error, ErrorCode, body::Stream};

pub(crate) const HOST_MAILBOX_MAX: u32 = 64;
pub(crate) const PATH_COMPONENTS_MAX: usize = 4096;
pub(crate) const STATE_FILES_MAX: usize = 1024;
pub(crate) const SAVED_NAMES_MAX: u32 = 1024;

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TorConfig {
    pub state_dir: PathBuf,
    pub cache_dir: PathBuf,
}

impl Default for TorConfig {
    fn default() -> TorConfig {
        TorConfig {
            state_dir: crate::paths::tor_state_dir(None),
            cache_dir: crate::paths::tor_cache_dir(None),
        }
    }
}

impl TorConfig {
    pub(crate) fn key(&self) -> TorConfig {
        let key = |dir: &Path| canonical(&std::path::absolute(dir).unwrap_or(dir.to_path_buf()));
        TorConfig {
            state_dir: key(&self.state_dir),
            cache_dir: key(&self.cache_dir),
        }
    }
}

fn canonical(path: &Path) -> PathBuf {
    let mut tail: Vec<Option<OsString>> = Vec::new();
    let mut base = path;
    for _ in 0..PATH_COMPONENTS_MAX {
        if let Ok(mut found) = base.canonicalize() {
            for part in tail.into_iter().rev() {
                match part {
                    Some(name) => found.push(name),
                    None => {
                        found.pop();
                    }
                }
            }
            return found;
        }
        match (base.parent(), base.file_name()) {
            (Some(parent), name) => {
                tail.push(name.map(OsString::from));
                base = parent;
            }
            (None, _) => break,
        }
    }
    path.to_path_buf()
}

enum HostCommand {
    Client(
        TorConfig,
        oneshot::Sender<Result<(SharedClient, Vec<String>), Error>>,
    ),
    Obsolete(TorConfig),
}

#[derive(Clone)]
struct Host {
    mailbox: mpsc::Sender<HostCommand>,
}

#[expect(
    clippy::disallowed_types,
    reason = "one Arti host per process, so workers on the same directories share one Tor client"
)]
static HOST: std::sync::OnceLock<Result<Host, Error>> = std::sync::OnceLock::new();

fn host() -> Result<Host, Error> {
    HOST.get_or_init(start_host).clone()
}

fn start_host() -> Result<Host, Error> {
    let (mailbox, commands) = mpsc::channel(HOST_MAILBOX_MAX);
    let host = Host { mailbox };
    let runner = host.clone();
    let failed = |_| Error::new(ErrorCode::InternalError, "cannot start the Tor thread");
    let runtime = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .map_err(failed)?;
    std::thread::Builder::new()
        .name("anon-rpc-tor".into())
        .spawn(move || runtime.block_on(run_host(runner, commands)))
        .map_err(failed)?;
    Ok(host)
}

async fn run_host(host: Host, mut commands: mpsc::Receiver<HostCommand>) {
    let mut clients: BTreeMap<TorConfig, Weak<mpsc::Sender<ClientCommand>>> = BTreeMap::new();
    let mut obsolete: Option<Error> = None;
    // Bound: each turn takes one command; the host lives as long as the process.
    while let Some(command) = commands.recv().await {
        match command {
            HostCommand::Client(config, reply) => {
                let client = match &obsolete {
                    Some(error) => Err(error.clone()),
                    None => client_for(&host, &mut clients, config),
                };
                let _ = reply.send(client);
            }
            HostCommand::Obsolete(key) => {
                obsolete.get_or_insert_with(super::obsolete_error);
                clients.remove(&key);
            }
        }
    }
}

fn client_for(
    host: &Host,
    clients: &mut BTreeMap<TorConfig, Weak<mpsc::Sender<ClientCommand>>>,
    config: TorConfig,
) -> Result<(SharedClient, Vec<String>), Error> {
    let key = config.key();
    clients.retain(|_, client| client.strong_count() > 0);
    if let Some(client) = clients.get(&key).and_then(SharedClient::upgrade) {
        return Ok((client, Vec::new()));
    }
    let mut state_moves = Vec::new();
    let mut source = ArtiSource {
        config,
        key: key.clone(),
        host: host.clone(),
    };
    let tor = match source.create() {
        Err(error) if error.corrupted() => match move_state_aside(&source.config.state_dir) {
            Some(moves) => {
                state_moves = moves;
                source.create()
            }
            None => Err(error),
        },
        created => created,
    }
    .map_err(classify)?;
    let (client, actor) = SharedClient::actor(Some(tor), source);
    tokio::spawn(actor);
    clients.insert(key, client.downgrade());
    Ok((client, state_moves))
}

#[cfg(feature = "test-route")]
pub fn tor_config_key(config: &TorConfig) -> TorConfig {
    config.key()
}

#[cfg(feature = "test-route")]
pub struct SharedTorClient(SharedClient);

#[cfg(feature = "test-route")]
impl SharedTorClient {
    pub async fn for_tests(config: TorConfig) -> Result<SharedTorClient, Error> {
        for_config(config)
            .await
            .map(|(client, _)| SharedTorClient(client))
    }

    pub fn same(&self, other: &SharedTorClient) -> bool {
        self.0.same(&other.0)
    }
}

pub(crate) async fn for_config(config: TorConfig) -> Result<(SharedClient, Vec<String>), Error> {
    crate::paths::check([config.state_dir.as_path(), config.cache_dir.as_path()])?;
    let host = host()?;
    let (reply, answer) = oneshot::channel();
    let closed = || Error::new(ErrorCode::InternalError, "the Tor thread ended");
    host.mailbox
        .send(HostCommand::Client(config, reply))
        .await
        .map_err(|_| closed())?;
    answer.await.map_err(|_| closed())?
}

struct ArtiSource {
    config: TorConfig,
    key: TorConfig,
    host: Host,
}

impl Source for ArtiSource {
    fn create(&mut self) -> Result<Arc<dyn Tor>, TorError> {
        create(&self.config)
    }

    fn recover(
        &mut self,
        poisoned: Arc<dyn Tor>,
        current: &mut Option<Arc<dyn Tor>>,
    ) -> Option<Vec<String>> {
        if current
            .as_ref()
            .is_some_and(|tor| !Arc::ptr_eq(tor, &poisoned))
        {
            return Some(Vec::new());
        }
        *current = None;
        drop(poisoned);
        move_state_aside(&self.config.state_dir)
    }

    fn obsolete(&mut self) {
        offer(&self.host.mailbox, HostCommand::Obsolete(self.key.clone()));
    }
}

struct ArtiTor {
    client: Arc<TorClient<PreferredRuntime>>,
    runtime: tokio::runtime::Handle,
}

fn create(config: &TorConfig) -> Result<Arc<dyn Tor>, TorError> {
    install_crypto_provider();
    let tor_config: TorClientConfig =
        TorClientConfigBuilder::from_directories(&config.state_dir, &config.cache_dir)
            .build()
            .map_err(|e| {
                TorError::new(ErrorCode::NetworkError, format!("Tor configuration: {e}"))
            })?;
    let client = TorClient::builder()
        .config(tor_config)
        .create_unbootstrapped()
        .map_err(TorError::from)?;
    Ok(Arc::new(ArtiTor {
        client,
        runtime: tokio::runtime::Handle::current(),
    }))
}

impl Tor for ArtiTor {
    fn isolated(&self) -> Arc<dyn Tor> {
        Arc::new(ArtiTor {
            client: self.client.isolated_client(),
            runtime: self.runtime.clone(),
        })
    }

    fn bootstrap(&self) -> BoxFuture<Result<(), TorError>> {
        let client = self.client.clone();
        on_host(&self.runtime, async move {
            client.bootstrap().await.map_err(TorError::from)
        })
    }

    fn bootstrap_events(&self) -> Events {
        Box::pin(StatusEvents(self.client.bootstrap_events()))
    }

    fn connect(&self, host: String, port: u16) -> BoxFuture<Result<Box<dyn ByteStream>, TorError>> {
        let client = self.client.clone();
        on_host(&self.runtime, async move {
            let stream = client.connect((host, port)).await.map_err(TorError::from)?;
            Ok(Box::new(ArtiStream {
                stream,
                unflushed: false,
            }) as Box<dyn ByteStream>)
        })
    }
}

fn on_host<T: Send + 'static>(
    runtime: &tokio::runtime::Handle,
    work: impl Future<Output = Result<T, TorError>> + Send + 'static,
) -> BoxFuture<Result<T, TorError>> {
    let (reply, answer) = oneshot::channel();
    runtime.spawn(async move {
        let _ = reply.send(work.await);
    });
    Box::pin(async move {
        answer
            .await
            .unwrap_or_else(|_| Err(TorError::new(ErrorCode::Closed, "the Tor thread ended")))
    })
}

struct StatusEvents(arti_client::status::BootstrapEvents);

impl Stream for StatusEvents {
    type Item = Result<String, TorError>;

    fn poll_next(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Option<Self::Item>> {
        let events = Pin::new(&mut self.get_mut().0);
        futures_core::Stream::poll_next(events, cx).map(|status| {
            status.map(|status| match status.blocked() {
                Some(blockage) => {
                    blocked(&blockage.kind(), &blockage).map_or(Ok(status.to_string()), Err)
                }
                None => Ok(status.to_string()),
            })
        })
    }
}

pub fn blocked(kind: &BlockageKind, blockage: &impl std::fmt::Display) -> Option<TorError> {
    matches!(*kind, BlockageKind::ClockSkewed).then(|| TorError {
        kind: Some("ClockSkew".into()),
        ..TorError::new(
            ErrorCode::NetworkError,
            format!("Tor cannot bootstrap: {blockage}"),
        )
    })
}

struct ArtiStream {
    stream: DataStream,
    unflushed: bool,
}

impl ArtiStream {
    fn flush(&mut self, cx: &mut Context<'_>) -> Poll<Result<(), NetError>> {
        if !self.unflushed {
            return Poll::Ready(Ok(()));
        }
        let flushed = ready!(futures_io::AsyncWrite::poll_flush(
            Pin::new(&mut self.stream),
            cx
        ));
        self.unflushed = false;
        Poll::Ready(flushed.map_err(|error| io_error(&error)))
    }
}

impl ByteStream for ArtiStream {
    fn poll_read(&mut self, cx: &mut Context<'_>, buf: &mut [u8]) -> Poll<Result<usize, NetError>> {
        if let Poll::Ready(Err(error)) = self.flush(cx) {
            return Poll::Ready(Err(error));
        }
        futures_io::AsyncRead::poll_read(Pin::new(&mut self.stream), cx, buf)
            .map_err(|error| io_error(&error))
    }

    fn poll_write(&mut self, cx: &mut Context<'_>, buf: &[u8]) -> Poll<Result<usize, NetError>> {
        ready!(self.flush(cx))?;
        let written = ready!(futures_io::AsyncWrite::poll_write(
            Pin::new(&mut self.stream),
            cx,
            buf
        ))
        .map_err(|error| io_error(&error))?;
        self.unflushed = true;
        if let Poll::Ready(Err(error)) = self.flush(cx) {
            return Poll::Ready(Err(error));
        }
        Poll::Ready(Ok(written))
    }

    fn poll_close(&mut self, cx: &mut Context<'_>) -> Poll<Result<(), NetError>> {
        ready!(self.flush(cx))?;
        futures_io::AsyncWrite::poll_close(Pin::new(&mut self.stream), cx)
            .map_err(|error| io_error(&error))
    }
}

fn io_error(error: &std::io::Error) -> NetError {
    match error.kind() {
        std::io::ErrorKind::ConnectionReset | std::io::ErrorKind::ConnectionAborted => {
            NetError::Reset
        }
        kind => NetError::Io(kind),
    }
}

impl From<arti_client::Error> for TorError {
    fn from(error: arti_client::Error) -> TorError {
        let kind = error.kind();
        let code = match kind {
            ErrorKind::FsPermissions
            | ErrorKind::PersistentStateAccessFailed
            | ErrorKind::PersistentStateCorrupted
            | ErrorKind::CacheAccessFailed
            | ErrorKind::CacheCorrupted => ErrorCode::PermissionDenied,
            _ => ErrorCode::NetworkError,
        };
        TorError {
            code,
            message: error.to_string(),
            obsolete: kind == ErrorKind::SoftwareDeprecated,
            kind: Some(format!("{kind:?}")),
        }
    }
}

fn move_state_aside(state_dir: &Path) -> Option<Vec<String>> {
    let state = state_dir.join("state");
    let _lock = fslock_guard::LockFileGuard::try_lock(state.join("state.lock")).ok()??;
    let mut moves = Vec::new();
    for entry in std::fs::read_dir(&state)
        .ok()?
        .flatten()
        .take(STATE_FILES_MAX)
    {
        let path = entry.path();
        if path.extension() != Some("json".as_ref())
            || !entry.file_type().is_ok_and(|kind| kind.is_file())
        {
            continue;
        }
        let Some(saved) = (0..SAVED_NAMES_MAX)
            .map(|n| path.with_extension(format!("json.{n}")))
            .find(|saved| !saved.exists())
        else {
            continue;
        };
        if std::fs::rename(&path, &saved).is_ok() {
            moves.push(format!(
                "moved Tor state {} that Arti could not load to {}",
                entry.file_name().display(),
                saved.file_name().unwrap_or_default().display()
            ));
        }
    }
    Some(moves)
}

pub(crate) fn install_crypto_provider() {
    let _ = rustls::crypto::ring::default_provider().install_default();
}
