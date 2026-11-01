use std::sync::{Arc, Mutex, OnceLock, Weak};
#[cfg(feature = "tor")]
use std::{
    collections::HashMap,
    path::{Path, PathBuf},
    sync::LazyLock,
};

#[cfg(feature = "tor")]
use arti_client::{
    DataStream, ErrorKind, HasKind as _, TorClient, TorClientConfig,
    config::TorClientConfigBuilder, status::BlockageKind,
};
use futures_util::{FutureExt as _, StreamExt as _, future::BoxFuture, stream::BoxStream};
use tokio::io::{AsyncRead, AsyncWrite};
#[cfg(feature = "tor")]
use tor_rtcompat::PreferredRuntime;

use crate::{Error, ErrorCode, Value, host::policy::is_global, worker::Shared};

/// Where the Tor client keeps its state and cache.
///
/// Workers created with the same directories, once symlinks are resolved,
/// share one Tor client: one directory download, one set of guards. Guard
/// state persists in `state_dir` across restarts.
#[cfg(feature = "tor")]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TorConfig {
    /// Persistent state, such as the chosen guards.
    pub state_dir: PathBuf,
    /// Cached directory material, which can be downloaded again.
    pub cache_dir: PathBuf,
}

#[cfg(feature = "tor")]
impl Default for TorConfig {
    /// `<platform local data dir>/anon-rpc/tor-state` and
    /// `<platform cache dir>/anon-rpc/tor-cache`, or the empty path, which a
    /// worker refuses, where the platform has no such directory.
    fn default() -> Self {
        Self {
            state_dir: crate::paths::tor_state_dir(None),
            cache_dir: crate::paths::tor_cache_dir(None),
        }
    }
}

#[cfg(feature = "tor")]
impl TorConfig {
    /// The directories made absolute, with symlinks resolved as far as they
    /// exist, which key the client registry.
    pub(crate) fn key(&self) -> TorConfig {
        let key = |dir: &Path| canonical(&std::path::absolute(dir).unwrap_or(dir.to_path_buf()));
        TorConfig {
            state_dir: key(&self.state_dir),
            cache_dir: key(&self.cache_dir),
        }
    }
}

#[cfg(feature = "tor")]
fn canonical(path: &Path) -> PathBuf {
    match (path.canonicalize(), path.parent(), path.file_name()) {
        (Ok(path), _, _) => path,
        (Err(_), Some(parent), Some(name)) => canonical(parent).join(name),
        // `..` after a directory yet to be created: its parent.
        (Err(_), Some(parent), None) => {
            let dir = canonical(parent);
            dir.parent().map_or(dir.clone(), Path::to_path_buf)
        }
        _ => path.to_path_buf(),
    }
}

/// A byte stream through Tor.
pub(crate) trait Io: AsyncRead + AsyncWrite + Send + Unpin + 'static {}

impl<T: AsyncRead + AsyncWrite + Send + Unpin + 'static> Io for T {}

/// A failure reported by a route, classified.
#[derive(Clone, Debug)]
pub(crate) struct TorError {
    pub(crate) code: ErrorCode,
    pub(crate) message: String,
    /// Whether the Tor network no longer supports this client.
    pub(crate) obsolete: bool,
    /// Arti's kind for the failure, by its variant name, such as
    /// `RemoteStreamError`, as tor-js reports it as `torKind`.
    pub(crate) kind: Option<String>,
}

impl TorError {
    pub(crate) fn new(code: ErrorCode, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
            obsolete: false,
            kind: None,
        }
    }

    /// Whether Arti could not load the client's persistent state.
    pub(crate) fn corrupted(&self) -> bool {
        self.kind.as_deref() == Some("PersistentStateCorrupted")
    }
}

/// Classified by Arti's error kind.
#[cfg(feature = "tor")]
impl From<arti_client::Error> for TorError {
    fn from(error: arti_client::Error) -> Self {
        let kind = error.kind();
        let code = match kind {
            ErrorKind::FsPermissions
            | ErrorKind::PersistentStateAccessFailed
            | ErrorKind::PersistentStateCorrupted
            | ErrorKind::CacheAccessFailed
            | ErrorKind::CacheCorrupted => ErrorCode::PermissionDenied,
            _ => ErrorCode::NetworkError,
        };
        Self {
            code,
            message: error.to_string(),
            obsolete: kind == ErrorKind::SoftwareDeprecated,
            kind: Some(format!("{kind:?}")),
        }
    }
}

/// The part of Arti a worker uses. Tests substitute a local implementation.
pub(crate) trait Tor: Send + Sync + 'static {
    /// A client sharing this one's directory and guard state but never its
    /// circuits.
    fn isolated(&self) -> Arc<dyn Tor>;

    /// Wait until the client can carry traffic.
    fn bootstrap(&self) -> BoxFuture<'_, Result<(), TorError>>;

    /// The client's bootstrap status, as it changes, or why the bootstrap
    /// cannot succeed.
    fn bootstrap_events(&self) -> BoxStream<'static, Result<String, TorError>>;

    /// Open a stream to `host:port` through Tor.
    fn connect(&self, host: String, port: u16) -> BoxFuture<'_, Result<Box<dyn Io>, TorError>>;
}

#[cfg(feature = "tor")]
impl Tor for TorClient<PreferredRuntime> {
    fn isolated(&self) -> Arc<dyn Tor> {
        self.isolated_client()
    }

    fn bootstrap(&self) -> BoxFuture<'_, Result<(), TorError>> {
        async move { Ok(TorClient::bootstrap(self).await?) }.boxed()
    }

    fn bootstrap_events(&self) -> BoxStream<'static, Result<String, TorError>> {
        TorClient::bootstrap_events(self)
            .map(|status| match status.blocked() {
                Some(blockage) => {
                    blocked(blockage.kind(), &blockage).map_or(Ok(status.to_string()), Err)
                }
                None => Ok(status.to_string()),
            })
            .boxed()
    }

    fn connect(&self, host: String, port: u16) -> BoxFuture<'_, Result<Box<dyn Io>, TorError>> {
        async move {
            let stream: DataStream = TorClient::connect(self, (host, port)).await?;
            Ok(Box::new(stream) as Box<dyn Io>)
        }
        .boxed()
    }
}

/// The failure of a bootstrap that Arti reports blocked by `kind`, when it
/// cannot succeed until the device changes: a skewed clock, against which
/// relays' certificates and the directory cannot be checked. `torKind` is
/// `ClockSkew`, and the message holds Arti's `blockage` text.
#[cfg(feature = "tor")]
pub(crate) fn blocked(kind: BlockageKind, blockage: &impl std::fmt::Display) -> Option<TorError> {
    matches!(kind, BlockageKind::ClockSkewed).then(|| TorError {
        kind: Some("ClockSkew".into()),
        ..TorError::new(
            ErrorCode::NetworkError,
            format!("Tor cannot bootstrap: {blockage}"),
        )
    })
}

/// A route without Tor, over the plain network.
///
/// Unless `allow_private` is set, it refuses every address that is not
/// globally routable: it checks each address the name resolves to and
/// connects only to one that passed.
pub(crate) struct Plain {
    pub(crate) allow_private: bool,
}

impl Tor for Plain {
    fn isolated(&self) -> Arc<dyn Tor> {
        Arc::new(Plain {
            allow_private: self.allow_private,
        })
    }

    fn bootstrap(&self) -> BoxFuture<'_, Result<(), TorError>> {
        futures_util::future::ok(()).boxed()
    }

    fn bootstrap_events(&self) -> BoxStream<'static, Result<String, TorError>> {
        futures_util::stream::empty().boxed()
    }

    fn connect(&self, host: String, port: u16) -> BoxFuture<'_, Result<Box<dyn Io>, TorError>> {
        async move {
            let network = |message: String| TorError::new(ErrorCode::NetworkError, message);
            let addresses = tokio::net::lookup_host((host.as_str(), port))
                .await
                .map_err(|e| network(format!("cannot resolve the destination: {e}")))?;
            let mut failure = None;
            for address in addresses {
                if !self.allow_private && !is_global(address.ip()) {
                    continue;
                }
                match tokio::net::TcpStream::connect(address).await {
                    Ok(stream) => return Ok(Box::new(stream) as Box<dyn Io>),
                    Err(e) => failure = Some(network(e.to_string())),
                }
            }
            Err(failure.unwrap_or(TorError::new(
                ErrorCode::PermissionDenied,
                "the destination is not on a globally routable address, and private networks \
                 are not allowed",
            )))
        }
        .boxed()
    }
}

/// One Tor client and the workers using it.
pub(crate) struct SharedClient {
    /// The Arti client, which [`recover`](Self::recover) replaces when Arti
    /// cannot load its persistent state. Empty after a recovery that could
    /// not take Arti's state lock, until [`tor`](Self::tor) creates another.
    tor: Mutex<Option<Arc<dyn Tor>>>,
    #[cfg(feature = "tor")]
    config: Option<TorConfig>,
    /// The workers an obsolete-software failure ends.
    workers: Mutex<Vec<Weak<Shared>>>,
}

/// The live client for each canonical directory pair.
#[cfg(feature = "tor")]
static CLIENTS: LazyLock<Mutex<HashMap<TorConfig, Weak<SharedClient>>>> =
    LazyLock::new(Mutex::default);

/// Set once the Tor network no longer supports this client: every later Tor
/// worker in the process fails with it, whatever its directories.
static OBSOLETE: OnceLock<Error> = OnceLock::new();

impl SharedClient {
    pub(crate) fn new(tor: Arc<dyn Tor>) -> Arc<Self> {
        Arc::new(Self {
            tor: Mutex::new(Some(tor)),
            #[cfg(feature = "tor")]
            config: None,
            workers: Mutex::default(),
        })
    }

    /// The client for the directories in `config`, created on first use on
    /// the current Tokio runtime.
    #[cfg(feature = "tor")]
    pub(crate) fn for_config(config: TorConfig) -> Result<Arc<Self>, Error> {
        if let Some(error) = OBSOLETE.get() {
            return Err(error.clone());
        }
        crate::paths::check([config.state_dir.as_path(), config.cache_dir.as_path()])?;
        let key = config.key();
        let mut clients = CLIENTS.lock().expect("client registry lock");
        if let Some(client) = clients.get(&key).and_then(Weak::upgrade) {
            return Ok(client);
        }
        let tor = match create(&config) {
            Err(error) if error.corrupted() => match move_state_aside(&config.state_dir) {
                Some(moves) => {
                    for moved in moves {
                        tracing::warn!(target: "anon_rpc", "{moved}");
                    }
                    create(&config)
                }
                None => Err(error),
            },
            created => created,
        }
        .map_err(classify)?;
        let client = Arc::new(Self {
            tor: Mutex::new(Some(tor)),
            config: Some(config),
            workers: Mutex::default(),
        });
        clients.insert(key, Arc::downgrade(&client));
        Ok(client)
    }

    /// Add `worker` to the workers an obsolete-software failure ends.
    pub(crate) fn register(&self, worker: &Arc<Shared>) {
        let mut workers = self.workers.lock().expect("client workers lock");
        workers.retain(|w| w.strong_count() > 0);
        workers.push(Arc::downgrade(worker));
    }

    /// The Arti client, which a worker isolates.
    pub(crate) fn tor(&self) -> Result<Arc<dyn Tor>, TorError> {
        #[cfg_attr(not(feature = "tor"), allow(unused_mut))]
        let mut tor = self.tor.lock().expect("client lock");
        #[cfg(feature = "tor")]
        if let (None, Some(config)) = (&*tor, &self.config) {
            *tor = Some(create(config)?);
        }
        Ok(tor
            .clone()
            .expect("a client without directories is never emptied"))
    }

    /// Drop `poisoned`, this client's Arti client, which could not load its
    /// persistent state, and move the state aside, so that [`tor`](Self::tor)
    /// creates a new client. Returns the moves, or `None` when nothing moved,
    /// because the client has no directories or Arti's state lock is held:
    /// by another process, or by a clone of the poisoned client that a
    /// worker of this process still holds, whose own recovery then moves it.
    pub(crate) fn recover(&self, poisoned: Arc<dyn Tor>) -> Option<Vec<String>> {
        #[cfg(feature = "tor")]
        if let Some(config) = &self.config {
            let mut tor = self.tor.lock().expect("client lock");
            // Another worker on this client has already replaced it.
            if tor.as_ref().is_some_and(|tor| !Arc::ptr_eq(tor, &poisoned)) {
                return Some(Vec::new());
            }
            *tor = None;
            drop(poisoned);
            return move_state_aside(&config.state_dir);
        }
        let _ = poisoned;
        None
    }

    /// Classify a failure from this client. An obsolete-software failure ends
    /// every worker on the client, and every later worker in the process.
    pub(crate) fn error(&self, error: TorError) -> Error {
        if !error.obsolete {
            return classify(error);
        }
        let obsolete = OBSOLETE
            .get_or_init(|| {
                Error::new(
                    ErrorCode::Unsupported,
                    "the Tor network no longer supports this version of the Tor client; \
                     update anon-rpc to a release with a current arti-client",
                )
            })
            .clone();
        let workers = std::mem::take(&mut *self.workers.lock().expect("client workers lock"));
        self.forget();
        for worker in workers.iter().filter_map(Weak::upgrade) {
            worker.fail(obsolete.clone());
        }
        obsolete
    }

    /// Remove this client from the registry, so that the next worker for its
    /// directories creates a new one.
    fn forget(&self) {
        #[cfg(feature = "tor")]
        if let Some(config) = &self.config {
            let key = config.key();
            let mut clients = CLIENTS.lock().expect("client registry lock");
            if clients
                .get(&key)
                .is_some_and(|c| std::ptr::eq(c.as_ptr(), self))
            {
                clients.remove(&key);
            }
        }
    }
}

/// A new Arti client for the directories in `config`, on the current Tokio
/// runtime.
#[cfg(feature = "tor")]
fn create(config: &TorConfig) -> Result<Arc<dyn Tor>, TorError> {
    install_crypto_provider();
    let tor_config: TorClientConfig =
        TorClientConfigBuilder::from_directories(&config.state_dir, &config.cache_dir)
            .build()
            .map_err(|e| {
                TorError::new(ErrorCode::NetworkError, format!("Tor configuration: {e}"))
            })?;
    Ok(TorClient::builder()
        .config(tor_config)
        .create_unbootstrapped()?)
}

/// Move each active state file (`*.json` directly in `<state_dir>/state`)
/// to `<file>.<n>`, the first unused `n` from 0, as C tor moves aside a
/// state file it cannot load, while this process holds Arti's state lock,
/// taken as Arti takes it. Returns a message naming each move, or `None`
/// when another process or handle holds the lock.
#[cfg(feature = "tor")]
fn move_state_aside(state_dir: &Path) -> Option<Vec<String>> {
    let state = state_dir.join("state");
    let _lock = fslock_guard::LockFileGuard::try_lock(state.join("state.lock")).ok()??;
    let mut moves = Vec::new();
    for entry in std::fs::read_dir(&state).ok()?.flatten() {
        let path = entry.path();
        if path.extension() != Some("json".as_ref())
            || !entry.file_type().is_ok_and(|kind| kind.is_file())
        {
            continue;
        }
        let saved = (0..)
            .map(|n| path.with_extension(format!("json.{n}")))
            .find(|saved| !saved.exists())
            .expect("an unused name");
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

/// A route's failure, with Arti's kind as `torKind`, so a host can tell an
/// exit that failed to open a stream, where a new `anonOptions.isolationKey`
/// gets a new circuit, from a destination that refused it.
fn classify(error: TorError) -> Error {
    let failure = Error::new(error.code, error.message);
    match error.kind {
        Some(kind) => failure.with_details(vec![("torKind".into(), Value::String(kind))]),
        None => failure,
    }
}

/// Install `ring` as the process-wide rustls provider, which both Arti and
/// this crate's TLS use, unless the process already chose one.
pub(crate) fn install_crypto_provider() {
    let _ = rustls::crypto::ring::default_provider().install_default();
}
