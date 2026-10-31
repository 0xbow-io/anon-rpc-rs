use std::sync::{Arc, Mutex, Weak};
#[cfg(feature = "tor")]
use std::{collections::HashMap, path::PathBuf, sync::LazyLock};

#[cfg(feature = "tor")]
use arti_client::{
    DataStream, ErrorKind, HasKind as _, TorClient, TorClientConfig, config::TorClientConfigBuilder,
};
use futures_util::{FutureExt as _, StreamExt as _, future::BoxFuture, stream::BoxStream};
use tokio::io::{AsyncRead, AsyncWrite};
#[cfg(feature = "tor")]
use tor_rtcompat::PreferredRuntime;

use crate::{Error, ErrorCode, Value, host::policy::is_global, worker::Shared};

/// Where the Tor client keeps its state and cache.
///
/// Workers created with equal directories share one Tor client: one
/// directory download, one set of guards. Guard state persists in
/// `state_dir` across restarts.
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
    /// `<platform data dir>/anon-rpc/tor-state` and
    /// `<platform cache dir>/anon-rpc/tor-cache`.
    fn default() -> Self {
        Self {
            state_dir: crate::paths::tor_state_dir(None),
            cache_dir: crate::paths::tor_cache_dir(None),
        }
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

    /// The client's bootstrap status, as it changes.
    fn bootstrap_events(&self) -> BoxStream<'static, String>;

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

    fn bootstrap_events(&self) -> BoxStream<'static, String> {
        TorClient::bootstrap_events(self)
            .map(|status| status.to_string())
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

    fn bootstrap_events(&self) -> BoxStream<'static, String> {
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
    tor: Arc<dyn Tor>,
    #[cfg(feature = "tor")]
    config: Option<TorConfig>,
    members: Mutex<Members>,
}

#[derive(Default)]
struct Members {
    obsolete: Option<Error>,
    workers: Vec<Weak<Shared>>,
}

/// The live client for each directory pair.
#[cfg(feature = "tor")]
static CLIENTS: LazyLock<Mutex<HashMap<TorConfig, Weak<SharedClient>>>> =
    LazyLock::new(Mutex::default);

impl SharedClient {
    pub(crate) fn new(tor: Arc<dyn Tor>) -> Arc<Self> {
        Arc::new(Self {
            tor,
            #[cfg(feature = "tor")]
            config: None,
            members: Mutex::default(),
        })
    }

    /// The client for the directories in `config`, created on first use on
    /// the current Tokio runtime.
    #[cfg(feature = "tor")]
    pub(crate) fn for_config(config: TorConfig) -> Result<Arc<Self>, Error> {
        let mut clients = CLIENTS.lock().expect("client registry lock");
        if let Some(client) = clients.get(&config).and_then(Weak::upgrade) {
            return Ok(client);
        }
        install_crypto_provider();
        let tor_config: TorClientConfig =
            TorClientConfigBuilder::from_directories(&config.state_dir, &config.cache_dir)
                .build()
                .map_err(|e| {
                    Error::new(ErrorCode::NetworkError, format!("Tor configuration: {e}"))
                })?;
        let tor = TorClient::builder()
            .config(tor_config)
            .create_unbootstrapped()
            .map_err(|e| classify(TorError::from(e)))?;
        let client = Arc::new(Self {
            tor,
            config: Some(config.clone()),
            members: Mutex::default(),
        });
        clients.insert(config, Arc::downgrade(&client));
        Ok(client)
    }

    /// Add `worker` to the workers an obsolete-software failure ends.
    pub(crate) fn register(&self, worker: &Arc<Shared>) -> Result<(), Error> {
        let mut members = self.members.lock().expect("client members lock");
        if let Some(error) = &members.obsolete {
            return Err(error.clone());
        }
        members.workers.retain(|w| w.strong_count() > 0);
        members.workers.push(Arc::downgrade(worker));
        Ok(())
    }

    pub(crate) fn isolated(&self) -> Arc<dyn Tor> {
        self.tor.isolated()
    }

    /// Classify a failure from this client. An obsolete-software failure ends
    /// every worker on the client.
    pub(crate) fn error(&self, error: TorError) -> Error {
        if !error.obsolete {
            return classify(error);
        }
        let obsolete = Error::new(
            ErrorCode::Unsupported,
            "the Tor network no longer supports this version of the Tor client; \
             update anon-rpc to a release with a current arti-client",
        );
        let workers = {
            let mut members = self.members.lock().expect("client members lock");
            if members.obsolete.is_some() {
                return obsolete;
            }
            members.obsolete = Some(obsolete.clone());
            std::mem::take(&mut members.workers)
        };
        self.forget();
        for worker in workers.iter().filter_map(Weak::upgrade) {
            worker.fail(obsolete.clone());
        }
        obsolete
    }

    /// Remove this client from the registry, so that the next worker for its
    /// directories creates a new one.
    pub(crate) fn forget(&self) {
        #[cfg(feature = "tor")]
        if let Some(config) = &self.config {
            let mut clients = CLIENTS.lock().expect("client registry lock");
            if clients
                .get(config)
                .is_some_and(|c| std::ptr::eq(c.as_ptr(), self))
            {
                clients.remove(config);
            }
        }
    }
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
