//! The embedded worker host: a hash-pinned worker bundle, read from its
//! specifier or supplied whole, running in a QuickJS sandbox that serves this
//! worker's fetches through the capability API (§7).

mod pipe;
pub(crate) mod policy;
mod rpc;
mod sandbox;
mod storage;
mod value;

use std::{
    fmt,
    path::PathBuf,
    str::FromStr,
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering},
    },
};

use http::{Request, Response};
use http_body::Body as _;
use tokio::sync::{mpsc, oneshot};

pub use rpc::{HttpRpcProvider, RpcProvider};
pub use value::Value;

use crate::{
    AnonRpcWorker, Body, Error, ErrorCode, Redirect, RequestFields,
    fetch::{TLS, worker_tls},
    specifier::{self, keccak256},
    worker::Shared,
};

/// The address of a worker's specifier contract.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Address([u8; 20]);

impl Address {
    /// The address's 20 bytes.
    pub fn as_bytes(&self) -> &[u8; 20] {
        &self.0
    }
}

impl From<[u8; 20]> for Address {
    fn from(bytes: [u8; 20]) -> Self {
        Self(bytes)
    }
}

impl FromStr for Address {
    type Err = Error;

    /// Parse `0x` and 40 hexadecimal digits, in any case.
    fn from_str(text: &str) -> Result<Self, Error> {
        let invalid = || {
            Error::new(
                ErrorCode::Unsupported,
                "an address is 0x followed by 40 hexadecimal digits",
            )
        };
        let digits = text.strip_prefix("0x").ok_or_else(invalid)?;
        let bytes = hex(digits).ok_or_else(invalid)?;
        Ok(Self(bytes.try_into().map_err(|_| invalid())?))
    }
}

impl fmt::Display for Address {
    /// `0x` and 40 lowercase hexadecimal digits.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "0x{}", to_hex(&self.0))
    }
}

impl fmt::Debug for Address {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Address({self})")
    }
}

/// How to start a worker from its specifier contract (§5).
#[derive(Clone)]
#[non_exhaustive]
pub struct WorkerInit {
    /// The specifier contract.
    pub address: Address,
    /// Delivered to the worker as `anonRpcWorker.config`; `None` delivers
    /// `undefined`.
    pub config: Option<Value>,
    /// Reads the specifier. Its requests are not anonymized.
    pub rpc_provider: Arc<dyn RpcProvider>,
    /// The chain the specifier contract is published on, which is the chain
    /// `rpc_provider` must answer for. When set, the worker asks the
    /// provider for `eth_chainId` before reading the specifier and fails
    /// with [`ErrorCode::ProtocolError`](crate::ErrorCode) on any other
    /// chain. It does not limit the chains the worker's fetches reach.
    pub specifier_chain_id: Option<u64>,
    /// The bundle hash this host requires. When set, the worker compares it
    /// with the specifier's `workerHash()` before fetching any bundle and
    /// fails with [`ErrorCode::ProtocolError`](crate::ErrorCode) when they
    /// differ, so an onchain change of the pinned code cannot reach a host
    /// that has not accepted it.
    pub expected_worker_hash: Option<[u8; 32]>,
    /// Where the worker's storage lives, shared by every worker that uses the
    /// same directory and scoped within it to the specifier address.
    pub storage_dir: PathBuf,
    /// Let the worker's `fetch` reach loopback and private networks.
    pub allow_private_networks: bool,
}

impl WorkerInit {
    /// No config, storage in `<platform data dir>/anon-rpc/worker-storage`,
    /// and private networks refused.
    pub fn new(address: Address, rpc_provider: Arc<dyn RpcProvider>) -> Self {
        Self {
            address,
            config: None,
            rpc_provider,
            specifier_chain_id: None,
            expected_worker_hash: None,
            storage_dir: default_storage_dir(),
            allow_private_networks: false,
        }
    }
}

impl fmt::Debug for WorkerInit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WorkerInit")
            .field("address", &self.address)
            .field("config", &self.config)
            .field("specifier_chain_id", &self.specifier_chain_id)
            .field(
                "expected_worker_hash",
                &self
                    .expected_worker_hash
                    .map(|hash| format!("0x{}", to_hex(&hash))),
            )
            .field("storage_dir", &self.storage_dir)
            .field("allow_private_networks", &self.allow_private_networks)
            .finish_non_exhaustive()
    }
}

/// How to start a worker from bundle bytes already in hand.
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct BundleInit {
    /// Delivered to the worker as `anonRpcWorker.config`; `None` delivers
    /// `undefined`.
    pub config: Option<Value>,
    /// Where the worker's storage lives, scoped within it to the bundle's
    /// hash.
    pub storage_dir: PathBuf,
    /// Let the worker's `fetch` reach loopback and private networks.
    pub allow_private_networks: bool,
}

impl Default for BundleInit {
    /// No config, storage in `<platform data dir>/anon-rpc/worker-storage`,
    /// and private networks refused.
    fn default() -> Self {
        Self {
            config: None,
            storage_dir: default_storage_dir(),
            allow_private_networks: false,
        }
    }
}

fn default_storage_dir() -> PathBuf {
    dirs::data_dir()
        .unwrap_or_default()
        .join("anon-rpc/worker-storage")
}

/// Where a worker's bundle comes from.
enum Source {
    Specifier {
        address: Address,
        provider: Arc<dyn RpcProvider>,
        chain_id: Option<u64>,
        expected_hash: Option<[u8; 32]>,
    },
    Bundle(Vec<u8>),
}

/// What the sandbox needs beyond the bundle.
pub(crate) struct Settings {
    config: Option<Value>,
    storage_dir: PathBuf,
    allow_private_networks: bool,
}

impl AnonRpcWorker {
    /// Start a worker from its specifier contract, as the JavaScript
    /// `new AnonRpcWorker(init)` does, and return at once.
    ///
    /// The worker checks the provider's chain when
    /// `init.specifier_chain_id` is set, reads `workerHash()` and
    /// `workerResolvers()` through `init.rpc_provider`, checks the hash
    /// against `init.expected_worker_hash` when that is set, fetches the
    /// bundle from the first resolver that serves bytes with that hash, and
    /// runs it in a sandbox. `ready` fails if no resolver does, if the hash
    /// is not the expected one, or if the worker fails.
    ///
    /// # Panics
    ///
    /// Panics when called outside a Tokio runtime.
    pub fn new(init: WorkerInit) -> AnonRpcWorker {
        Self::embedded(
            Source::Specifier {
                address: init.address,
                provider: init.rpc_provider,
                chain_id: init.specifier_chain_id,
                expected_hash: init.expected_worker_hash,
            },
            Settings {
                config: init.config,
                storage_dir: init.storage_dir,
                allow_private_networks: init.allow_private_networks,
            },
        )
    }

    /// Start a worker from `bundle`, whose keccak256 hash is its identity,
    /// and return at once.
    ///
    /// # Panics
    ///
    /// Panics when called outside a Tokio runtime.
    pub fn from_bundle(bundle: impl Into<Vec<u8>>, init: BundleInit) -> AnonRpcWorker {
        Self::embedded(
            Source::Bundle(bundle.into()),
            Settings {
                config: init.config,
                storage_dir: init.storage_dir,
                allow_private_networks: init.allow_private_networks,
            },
        )
    }

    fn embedded(source: Source, settings: Settings) -> AnonRpcWorker {
        let Ok(runtime) = tokio::runtime::Handle::try_current() else {
            panic!("AnonRpcWorker must be constructed within a Tokio runtime");
        };
        let (sender, receiver) = mpsc::unbounded_channel();
        let shared = Shared::new(
            worker_tls(&TLS),
            Some(Guest {
                sender: sender.clone(),
                next_call: Arc::new(AtomicU64::new(1)),
            }),
        );
        let worker = AnonRpcWorker::with_shared(shared.clone());
        runtime.clone().spawn(async move {
            if settings
                .config
                .as_ref()
                .is_some_and(|config| !config.is_finite())
            {
                shared.fail(Error::new(
                    ErrorCode::Unsupported,
                    "config holds a non-finite number, which anon-rpc does not deliver",
                ));
                return;
            }
            let terminated = shared.terminated().clone();
            let bundle = tokio::select! {
                () = terminated.cancelled() => return,
                bundle = acquire(source) => bundle,
            };
            match bundle {
                Ok((bundle, name)) => {
                    sandbox::start(bundle, name, settings, receiver, sender, shared, runtime);
                }
                Err(error) => shared.fail(error),
            }
        });
        worker
    }
}

/// The bundle and the namespace its storage lives in.
async fn acquire(source: Source) -> Result<(Vec<u8>, String), Error> {
    match source {
        Source::Specifier {
            address,
            provider,
            chain_id,
            expected_hash,
        } => {
            if let Some(chain_id) = chain_id {
                specifier::check_chain(provider.as_ref(), chain_id).await?;
            }
            let pinned = specifier::read(provider.as_ref(), &address).await?;
            if let Some(expected) = expected_hash {
                specifier::check_hash(&pinned, &expected)?;
            }
            let bundle = specifier::fetch(&pinned, specifier::MAX_BUNDLE_BYTES).await?;
            Ok((bundle, address.to_string()))
        }
        Source::Bundle(bundle) => {
            let name = format!("0x{}", to_hex(&keccak256(&bundle)));
            Ok((bundle, name))
        }
    }
}

pub(crate) fn to_hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

pub(crate) fn hex(digits: &str) -> Option<Vec<u8>> {
    if !digits.len().is_multiple_of(2) || !digits.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    (0..digits.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(digits.get(i..i + 2)?, 16).ok())
        .collect()
}

/// The host's side of a sandboxed worker: the channel its fetches reach the
/// guest through.
pub(crate) struct Guest {
    sender: mpsc::UnboundedSender<sandbox::Message>,
    next_call: Arc<AtomicU64>,
}

impl Guest {
    /// Queue `request` as a call for the guest to accept, and wait for its
    /// response head. Dropping the future withdraws the call, or aborts it
    /// once accepted.
    pub(crate) async fn fetch(
        &self,
        shared: &Arc<Shared>,
        request: Request<Body>,
    ) -> Result<Response<Body>, Error> {
        let (parts, body) = request.into_parts();
        let url = parts.uri.to_string();
        if parts.uri.scheme().is_none() {
            return Err(Error::new(
                ErrorCode::Unsupported,
                "request URL must be absolute",
            ));
        }
        let headers = parts
            .headers
            .iter()
            .map(|(name, value)| {
                (
                    name.as_str().to_owned(),
                    String::from_utf8_lossy(value.as_bytes()).into_owned(),
                )
            })
            .collect();
        let fields = match parts.extensions.get::<RequestFields>() {
            Some(fields) => fields.delivered()?,
            None => Vec::new(),
        };
        let id = self.next_call.fetch_add(1, Ordering::Relaxed);
        let (respond, response) = oneshot::channel();
        let call = sandbox::Call {
            id,
            url,
            method: parts.method.as_str().to_owned(),
            headers,
            redirect: parts.extensions.get::<Redirect>().copied(),
            fields,
            body: (!body.is_end_stream()).then_some(body),
            respond,
        };
        self.sender
            .send(sandbox::Message::Call(call))
            .map_err(|_| shared.terminal_error())?;
        let withdraw = Withdraw {
            sender: self.sender.clone(),
            id: Some(id),
        };
        let response = response.await.map_err(|_| shared.terminal_error())?;
        withdraw.disarm();
        response
    }
}

/// Withdraws or aborts a call whose host-side fetch was dropped.
struct Withdraw {
    sender: mpsc::UnboundedSender<sandbox::Message>,
    id: Option<u64>,
}

impl Withdraw {
    fn disarm(mut self) {
        self.id = None;
    }
}

impl Drop for Withdraw {
    fn drop(&mut self) {
        if let Some(id) = self.id {
            let _ = self.sender.send(sandbox::Message::CallDropped(id));
        }
    }
}
