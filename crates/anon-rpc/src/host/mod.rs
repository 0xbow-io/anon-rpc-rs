//! The embedded worker host: a worker bundle running in a QuickJS sandbox
//! that serves this worker's fetches through the capability API (§7).

mod pipe;
pub(crate) mod policy;
mod sandbox;
mod value;

use std::sync::{
    Arc,
    atomic::{AtomicU64, Ordering},
};

use http::{Request, Response};
use http_body::Body as _;
use tokio::sync::{mpsc, oneshot};

pub use value::Value;

use crate::{
    AnonRpcWorker, Body, Error, ErrorCode, Redirect,
    fetch::{TLS, worker_tls},
    worker::Shared,
};

/// How to start a worker from bundle bytes already in hand.
#[derive(Clone, Debug, Default)]
#[non_exhaustive]
pub struct BundleInit {
    /// Delivered to the worker as `anonRpcWorker.config`; `None` delivers
    /// `undefined`.
    pub config: Option<Value>,
    /// Let the worker's `fetch` reach loopback and private networks.
    pub allow_private_networks: bool,
}

/// What the sandbox needs beyond the bundle.
pub(crate) struct Settings {
    config: Option<Value>,
    allow_private_networks: bool,
}

impl AnonRpcWorker {
    /// Start a worker from `bundle` and return at once.
    ///
    /// # Panics
    ///
    /// Panics when called outside a Tokio runtime.
    pub fn from_bundle(bundle: impl Into<Vec<u8>>, init: BundleInit) -> AnonRpcWorker {
        Self::embedded(
            bundle.into(),
            Settings {
                config: init.config,
                allow_private_networks: init.allow_private_networks,
            },
        )
    }

    fn embedded(bundle: Vec<u8>, settings: Settings) -> AnonRpcWorker {
        let Ok(runtime) = tokio::runtime::Handle::try_current() else {
            panic!("AnonRpcWorker must be constructed within a Tokio runtime");
        };
        let (sender, receiver) = mpsc::unbounded_channel();
        let worker = AnonRpcWorker::with_shared(Shared::new(
            worker_tls(&TLS),
            Some(Guest {
                sender: sender.clone(),
                next_call: Arc::new(AtomicU64::new(1)),
            }),
        ));
        let shared = worker.shared().clone();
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
            sandbox::start(bundle, settings, receiver, sender, shared, runtime);
        });
        worker
    }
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
        let id = self.next_call.fetch_add(1, Ordering::Relaxed);
        let (respond, response) = oneshot::channel();
        let call = sandbox::Call {
            id,
            url,
            method: parts.method.as_str().to_owned(),
            headers,
            redirect: parts.extensions.get::<Redirect>().copied(),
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
