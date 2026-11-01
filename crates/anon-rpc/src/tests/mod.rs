//! Worker tests over local servers. A fake Tor client dials `127.0.0.1` on
//! the requested port, so URLs use `localhost` and each port is an origin.

#[cfg(feature = "alloy")]
mod alloy;
mod fetch;
mod kps;
mod kps_interop;
mod lifecycle;
mod redirect;
mod replacing;
mod specifier;
#[cfg(feature = "tor")]
mod tor_client;
mod worker_host;

use std::{
    convert::Infallible,
    future::Future,
    sync::{
        Arc, Mutex,
        atomic::{AtomicUsize, Ordering},
    },
};

use bytes::Bytes;
use futures_util::{FutureExt as _, StreamExt as _, future::BoxFuture, stream::BoxStream};
use http::{Request, Response, StatusCode};
use http_body_util::{BodyExt as _, StreamBody, combinators::UnsyncBoxBody};
use hyper::body::{Frame, Incoming};
use hyper_util::rt::TokioIo;
use tokio::{net::TcpListener, sync::watch};

use crate::{
    AnonRpcWorker, Body, ErrorCode,
    tor::{Io, SharedClient, Tor, TorError},
};

/// A Tor client whose bootstrap the test controls and whose streams are
/// plain local TCP connections.
pub(super) struct Fake {
    state: Arc<FakeState>,
    pub(super) client: Arc<SharedClient>,
}

struct FakeState {
    bootstrap: watch::Sender<Option<Result<(), TorError>>>,
    refuse: Mutex<Option<TorError>>,
    /// Why the bootstrap cannot succeed, as its status reports it.
    blocked: Mutex<Option<TorError>>,
    /// Streams still to fail, as an exit ending a stream does.
    resets: AtomicUsize,
    /// Isolated clients made, each of which builds separate circuits.
    isolations: AtomicUsize,
}

struct FakeTor(Arc<FakeState>);

impl Fake {
    /// A client that has already bootstrapped.
    pub(super) fn ready() -> Self {
        let fake = Self::gated();
        fake.open(Ok(()));
        fake
    }

    /// A client whose bootstrap waits for [`Fake::open`].
    pub(super) fn gated() -> Self {
        let state = Arc::new(FakeState {
            bootstrap: watch::Sender::new(None),
            refuse: Mutex::new(None),
            blocked: Mutex::new(None),
            resets: AtomicUsize::new(0),
            isolations: AtomicUsize::new(0),
        });
        let client = SharedClient::new(Arc::new(FakeTor(state.clone())));
        Self { state, client }
    }

    pub(super) fn worker(&self) -> AnonRpcWorker {
        self.worker_with_tls(&crate::fetch::TLS)
    }

    /// A worker whose TLS configuration copies `base`.
    pub(super) fn worker_with_tls(&self, base: &rustls::ClientConfig) -> AnonRpcWorker {
        let client = self.client.clone();
        AnonRpcWorker::start(async move { Ok(client) }, crate::fetch::worker_tls(base))
    }

    pub(super) fn open(&self, outcome: Result<(), TorError>) {
        self.state.bootstrap.send_replace(Some(outcome));
    }

    /// Fail every later stream with `error`.
    pub(super) fn refuse(&self, error: TorError) {
        *self.state.refuse.lock().unwrap() = Some(error);
    }

    /// Report the bootstrap blocked by `error` to workers started later.
    pub(super) fn block(&self, error: TorError) {
        *self.state.blocked.lock().unwrap() = Some(error);
    }

    /// Fail the next `count` streams with a network error.
    pub(super) fn reset(&self, count: usize) {
        self.state.resets.store(count, Ordering::SeqCst);
    }

    /// The isolated clients made so far.
    pub(super) fn isolations(&self) -> usize {
        self.state.isolations.load(Ordering::SeqCst)
    }
}

impl Tor for FakeTor {
    fn isolated(&self) -> Arc<dyn Tor> {
        self.0.isolations.fetch_add(1, Ordering::SeqCst);
        Arc::new(FakeTor(self.0.clone()))
    }

    fn bootstrap(&self) -> BoxFuture<'_, Result<(), TorError>> {
        let mut outcome = self.0.bootstrap.subscribe();
        async move {
            outcome
                .wait_for(Option::is_some)
                .await
                .unwrap()
                .clone()
                .unwrap()
        }
        .boxed()
    }

    fn bootstrap_events(&self) -> BoxStream<'static, Result<String, TorError>> {
        let blocked = self.0.blocked.lock().unwrap().clone();
        futures_util::stream::iter(blocked.map(Err)).boxed()
    }

    fn connect(&self, _host: String, port: u16) -> BoxFuture<'_, Result<Box<dyn Io>, TorError>> {
        async move {
            if let Some(error) = self.0.refuse.lock().unwrap().clone() {
                return Err(error);
            }
            // `try_update` replaces it from Rust 1.99, above the crate's
            // rust-version.
            #[allow(deprecated)]
            let reset = self
                .0
                .resets
                .fetch_update(Ordering::SeqCst, Ordering::SeqCst, |n| n.checked_sub(1));
            if reset.is_ok() {
                return Err(TorError::new(
                    ErrorCode::NetworkError,
                    "Received an END cell with reason CONNRESET",
                ));
            }
            let stream = tokio::net::TcpStream::connect(("127.0.0.1", port))
                .await
                .map_err(|e| TorError::new(ErrorCode::NetworkError, e.to_string()))?;
            Ok(Box::new(stream) as Box<dyn Io>)
        }
        .boxed()
    }
}

/// Run test `name` (its path, such as `tests::lifecycle::name`) again in a
/// process of its own, for a test that sets process-wide state. True in that
/// process, where the test goes on; false in the one that started it.
pub(super) fn in_own_process(name: &str) -> bool {
    const OWN_PROCESS: &str = "ANON_RPC_TEST_OWN_PROCESS";
    if std::env::var_os(OWN_PROCESS).is_some() {
        return true;
    }
    let output = std::process::Command::new(std::env::current_exe().unwrap())
        .args([name, "--exact", "--nocapture"])
        .env(OWN_PROCESS, "1")
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        output.status.success() && stdout.contains("1 passed"),
        "{name} in its own process:\n{stdout}{}",
        String::from_utf8_lossy(&output.stderr)
    );
    false
}

pub(super) type TestBody = UnsyncBoxBody<Bytes, Infallible>;

/// A local HTTP/1.1 server that counts the connections it accepts.
pub(super) struct Server {
    pub(super) port: u16,
    pub(super) connections: Arc<AtomicUsize>,
}

impl Server {
    pub(super) fn url(&self, path: &str) -> String {
        format!("http://localhost:{}{path}", self.port)
    }

    pub(super) fn connections(&self) -> usize {
        self.connections.load(Ordering::SeqCst)
    }
}

pub(super) async fn serve<F, Fut>(handler: F) -> Server
where
    F: Fn(Request<Incoming>) -> Fut + Clone + Send + Sync + 'static,
    Fut: Future<Output = Response<TestBody>> + Send + 'static,
{
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let port = listener.local_addr().unwrap().port();
    let connections = Arc::new(AtomicUsize::new(0));
    let counter = connections.clone();
    tokio::spawn(async move {
        loop {
            let (stream, _) = listener.accept().await.unwrap();
            counter.fetch_add(1, Ordering::SeqCst);
            let handler = handler.clone();
            tokio::spawn(async move {
                let service = hyper::service::service_fn(move |request| {
                    let response = handler(request);
                    async move { Ok::<_, Infallible>(response.await) }
                });
                let _ = hyper::server::conn::http1::Builder::new()
                    .serve_connection(TokioIo::new(stream), service)
                    .await;
            });
        }
    });
    Server { port, connections }
}

pub(super) fn text(status: StatusCode, body: impl Into<Bytes>) -> Response<TestBody> {
    let mut response = Response::new(
        http_body_util::Full::new(body.into())
            .map_err(|never| match never {})
            .boxed_unsync(),
    );
    *response.status_mut() = status;
    response
}

/// A response body that sends what arrives on `chunks` and ends when the
/// channel closes.
pub(super) fn streaming(chunks: tokio::sync::mpsc::Receiver<Bytes>) -> Response<TestBody> {
    let frames = futures_util::stream::unfold(chunks, |mut chunks| async move {
        let chunk = chunks.recv().await?;
        Some((Ok(Frame::data(chunk)), chunks))
    });
    Response::new(StreamBody::new(frames).boxed_unsync())
}

pub(super) fn get(url: &str) -> Request<Body> {
    Request::get(url).body(Body::empty()).unwrap()
}

pub(super) async fn read_text(response: Response<Body>) -> String {
    let bytes = response.into_body().collect().await.unwrap().to_bytes();
    String::from_utf8(bytes.to_vec()).unwrap()
}
