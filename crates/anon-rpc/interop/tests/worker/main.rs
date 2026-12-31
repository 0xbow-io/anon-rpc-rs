#![expect(
    clippy::disallowed_types,
    reason = "the fake Tor clients and the test servers share counters and switches across threads"
)]

mod fetch;
mod lifecycle;
mod pool;
mod redirect;
mod replacing;

use std::{
    convert::Infallible,
    future::Future,
    net::SocketAddr,
    pin::Pin,
    sync::{
        Arc, Mutex,
        atomic::{AtomicUsize, Ordering},
    },
    task::{Context, Poll},
    time::Duration,
};

use anon_rpc::{
    AnonRpcWorker, ErrorCode, LogArg, LogEntry, LogLevel, Request, RequestFields, Response, Stream,
    TlsRoots, Value,
    vectors::{Events, Name, Network, NetworkError},
};
use http_body_util::{BodyExt as _, Full, combinators::UnsyncBoxBody};
use hyper::{
    StatusCode,
    body::{Bytes, Frame, Incoming},
};
use hyper_util::rt::TokioIo;
use poll_loop::{BoxFuture, ByteStream, Net};
use tokio::{net::TcpListener, sync::watch};

pub const PROMPTLY: Duration = Duration::from_secs(5);

pub fn network() -> Arc<dyn Net> {
    let config = poll_loop::RuntimeConfig {
        name: "anon-rpc-test-net".to_owned(),
        storage_dir: None,
    };
    Arc::new(poll_loop::Runtime::start(config).unwrap())
}

pub fn tor_error(message: &str) -> NetworkError {
    NetworkError::new(Name::Tor, ErrorCode::NetworkError, message)
}

pub async fn dial(net: &Arc<dyn Net>, port: u16) -> Result<Box<dyn ByteStream>, NetworkError> {
    net.connect(SocketAddr::from(([127, 0, 0, 1], port)))
        .await
        .map_err(|error| tor_error(&error.to_string()))
}

pub struct Fake {
    state: Arc<FakeState>,
}

struct FakeState {
    bootstrap: watch::Sender<Option<Result<(), NetworkError>>>,
    knobs: Mutex<Knobs>,
    net: Arc<dyn Net>,
}

#[derive(Default)]
struct Knobs {
    refuse: Option<NetworkError>,
    events: Vec<Result<String, NetworkError>>,
    open_after_events: bool,
    resets: u32,
    isolations: u32,
}

struct FakeTor(Arc<FakeState>);

impl Fake {
    pub fn ready() -> Fake {
        let fake = Fake::gated();
        fake.open(Ok(()));
        fake
    }

    pub fn gated() -> Fake {
        Fake::gated_on(network())
    }

    pub fn ready_on(net: Arc<dyn Net>) -> Fake {
        let fake = Fake::gated_on(net);
        fake.open(Ok(()));
        fake
    }

    fn gated_on(net: Arc<dyn Net>) -> Fake {
        Fake {
            state: Arc::new(FakeState {
                bootstrap: watch::Sender::new(None),
                knobs: Mutex::new(Knobs::default()),
                net,
            }),
        }
    }

    pub fn worker(&self) -> AnonRpcWorker {
        let tor = Arc::new(FakeTor(self.state.clone()));
        AnonRpcWorker::for_tests(tor, Some(self.state.net.clone()), None)
    }

    pub fn worker_trusting(&self, root_der: &[u8]) -> AnonRpcWorker {
        let roots = TlsRoots::from_der_roots(root_der).unwrap();
        self.worker_sharing(&roots)
    }

    pub fn worker_sharing(&self, roots: &TlsRoots) -> AnonRpcWorker {
        let tor = Arc::new(FakeTor(self.state.clone()));
        AnonRpcWorker::for_tests(tor, Some(self.state.net.clone()), Some(roots))
    }

    pub fn open(&self, outcome: Result<(), NetworkError>) {
        self.state.bootstrap.send_replace(Some(outcome));
    }

    pub fn refuse(&self, error: NetworkError) {
        self.state.knobs.lock().unwrap().refuse = Some(error);
    }

    pub fn report(&self, events: Vec<Result<String, NetworkError>>) {
        self.state.knobs.lock().unwrap().events = events;
    }

    pub fn report_then_open(&self, events: Vec<Result<String, NetworkError>>) {
        let mut knobs = self.state.knobs.lock().unwrap();
        knobs.events = events;
        knobs.open_after_events = true;
    }

    pub fn reset(&self, count: u32) {
        self.state.knobs.lock().unwrap().resets = count;
    }

    pub fn isolations(&self) -> u32 {
        self.state.knobs.lock().unwrap().isolations
    }
}

struct Listed {
    events: std::vec::IntoIter<Result<String, NetworkError>>,
    then_open: Option<Arc<FakeState>>,
}

impl Stream for Listed {
    type Item = Result<String, NetworkError>;

    fn poll_next(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Option<Self::Item>> {
        let this = self.get_mut();
        let next = this.events.next();
        if next.is_none()
            && let Some(state) = this.then_open.take()
        {
            state.bootstrap.send_replace(Some(Ok(())));
        }
        Poll::Ready(next)
    }
}

impl Network for FakeTor {
    fn name(&self) -> Name {
        Name::Tor
    }

    fn isolated(&self) -> Arc<dyn Network> {
        self.0.knobs.lock().unwrap().isolations += 1;
        Arc::new(FakeTor(self.0.clone()))
    }

    fn bootstrap(&self) -> BoxFuture<Result<(), NetworkError>> {
        let mut outcome = self.0.bootstrap.subscribe();
        Box::pin(async move {
            let opened = outcome.wait_for(Option::is_some).await.unwrap().clone();
            opened.unwrap()
        })
    }

    fn bootstrap_events(&self) -> Events {
        let knobs = self.0.knobs.lock().unwrap();
        Box::pin(Listed {
            events: knobs.events.clone().into_iter(),
            then_open: knobs.open_after_events.then(|| self.0.clone()),
        })
    }

    fn connect(
        &self,
        _host: String,
        port: u16,
    ) -> BoxFuture<Result<Box<dyn ByteStream>, NetworkError>> {
        let state = self.0.clone();
        Box::pin(async move {
            let refused = {
                let mut knobs = state.knobs.lock().unwrap();
                if let Some(error) = knobs.refuse.clone() {
                    Some(error)
                } else if knobs.resets > 0 {
                    knobs.resets -= 1;
                    Some(tor_error("Received an END cell with reason CONNRESET"))
                } else {
                    None
                }
            };
            if let Some(error) = refused {
                return Err(error);
            }
            dial(&state.net, port).await
        })
    }
}

pub type TestBody = UnsyncBoxBody<Bytes, Infallible>;
pub type HttpResponse = hyper::Response<TestBody>;

pub struct Server {
    pub port: u16,
    connections: Arc<AtomicUsize>,
}

impl Server {
    pub fn url(&self, path: &str) -> String {
        format!("http://localhost:{}{path}", self.port)
    }

    pub fn connections(&self) -> usize {
        self.connections.load(Ordering::SeqCst)
    }
}

pub async fn serve<F, Fut>(handler: F) -> Server
where
    F: Fn(hyper::Request<Incoming>) -> Fut + Clone + Send + Sync + 'static,
    Fut: Future<Output = HttpResponse> + Send + 'static,
{
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let port = listener.local_addr().unwrap().port();
    let connections = Arc::new(AtomicUsize::new(0));
    let counter = connections.clone();
    tokio::spawn(async move {
        while let Ok((stream, _)) = listener.accept().await {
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

pub async fn ok_server() -> Server {
    serve(|_| async { text(StatusCode::OK, "ok") }).await
}

pub fn text(status: StatusCode, body: impl Into<Bytes>) -> HttpResponse {
    let mut response = hyper::Response::new(
        Full::new(body.into())
            .map_err(|never| match never {})
            .boxed_unsync(),
    );
    *response.status_mut() = status;
    response
}

struct Streaming(tokio::sync::mpsc::Receiver<Bytes>);

impl hyper::body::Body for Streaming {
    type Data = Bytes;
    type Error = Infallible;

    fn poll_frame(
        self: Pin<&mut Self>,
        cx: &mut Context<'_>,
    ) -> Poll<Option<Result<Frame<Bytes>, Infallible>>> {
        self.get_mut()
            .0
            .poll_recv(cx)
            .map(|chunk| chunk.map(|chunk| Ok(Frame::data(chunk))))
    }
}

pub fn streaming(chunks: tokio::sync::mpsc::Receiver<Bytes>) -> HttpResponse {
    hyper::Response::new(Streaming(chunks).boxed_unsync())
}

pub fn get(url: &str) -> Request {
    Request::get(url)
}

pub fn keyed(url: &str, key: &str) -> Request {
    Request::get(url).with_fields(anon_options(key))
}

pub fn anon_options(key: &str) -> RequestFields {
    RequestFields(vec![(
        "anonOptions".into(),
        Value::Map(vec![("isolationKey".into(), Value::String(key.into()))]),
    )])
}

pub async fn read_text(response: Response) -> String {
    let bytes = response.into_body().bytes().await.unwrap();
    String::from_utf8(bytes).unwrap()
}

pub fn info(message: &str) -> LogEntry {
    LogEntry {
        level: LogLevel::Info,
        args: vec![LogArg::String(message.to_owned())],
    }
}

pub fn tor_kind(error: &anon_rpc::Error) -> Option<&str> {
    error
        .details()
        .iter()
        .find_map(|(name, value)| match value {
            Value::String(kind) if name == "torKind" => Some(kind.as_str()),
            _ => None,
        })
}
