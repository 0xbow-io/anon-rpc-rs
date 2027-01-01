use std::{
    sync::{
        Arc, Mutex,
        atomic::{AtomicUsize, Ordering},
    },
    time::Duration,
};

use anon_rpc::{
    AnonRpcWorker, Error, ErrorCode, ReplacingOptions, RequestFields, Value,
    vectors::{Events, Name, Network, NetworkError, NoEvents},
};
use hyper::body::Bytes;
use poll_loop::{BoxFuture, ByteStream, Net};
use tokio::{
    sync::watch,
    time::{sleep, timeout},
};

use super::{
    PROMPTLY, Server, dial, get, keyed, network, ok_server, read_text, serve, streaming, text,
    tor_error,
};

const CLOSE_WAIT_MS: u64 = 200;
const CLOSE_POLL_MS: u64 = 5;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Answer {
    Ok,
    Fail,
    Refuse,
    Hang,
}

pub type Route = Arc<dyn Fn(u16) -> Answer + Send + Sync>;

struct RouteTor {
    route: Route,
    ready: watch::Receiver<Option<bool>>,
    net: Arc<dyn Net>,
}

impl Network for RouteTor {
    fn name(&self) -> Name {
        Name::Tor
    }

    fn isolated(&self) -> Arc<dyn Network> {
        Arc::new(RouteTor {
            route: self.route.clone(),
            ready: self.ready.clone(),
            net: self.net.clone(),
        })
    }

    fn bootstrap(&self) -> BoxFuture<Result<(), NetworkError>> {
        let mut ready = self.ready.clone();
        Box::pin(async move {
            match *ready.wait_for(Option::is_some).await.unwrap() {
                Some(true) => Ok(()),
                _ => Err(tor_error("no guard answered")),
            }
        })
    }

    fn bootstrap_events(&self) -> Events {
        Box::pin(NoEvents)
    }

    fn connect(
        &self,
        _host: String,
        port: u16,
    ) -> BoxFuture<Result<Box<dyn ByteStream>, NetworkError>> {
        let answer = (self.route)(port);
        let net = self.net.clone();
        Box::pin(async move {
            match answer {
                Answer::Ok => dial(&net, port).await,
                Answer::Fail => Err(NetworkError {
                    kind: Some("RemoteStreamError".into()),
                    ..tor_error("no route")
                }),
                Answer::Refuse => Err(NetworkError {
                    kind: Some("RemoteConnectionRefused".into()),
                    ..tor_error("refused")
                }),
                Answer::Hang => std::future::pending().await,
            }
        })
    }
}

#[derive(Clone)]
pub struct Workers {
    state: Arc<Mutex<WorkersState>>,
    net: Arc<dyn Net>,
}

struct WorkersState {
    started: Vec<AnonRpcWorker>,
    readiness: Vec<watch::Sender<Option<bool>>>,
    routes: Vec<Route>,
    start_as: Option<bool>,
}

impl Workers {
    pub fn new(routes: Vec<Route>) -> Workers {
        Workers {
            state: Arc::new(Mutex::new(WorkersState {
                started: Vec::new(),
                readiness: Vec::new(),
                routes,
                start_as: Some(true),
            })),
            net: network(),
        }
    }

    pub fn start(&self) -> impl Fn() -> AnonRpcWorker + Send + Sync + 'static {
        let workers = self.clone();
        move || {
            let mut state = workers.state.lock().unwrap();
            let n = state.started.len();
            let route = state.routes[n.min(state.routes.len() - 1)].clone();
            let (readiness, ready) = watch::channel(state.start_as);
            let tor = RouteTor {
                route,
                ready,
                net: workers.net.clone(),
            };
            let worker = AnonRpcWorker::for_tests(Arc::new(tor), Some(workers.net.clone()), None);
            state.started.push(worker.clone());
            state.readiness.push(readiness);
            worker
        }
    }

    pub fn start_as(&self, outcome: Option<bool>) {
        self.state.lock().unwrap().start_as = outcome;
    }

    pub fn open(&self, n: usize) {
        self.state.lock().unwrap().readiness[n].send_replace(Some(true));
    }

    pub fn count(&self) -> usize {
        self.state.lock().unwrap().started.len()
    }

    pub fn worker(&self, n: usize) -> AnonRpcWorker {
        self.state.lock().unwrap().started[n].clone()
    }

    pub async fn closed(&self, n: usize, server: &Server) -> bool {
        let worker = self.worker(n);
        let outcome = timeout(
            Duration::from_millis(200),
            worker.fetch(get(&server.url("/"))),
        )
        .await;
        matches!(outcome, Ok(Err(error)) if error.code() == ErrorCode::Closed)
    }

    pub async fn closes(&self, n: usize, server: &Server) -> bool {
        // Bound: one try per CLOSE_POLL_MS until CLOSE_WAIT_MS passes.
        for _ in 0..CLOSE_WAIT_MS / CLOSE_POLL_MS {
            if self.closed(n, server).await {
                return true;
            }
            sleep(Duration::from_millis(CLOSE_POLL_MS)).await;
        }
        false
    }
}

pub fn route(answer: impl Fn(u16) -> Answer + Send + Sync + 'static) -> Route {
    Arc::new(answer)
}

pub fn every(answer: Answer) -> Route {
    route(move |_| answer)
}

pub fn millis(ms: u64) -> Duration {
    Duration::from_millis(ms)
}

pub async fn fetch(worker: &AnonRpcWorker, server: &Server) -> Result<String, Error> {
    let response = timeout(PROMPTLY, worker.fetch(get(&server.url("/"))))
        .await
        .expect("the call settles")?;
    Ok(read_text(response).await)
}

pub async fn streaming_server() -> (Server, tokio::sync::mpsc::Sender<Bytes>) {
    let (chunks, receiver) = tokio::sync::mpsc::channel(4);
    let receiver = Arc::new(Mutex::new(Some(receiver)));
    let server = serve(move |_| {
        let receiver = receiver.lock().unwrap().take();
        async move {
            match receiver {
                Some(receiver) => streaming(receiver),
                None => text(hyper::StatusCode::OK, "ok"),
            }
        }
    })
    .await;
    (server, chunks)
}

fn replacing(workers: &Workers, options: ReplacingOptions) -> AnonRpcWorker {
    AnonRpcWorker::replacing(workers.start(), options)
}

fn timeouts(call_ms: Option<u64>, ready_ms: Option<u64>) -> ReplacingOptions {
    let mut options = ReplacingOptions::default();
    options.call_timeout = call_ms.map(Duration::from_millis);
    options.ready_timeout = ready_ms.map(Duration::from_millis);
    options
}

#[tokio::test]
async fn starts_a_worker_on_the_first_call_and_keeps_it_while_calls_answer() {
    let server = ok_server().await;
    let workers = Workers::new(vec![every(Answer::Ok)]);
    let worker = replacing(&workers, ReplacingOptions::default());
    assert_eq!(workers.count(), 0);
    assert_eq!(fetch(&worker, &server).await.unwrap(), "ok");
    assert_eq!(fetch(&worker, &server).await.unwrap(), "ok");
    assert_eq!(workers.count(), 1);
}

#[tokio::test]
async fn replaces_a_worker_whose_first_call_fails() {
    let server = ok_server().await;
    let workers = Workers::new(vec![every(Answer::Fail), every(Answer::Ok)]);
    let worker = replacing(&workers, ReplacingOptions::default());
    let error = fetch(&worker, &server).await.unwrap_err();
    assert_eq!(error.code(), ErrorCode::NetworkError);
    assert!(workers.closes(0, &server).await);
    assert_eq!(fetch(&worker, &server).await.unwrap(), "ok");
    assert_eq!(workers.count(), 2);
}

#[tokio::test]
async fn a_failing_host_is_not_the_routes_fault_while_another_hosts_call_waits() {
    let server = ok_server().await;
    let waiting = ok_server().await;
    let hanging = waiting.port;
    let workers = Workers::new(vec![route(move |port| {
        if port == hanging {
            Answer::Hang
        } else {
            Answer::Fail
        }
    })]);
    let worker = replacing(&workers, ReplacingOptions::default());
    let call = tokio::spawn({
        let worker = worker.clone();
        let request = get(&waiting.url("/"));
        async move { worker.fetch(request).await }
    });
    sleep(Duration::from_millis(50)).await;
    assert!(fetch(&worker, &server).await.is_err());
    assert!(!call.is_finished(), "the other host may still answer");
    assert_eq!(workers.count(), 1);
    worker.close();
}

#[tokio::test]
async fn calls_whose_futures_are_dropped_count_for_nothing() {
    let server = ok_server().await;
    let workers = Workers::new(vec![every(Answer::Hang)]);
    let worker = replacing(&workers, ReplacingOptions::default());
    for _ in 0..3 {
        let call = worker.fetch(get(&server.url("/")));
        assert!(timeout(Duration::from_millis(20), call).await.is_err());
    }
    assert_eq!(workers.count(), 1);
    assert!(!workers.closed(0, &server).await);
}

#[tokio::test]
async fn forwarded_entries_the_worker_refuses_count_for_nothing() {
    let server = ok_server().await;
    let workers = Workers::new(vec![every(Answer::Ok)]);
    let worker = replacing(&workers, ReplacingOptions::default());
    for _ in 0..3 {
        let request = get(&server.url("/")).with_fields(RequestFields(vec![(
            "isolationKey".into(),
            Value::String("a top-level key".into()),
        )]));
        let refused = timeout(PROMPTLY, worker.fetch(request))
            .await
            .expect("the call settles")
            .unwrap_err();
        assert_eq!(refused.code(), ErrorCode::Unsupported);
    }
    assert_eq!(fetch(&worker, &server).await.unwrap(), "ok");
    assert_eq!(workers.count(), 1);
}

#[tokio::test]
async fn calls_under_a_key_that_keep_failing_keep_the_worker() {
    let server = ok_server().await;
    let workers = Workers::new(vec![every(Answer::Refuse)]);
    let worker = replacing(&workers, ReplacingOptions::default());
    for _ in 0..3 {
        let error = timeout(PROMPTLY, worker.fetch(keyed(&server.url("/"), "stuck")))
            .await
            .expect("the call settles")
            .unwrap_err();
        assert_eq!(
            error.details(),
            [(
                "torKind".into(),
                Value::String("RemoteConnectionRefused".into())
            )]
        );
    }
    assert_eq!(workers.count(), 1);
    assert!(!workers.closed(0, &server).await);
}

#[tokio::test]
async fn calls_under_a_key_that_time_out_keep_the_worker() {
    let server = ok_server().await;
    let workers = Workers::new(vec![every(Answer::Hang)]);
    let worker = replacing(&workers, timeouts(Some(20), None));
    for _ in 0..3 {
        let error = timeout(PROMPTLY, worker.fetch(keyed(&server.url("/"), "silent")))
            .await
            .expect("the call settles")
            .unwrap_err();
        assert_eq!(error.code(), ErrorCode::Timeout);
    }
    assert_eq!(workers.count(), 1);
}

#[tokio::test]
async fn a_call_under_a_key_replaces_a_worker_that_has_failed() {
    let server = ok_server().await;
    let workers = Workers::new(vec![every(Answer::Ok), every(Answer::Ok)]);
    let worker = replacing(&workers, ReplacingOptions::default());
    let call = |worker: AnonRpcWorker, url: String| async move {
        timeout(PROMPTLY, worker.fetch(keyed(&url, "account:0")))
            .await
            .expect("the call settles")
    };
    call(worker.clone(), server.url("/")).await.unwrap();
    workers
        .worker(0)
        .fail_for_tests(Error::new(ErrorCode::InternalError, "the worker failed"));
    let error = call(worker.clone(), server.url("/")).await.unwrap_err();
    assert_eq!(error.code(), ErrorCode::InternalError);
    call(worker.clone(), server.url("/")).await.unwrap();
    assert_eq!(workers.count(), 2);
}

fn counted(answer: Answer) -> (Route, Arc<AtomicUsize>) {
    let streams = Arc::new(AtomicUsize::new(0));
    let counter = streams.clone();
    let route: Route = Arc::new(move |_| {
        counter.fetch_add(1, Ordering::SeqCst);
        answer
    });
    (route, streams)
}

#[tokio::test]
async fn a_keyed_exit_failure_reaches_the_host_at_its_first_attempt_and_retires_nothing() {
    let server = ok_server().await;
    let (route, streams) = counted(Answer::Fail);
    let workers = Workers::new(vec![route]);
    let worker = replacing(&workers, ReplacingOptions::default());
    let error = timeout(PROMPTLY, worker.fetch(keyed(&server.url("/"), "account:0")))
        .await
        .unwrap()
        .unwrap_err();
    assert!(error.is_tor_exit_failure());
    assert_eq!(streams.load(Ordering::SeqCst), 1);
    assert_eq!(
        workers.worker(0).isolation_keys_for_tests().await,
        ["account:0"]
    );
    assert!(
        !workers.closed(0, &server).await,
        "a keyed exit failure counts for nothing"
    );
}

#[tokio::test]
async fn a_call_that_outlasts_call_timeout_fails_with_timeout_and_replaces_the_worker() {
    let server = ok_server().await;
    let workers = Workers::new(vec![every(Answer::Hang), every(Answer::Ok)]);
    let worker = replacing(&workers, timeouts(Some(50), None));
    let error = fetch(&worker, &server).await.unwrap_err();
    assert_eq!(error.code(), ErrorCode::Timeout);
    assert!(workers.closes(0, &server).await);
    assert_eq!(fetch(&worker, &server).await.unwrap(), "ok");
}

#[tokio::test]
async fn the_call_deadline_starts_once_the_worker_is_ready() {
    let server = ok_server().await;
    let workers = Workers::new(vec![every(Answer::Ok)]);
    workers.start_as(None);
    let worker = replacing(&workers, timeouts(Some(50), None));
    let call = tokio::spawn({
        let worker = worker.clone();
        let request = get(&server.url("/"));
        async move { worker.fetch(request).await }
    });
    sleep(Duration::from_millis(150)).await;
    workers.open(0);
    let response = timeout(PROMPTLY, call).await.unwrap().unwrap().unwrap();
    assert_eq!(read_text(response).await, "ok");
}

#[tokio::test]
async fn a_worker_that_fails_to_start_is_dropped_and_the_next_call_starts_another() {
    let server = ok_server().await;
    let workers = Workers::new(vec![every(Answer::Ok)]);
    workers.start_as(Some(false));
    let worker = replacing(&workers, ReplacingOptions::default());
    let error = fetch(&worker, &server).await.unwrap_err();
    assert_eq!(error.code(), ErrorCode::NetworkError);
    workers.start_as(Some(true));
    assert_eq!(fetch(&worker, &server).await.unwrap(), "ok");
    assert_eq!(workers.count(), 2);
}

#[tokio::test]
async fn a_worker_not_ready_within_ready_timeout_is_closed_and_the_next_call_starts_another() {
    let server = ok_server().await;
    let workers = Workers::new(vec![every(Answer::Ok)]);
    workers.start_as(None);
    let worker = replacing(&workers, timeouts(None, Some(50)));
    let error = fetch(&worker, &server).await.unwrap_err();
    assert_eq!(error.code(), ErrorCode::Timeout);
    assert!(workers.closes(0, &server).await);
    workers.start_as(Some(true));
    assert_eq!(fetch(&worker, &server).await.unwrap(), "ok");
}

#[tokio::test]
async fn close_fails_calls_waiting_for_the_worker_and_every_later_call() {
    let server = ok_server().await;
    let workers = Workers::new(vec![every(Answer::Ok)]);
    workers.start_as(None);
    let worker = replacing(&workers, ReplacingOptions::default());
    let call = tokio::spawn({
        let worker = worker.clone();
        let request = get(&server.url("/"));
        async move { worker.fetch(request).await }
    });
    sleep(Duration::from_millis(50)).await;
    worker.close();
    let error = timeout(PROMPTLY, call).await.unwrap().unwrap().unwrap_err();
    assert_eq!(error.code(), ErrorCode::Closed);
    assert!(workers.closes(0, &server).await);
    assert_eq!(worker.ready().await.unwrap_err().code(), ErrorCode::Closed);
}

#[tokio::test]
async fn a_replacing_worker_has_no_log_of_its_own() {
    let workers = Workers::new(vec![every(Answer::Ok)]);
    let worker = replacing(&workers, ReplacingOptions::default());
    let error = worker.accept_log().await.unwrap_err();
    assert_eq!(error.code(), ErrorCode::Unsupported);
}

#[tokio::test]
async fn dropping_the_last_handle_closes_the_worker_in_use() {
    let server = ok_server().await;
    let workers = Workers::new(vec![every(Answer::Ok)]);
    let worker = replacing(&workers, ReplacingOptions::default());
    worker.ready().await.unwrap();
    drop(worker);
    assert!(workers.closes(0, &server).await);
}

#[tokio::test]
async fn another_start_failure_still_starts_the_next_worker() {
    let server = ok_server().await;
    let workers = Workers::new(vec![every(Answer::Ok)]);
    workers.start_as(Some(false));
    let worker = replacing(&workers, ReplacingOptions::default());
    assert!(fetch(&worker, &server).await.is_err());
    workers.start_as(Some(true));
    assert_eq!(fetch(&worker, &server).await.unwrap(), "ok");
    assert_eq!(workers.count(), 2);
}

#[tokio::test]
async fn a_body_still_open_at_the_call_deadline_fails_with_timeout_and_the_worker_stays() {
    let (slow, chunks) = streaming_server().await;
    let workers = Workers::new(vec![every(Answer::Ok)]);
    let worker = replacing(&workers, timeouts(Some(300), None));
    let response = timeout(PROMPTLY, worker.fetch(get(&slow.url("/"))))
        .await
        .unwrap()
        .unwrap();
    chunks.send(Bytes::from_static(b"part")).await.unwrap();
    let mut body = response.into_body();
    let first = body.next_chunk().await.unwrap().unwrap();
    assert_eq!(first, b"part");
    let error = timeout(PROMPTLY, body.next_chunk())
        .await
        .unwrap()
        .unwrap()
        .unwrap_err();
    assert_eq!(error.code(), ErrorCode::Timeout);
    assert!(!workers.closed(0, &slow).await);
    assert_eq!(fetch(&worker, &slow).await.unwrap(), "ok");
    assert_eq!(workers.count(), 1);
}

#[tokio::test]
async fn a_body_read_after_the_call_deadline_fails_with_timeout_though_data_waits() {
    let (slow, chunks) = streaming_server().await;
    let workers = Workers::new(vec![every(Answer::Ok)]);
    let worker = replacing(&workers, timeouts(Some(300), None));
    let response = timeout(PROMPTLY, worker.fetch(get(&slow.url("/"))))
        .await
        .unwrap()
        .unwrap();
    chunks.send(Bytes::from_static(b"late")).await.unwrap();
    sleep(Duration::from_millis(400)).await;
    let mut body = response.into_body();
    let error = timeout(PROMPTLY, body.next_chunk())
        .await
        .unwrap()
        .unwrap()
        .unwrap_err();
    assert_eq!(error.code(), ErrorCode::Timeout);
}
