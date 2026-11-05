//! Replacing workers and worker pools (SPEC §5.1, §5.2) over workers whose
//! route answers, fails or stops answering per host, as the test chooses.

use std::{
    sync::{
        Arc, Mutex,
        atomic::{AtomicUsize, Ordering},
    },
    time::Duration,
};

use bytes::Bytes;
use futures_util::{FutureExt as _, StreamExt as _, future::BoxFuture, stream::BoxStream};
use http::StatusCode;
use serde_json::Value;
use tokio::{
    sync::watch,
    time::{sleep, timeout},
};

use super::{Server, get, read_text, serve, streaming, text};
use crate::{
    AnonRpcWorker, Error, ErrorCode, ReplacingOptions, RequestFields, WorkerPool,
    WorkerPoolOptions,
    replacing::{Outcome, RouteHealth, host_of},
    tor::{Io, SharedClient, Tor, TorError},
};

const PROMPTLY: Duration = Duration::from_secs(5);
const ROUTE_HEALTH: &str = include_str!("fixtures/route-health.json");

#[derive(Clone, Copy, PartialEq, Eq)]
enum Answer {
    Ok,
    /// The exit fails the stream: a Tor exit failure.
    Fail,
    /// The destination refuses the connection.
    Refuse,
    Hang,
}

/// How a stream to a port answers.
type Route = Arc<dyn Fn(u16) -> Answer + Send + Sync>;

/// A Tor client whose streams answer as `route` says for the port, once
/// `ready` opens.
struct RouteTor {
    route: Route,
    ready: watch::Receiver<Option<bool>>,
}

impl Tor for RouteTor {
    fn isolated(&self) -> Arc<dyn Tor> {
        Arc::new(RouteTor {
            route: self.route.clone(),
            ready: self.ready.clone(),
        })
    }

    fn bootstrap(&self) -> BoxFuture<'_, Result<(), TorError>> {
        let mut ready = self.ready.clone();
        async move {
            match *ready.wait_for(Option::is_some).await.unwrap() {
                Some(true) => Ok(()),
                _ => Err(TorError::new(ErrorCode::NetworkError, "no guard answered")),
            }
        }
        .boxed()
    }

    fn bootstrap_events(&self) -> BoxStream<'static, Result<String, TorError>> {
        futures_util::stream::empty().boxed()
    }

    fn connect(&self, _host: String, port: u16) -> BoxFuture<'_, Result<Box<dyn Io>, TorError>> {
        let answer = (self.route)(port);
        async move {
            match answer {
                Answer::Ok => {
                    let stream = tokio::net::TcpStream::connect(("127.0.0.1", port))
                        .await
                        .map_err(|e| TorError::new(ErrorCode::NetworkError, e.to_string()))?;
                    Ok(Box::new(stream) as Box<dyn Io>)
                }
                Answer::Fail => Err(TorError {
                    kind: Some("RemoteStreamError".into()),
                    ..TorError::new(ErrorCode::NetworkError, "no route")
                }),
                Answer::Refuse => Err(TorError {
                    kind: Some("RemoteConnectionRefused".into()),
                    ..TorError::new(ErrorCode::NetworkError, "refused")
                }),
                Answer::Hang => std::future::pending().await,
            }
        }
        .boxed()
    }
}

/// The workers a start function has made, and how the next ones behave.
#[derive(Clone, Default)]
struct Workers {
    state: Arc<Mutex<WorkersState>>,
}

#[derive(Default)]
struct WorkersState {
    started: Vec<AnonRpcWorker>,
    readiness: Vec<watch::Sender<Option<bool>>>,
    /// The route of the nth worker; the last repeats.
    routes: Vec<Route>,
    /// Whether new workers are ready at once, fail to start, or wait.
    start_as: Option<bool>,
}

impl Workers {
    fn new(routes: Vec<Route>) -> Self {
        let workers = Workers::default();
        {
            let mut state = workers.state.lock().unwrap();
            state.routes = routes;
            state.start_as = Some(true);
        }
        workers
    }

    fn start(&self) -> impl Fn() -> AnonRpcWorker + Send + Sync + 'static {
        let workers = self.clone();
        move || {
            let mut state = workers.state.lock().unwrap();
            let n = state.started.len();
            let route = state.routes[n.min(state.routes.len() - 1)].clone();
            let (readiness, ready) = watch::channel(state.start_as);
            let tor = RouteTor { route, ready };
            let worker = AnonRpcWorker::start(
                async move { Ok(SharedClient::new(Arc::new(tor))) },
                crate::fetch::worker_tls(&crate::fetch::TLS),
            );
            state.started.push(worker.clone());
            state.readiness.push(readiness);
            worker
        }
    }

    /// New workers wait for `open`, or fail to start.
    fn start_as(&self, outcome: Option<bool>) {
        self.state.lock().unwrap().start_as = outcome;
    }

    fn open(&self, n: usize) {
        self.state.lock().unwrap().readiness[n].send_replace(Some(true));
    }

    fn count(&self) -> usize {
        self.state.lock().unwrap().started.len()
    }

    fn worker(&self, n: usize) -> AnonRpcWorker {
        self.state.lock().unwrap().started[n].clone()
    }

    /// Whether worker `n` is closed: a fetch on it fails with `closed`.
    async fn closed(&self, n: usize, server: &Server) -> bool {
        let worker = self.worker(n);
        let outcome = timeout(
            Duration::from_millis(200),
            worker.fetch(get(&server.url("/"))),
        )
        .await;
        matches!(outcome, Ok(Err(error)) if error.code() == ErrorCode::Closed)
    }
}

fn route(answer: impl Fn(u16) -> Answer + Send + Sync + 'static) -> Route {
    Arc::new(answer)
}

fn every(answer: Answer) -> Route {
    route(move |_| answer)
}

async fn ok_server() -> Server {
    serve(|_| async { text(StatusCode::OK, "ok") }).await
}

fn millis(ms: u64) -> Option<Duration> {
    Some(Duration::from_millis(ms))
}

async fn fetch(worker: &AnonRpcWorker, server: &Server) -> Result<String, Error> {
    let response = timeout(PROMPTLY, worker.fetch(get(&server.url("/"))))
        .await
        .expect("the call settles")?;
    Ok(read_text(response).await)
}

#[test]
fn route_health_matches_the_shared_cases() {
    let fixture: Value = serde_json::from_str(ROUTE_HEALTH).unwrap();
    let cases = fixture["cases"].as_array().unwrap();
    assert!(!cases.is_empty());
    println!("route-health.json: {} cases", cases.len());
    for case in cases {
        let name = case["name"].as_str().unwrap();
        let mut health = RouteHealth::default();
        let mut sent = Vec::new();
        for step in case["steps"].as_array().unwrap() {
            if let Some(host) = step["send"].as_str() {
                sent.push((host, health.sent(host)));
                continue;
            }
            let (host, answers) = sent[step["settle"].as_u64().unwrap() as usize];
            let outcome = match step["outcome"].as_str().unwrap() {
                "answered" => Outcome::Answered,
                "failed" => Outcome::Failed,
                "timeout" => Outcome::Timeout,
                "abandoned" => Outcome::Abandoned,
                other => panic!("{name}: unknown outcome {other}"),
            };
            assert_eq!(
                health.settled(host, outcome, answers),
                step["replace"].as_bool().unwrap(),
                "{name}: {step}"
            );
        }
    }
}

#[test]
fn a_calls_host_is_its_authority_without_userinfo_in_lowercase() {
    let host = |url: &str| host_of(&url.parse().unwrap());
    assert_eq!(
        host("https://User:pw@RPC.Example:8545/x?y"),
        "rpc.example:8545"
    );
    assert_eq!(host("http://localhost:3000/"), "localhost:3000");
    assert_eq!(host("/relative"), "/relative");
}

#[tokio::test]
async fn starts_a_worker_on_the_first_call_and_keeps_it_while_calls_answer() {
    let server = ok_server().await;
    let workers = Workers::new(vec![every(Answer::Ok)]);
    let worker = AnonRpcWorker::replacing(workers.start(), ReplacingOptions::default());
    assert_eq!(workers.count(), 0);
    assert_eq!(fetch(&worker, &server).await.unwrap(), "ok");
    assert_eq!(fetch(&worker, &server).await.unwrap(), "ok");
    assert_eq!(workers.count(), 1);
}

#[tokio::test]
async fn replaces_a_worker_whose_first_call_fails() {
    let server = ok_server().await;
    let workers = Workers::new(vec![every(Answer::Fail), every(Answer::Ok)]);
    let worker = AnonRpcWorker::replacing(workers.start(), ReplacingOptions::default());
    let error = fetch(&worker, &server).await.unwrap_err();
    assert_eq!(error.code(), ErrorCode::NetworkError);
    assert!(workers.closed(0, &server).await);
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
    let worker = AnonRpcWorker::replacing(workers.start(), ReplacingOptions::default());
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
    let worker = AnonRpcWorker::replacing(workers.start(), ReplacingOptions::default());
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
    let worker = AnonRpcWorker::replacing(workers.start(), ReplacingOptions::default());
    for _ in 0..3 {
        let mut request = get(&server.url("/"));
        request.extensions_mut().insert(RequestFields(vec![(
            "isolationKey".into(),
            crate::Value::String("a top-level key".into()),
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

/// A GET of `url` under `anonOptions.isolationKey` `key` (§9.3).
fn keyed(url: &str, key: &str) -> http::Request<crate::Body> {
    let mut request = get(url);
    request.extensions_mut().insert(RequestFields(vec![(
        "anonOptions".into(),
        crate::Value::Map(vec![(
            "isolationKey".into(),
            crate::Value::String(key.into()),
        )]),
    )]));
    request
}

#[tokio::test]
async fn calls_under_a_key_that_keep_failing_keep_the_worker() {
    let server = ok_server().await;
    let workers = Workers::new(vec![every(Answer::Refuse)]);
    let worker = AnonRpcWorker::replacing(workers.start(), ReplacingOptions::default());
    for _ in 0..3 {
        let error = timeout(PROMPTLY, worker.fetch(keyed(&server.url("/"), "stuck")))
            .await
            .expect("the call settles")
            .unwrap_err();
        // Arti's kind reaches the host, which can move the key (§9.3).
        assert_eq!(
            error.details(),
            [(
                "torKind".into(),
                crate::Value::String("RemoteConnectionRefused".into())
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
    let worker = AnonRpcWorker::replacing(
        workers.start(),
        ReplacingOptions {
            call_timeout: millis(20),
            ..ReplacingOptions::default()
        },
    );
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
    let worker = AnonRpcWorker::replacing(workers.start(), ReplacingOptions::default());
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

/// A route that answers `answer` and counts the streams asked of it.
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
    let worker = AnonRpcWorker::replacing(workers.start(), ReplacingOptions::default());
    let error = timeout(PROMPTLY, worker.fetch(keyed(&server.url("/"), "account:0")))
        .await
        .unwrap()
        .unwrap_err();
    assert!(error.is_tor_exit_failure());
    assert_eq!(streams.load(Ordering::SeqCst), 1);
    assert_eq!(workers.worker(0).isolation_keys(), ["account:0"]);
    assert!(
        !workers.closed(0, &server).await,
        "a keyed exit failure counts for nothing"
    );
}

#[tokio::test]
async fn a_call_that_outlasts_call_timeout_fails_with_timeout_and_replaces_the_worker() {
    let server = ok_server().await;
    let workers = Workers::new(vec![every(Answer::Hang), every(Answer::Ok)]);
    let options = ReplacingOptions {
        call_timeout: millis(50),
        ..Default::default()
    };
    let worker = AnonRpcWorker::replacing(workers.start(), options);
    let error = fetch(&worker, &server).await.unwrap_err();
    assert_eq!(error.code(), ErrorCode::Timeout);
    assert!(workers.closed(0, &server).await);
    assert_eq!(fetch(&worker, &server).await.unwrap(), "ok");
}

#[tokio::test]
async fn the_call_deadline_starts_once_the_worker_is_ready() {
    let server = ok_server().await;
    let workers = Workers::new(vec![every(Answer::Ok)]);
    workers.start_as(None);
    let options = ReplacingOptions {
        call_timeout: millis(50),
        ..Default::default()
    };
    let worker = AnonRpcWorker::replacing(workers.start(), options);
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
    let worker = AnonRpcWorker::replacing(workers.start(), ReplacingOptions::default());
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
    let options = ReplacingOptions {
        ready_timeout: millis(50),
        ..Default::default()
    };
    let worker = AnonRpcWorker::replacing(workers.start(), options);
    let error = fetch(&worker, &server).await.unwrap_err();
    assert_eq!(error.code(), ErrorCode::Timeout);
    assert!(workers.closed(0, &server).await);
    workers.start_as(Some(true));
    assert_eq!(fetch(&worker, &server).await.unwrap(), "ok");
}

#[tokio::test]
async fn close_fails_calls_waiting_for_the_worker_and_every_later_call() {
    let server = ok_server().await;
    let workers = Workers::new(vec![every(Answer::Ok)]);
    workers.start_as(None);
    let worker = AnonRpcWorker::replacing(workers.start(), ReplacingOptions::default());
    let call = tokio::spawn({
        let worker = worker.clone();
        let request = get(&server.url("/"));
        async move { worker.fetch(request).await }
    });
    sleep(Duration::from_millis(50)).await;
    worker.close();
    let error = timeout(PROMPTLY, call).await.unwrap().unwrap().unwrap_err();
    assert_eq!(error.code(), ErrorCode::Closed);
    assert!(workers.closed(0, &server).await);
    assert_eq!(worker.ready().await.unwrap_err().code(), ErrorCode::Closed);
}

#[tokio::test]
async fn a_replacing_worker_has_no_log_of_its_own() {
    let workers = Workers::new(vec![every(Answer::Ok)]);
    let worker = AnonRpcWorker::replacing(workers.start(), ReplacingOptions::default());
    let error = worker.accept_log().await.unwrap_err();
    assert_eq!(error.code(), ErrorCode::Unsupported);
}

#[tokio::test]
async fn dropping_the_last_handle_closes_the_worker_in_use() {
    let server = ok_server().await;
    let workers = Workers::new(vec![every(Answer::Ok)]);
    let worker = AnonRpcWorker::replacing(workers.start(), ReplacingOptions::default());
    worker.ready().await.unwrap();
    drop(worker);
    assert!(workers.closed(0, &server).await);
}

fn pool(workers: &Workers, options: WorkerPoolOptions) -> WorkerPool {
    WorkerPool::new(workers.start(), options).unwrap()
}

fn budget(max_workers: usize, spare: usize) -> WorkerPoolOptions {
    let mut options = WorkerPoolOptions::new(max_workers);
    options.spare = spare;
    options
}

/// Calls to the port of `held` wait until their caller gives up; others answer.
fn holding(held: &Server) -> Route {
    let port = held.port;
    route(move |to| if to == port { Answer::Hang } else { Answer::Ok })
}

/// A call to `server` on `worker`, running until it settles or is aborted.
fn spawn_fetch(
    worker: AnonRpcWorker,
    server: &Server,
) -> tokio::task::JoinHandle<Result<String, Error>> {
    let request = get(&server.url("/"));
    tokio::spawn(async move { Ok(read_text(worker.fetch(request).await?).await) })
}

const WORKER_POOL: &str = include_str!("fixtures/worker-pool.json");

/// The shared cases of §5.2 worker pools, which the browser harness runs too.
#[tokio::test]
async fn worker_pools_match_the_shared_cases() {
    let fixture: Value = serde_json::from_str(WORKER_POOL).unwrap();
    let cases = fixture["cases"].as_array().unwrap();
    assert!(!cases.is_empty());
    println!("worker-pool.json: {} cases", cases.len());
    let server = ok_server().await;
    let held = ok_server().await;
    let index = |n: &Value| usize::try_from(n.as_u64().unwrap()).unwrap();
    let settle = || sleep(Duration::from_millis(50));
    for case in cases {
        let name = case["name"].as_str().unwrap();
        let workers = Workers::new(vec![holding(&held)]);
        let mut options = budget(
            index(&case["maxWorkers"]),
            index(&case.get("spare").cloned().unwrap_or(0.into())),
        );
        if let Some(ms) = case["idleCloseMs"].as_u64() {
            options.idle_close = millis(ms);
        }
        let pool = pool(&workers, options);
        let group = |key: &Value| pool.group(key.as_str().unwrap());
        let mut calls = Vec::new();
        for step in case["steps"].as_array().unwrap() {
            let context = format!("{name}: {step}");
            if let Some(key) = step.get("call") {
                let to = if step["hold"] == true { &held } else { &server };
                let (group, request) = (group(key), get(&to.url("/")));
                calls.push(tokio::spawn(async move {
                    Ok::<_, Error>(read_text(group?.fetch(request).await?).await)
                }));
                settle().await;
            } else if let Some(key) = step.get("group") {
                group(key).unwrap();
                settle().await;
            } else if let Some(key) = step.get("ready") {
                group(key).unwrap().ready().await.unwrap();
            } else if let Some(n) = step.get("abort") {
                calls[index(n)].abort();
                settle().await;
            } else if let Some(n) = step.get("answers") {
                let call = timeout(PROMPTLY, &mut calls[index(n)]).await;
                call.unwrap().unwrap().expect(&context);
            } else if let Some(n) = step.get("fails") {
                let call = timeout(PROMPTLY, &mut calls[index(n)]).await;
                let error = call.unwrap().unwrap().expect_err(&context);
                assert_eq!(error.code().as_str(), step["code"], "{context}");
            } else if let Some(fail) = step.get("failStarts") {
                workers.start_as(Some(fail != true));
            } else if let Some(ms) = step["idle"].as_u64() {
                sleep(Duration::from_millis(ms)).await;
            } else if let Some(key) = step.get("closeGroup") {
                group(key).unwrap().close();
                settle().await;
            } else if step.get("closePool").is_some() {
                pool.close();
                settle().await;
            } else if let Some(n) = step.get("started") {
                assert_eq!(workers.count(), index(n), "{context}");
            } else {
                for (field, closed) in [("closed", true), ("open", false)] {
                    for n in step[field].as_array().into_iter().flatten() {
                        assert_eq!(workers.closed(index(n), &server).await, closed, "{context}");
                    }
                }
            }
        }
    }
}

/// A server whose first response streams what the sender sends, ending when
/// it drops; later responses answer "ok".
async fn streaming_server() -> (Server, tokio::sync::mpsc::Sender<Bytes>) {
    let (chunks, receiver) = tokio::sync::mpsc::channel(4);
    let receiver = Arc::new(Mutex::new(Some(receiver)));
    let server = serve(move |_| {
        let receiver = receiver.lock().unwrap().take();
        async move {
            match receiver {
                Some(receiver) => streaming(receiver),
                None => text(StatusCode::OK, "ok"),
            }
        }
    })
    .await;
    (server, chunks)
}

#[tokio::test]
async fn a_drained_worker_stays_open_while_a_response_body_is_still_being_read() {
    let server = ok_server().await;
    let (slow, chunks) = streaming_server().await;
    let workers = Workers::new(vec![every(Answer::Ok)]);
    let pool = pool(&workers, budget(1, 0));
    let a = pool.group("a").unwrap();
    let response = timeout(PROMPTLY, a.fetch(get(&slow.url("/"))))
        .await
        .unwrap()
        .unwrap();
    chunks.send(Bytes::from_static(b"part ")).await.unwrap();
    let b = spawn_fetch(pool.group("b").unwrap(), &server);
    sleep(Duration::from_millis(50)).await;
    assert_eq!(workers.count(), 1, "b waits while a's body arrives");
    chunks.send(Bytes::from_static(b"of a")).await.unwrap();
    drop(chunks);
    assert_eq!(read_text(response).await, "part of a");
    assert_eq!(timeout(PROMPTLY, b).await.unwrap().unwrap().unwrap(), "ok");
    assert!(workers.closed(0, &server).await);
    pool.close();
}

#[tokio::test]
async fn a_drained_worker_closes_call_timeout_after_it_was_drained_read_or_not() {
    let server = ok_server().await;
    let (slow, _chunks) = streaming_server().await;
    let workers = Workers::new(vec![every(Answer::Ok)]);
    let mut options = budget(1, 0);
    options.call_timeout = millis(500);
    let pool = pool(&workers, options);
    let a = pool.group("a").unwrap();
    let _unread = timeout(PROMPTLY, a.fetch(get(&slow.url("/"))))
        .await
        .unwrap()
        .unwrap();
    let b = spawn_fetch(pool.group("b").unwrap(), &server);
    sleep(Duration::from_millis(100)).await;
    assert_eq!(workers.count(), 1, "open until the deadline");
    assert!(!workers.closed(0, &server).await);
    assert_eq!(timeout(PROMPTLY, b).await.unwrap().unwrap().unwrap(), "ok");
    assert!(workers.closed(0, &server).await);
    pool.close();
}

#[tokio::test]
async fn a_drained_worker_waits_for_no_body_an_ended_response_holds() {
    let server = serve(|request| async move {
        let status = if request.uri().path() == "/empty" {
            StatusCode::NO_CONTENT
        } else {
            StatusCode::OK
        };
        text(status, if status == StatusCode::OK { "ok" } else { "" })
    })
    .await;
    let workers = Workers::new(vec![every(Answer::Ok)]);
    let pool = pool(&workers, budget(1, 0));
    let a = pool.group("a").unwrap();
    let _unread = timeout(PROMPTLY, a.fetch(get(&server.url("/empty"))))
        .await
        .unwrap()
        .unwrap();
    let b = spawn_fetch(pool.group("b").unwrap(), &server);
    assert_eq!(timeout(PROMPTLY, b).await.unwrap().unwrap().unwrap(), "ok");
    pool.close();
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn a_group_that_waits_while_a_spare_starts_takes_its_place() {
    let workers = Workers::new(vec![every(Answer::Ok)]);
    // The spare's start holds until `open`, so a group asks for a worker
    // while the spare has the only place but is not yet a spare.
    let (entered, starting) = std::sync::mpsc::channel::<()>();
    let (open, gate) = std::sync::mpsc::channel::<()>();
    let gate = Mutex::new(Some((entered, gate)));
    let start = workers.start();
    let mut options = budget(1, 1);
    options.ready_timeout = millis(2_000);
    let pool = WorkerPool::new(
        move || {
            if let Some((entered, gate)) = gate.lock().unwrap().take() {
                entered.send(()).unwrap();
                gate.recv().unwrap();
            }
            start()
        },
        options,
    )
    .unwrap();
    let spare = tokio::task::spawn_blocking({
        let pool = pool.clone();
        move || pool.group("first").map(drop)
    });
    tokio::task::spawn_blocking(move || starting.recv())
        .await
        .unwrap()
        .unwrap();
    let a = pool.group("a").unwrap();
    let ready = tokio::spawn(async move { a.ready().await });
    timeout(Duration::from_secs(2), async {
        while pool.waiting() == 0 {
            sleep(Duration::from_millis(1)).await;
        }
    })
    .await
    .expect("the group waits for a place");
    open.send(()).unwrap();
    spare.await.unwrap().unwrap();
    ready.await.unwrap().unwrap();
    pool.close();
}

#[tokio::test]
async fn a_groups_idle_close_overrides_the_pools() {
    let server = ok_server().await;
    let workers = Workers::new(vec![every(Answer::Ok)]);
    let mut options = budget(2, 0);
    options.idle_close = millis(50);
    let pool = pool(&workers, options);
    pool.group_with_idle_close("kept", Duration::from_secs(10))
        .unwrap()
        .ready()
        .await
        .unwrap();
    sleep(Duration::from_millis(150)).await;
    assert!(!workers.closed(0, &server).await);
    pool.close();
}

#[tokio::test]
async fn a_worker_retired_from_a_dead_route_frees_its_place_for_the_groups_next_worker() {
    let server = ok_server().await;
    let workers = Workers::new(vec![every(Answer::Fail), every(Answer::Ok)]);
    let pool = pool(&workers, budget(1, 0));
    let a = pool.group("a").unwrap();
    assert!(fetch(&a, &server).await.is_err());
    assert!(workers.closed(0, &server).await);
    assert_eq!(fetch(&a, &server).await.unwrap(), "ok");
    pool.close();
}

#[tokio::test]
async fn a_pool_refuses_a_budget_it_cannot_keep() {
    let workers = Workers::new(vec![every(Answer::Ok)]);
    for options in [budget(0, 0), budget(1, 2)] {
        let error = WorkerPool::new(workers.start(), options).unwrap_err();
        assert_eq!(error.code(), ErrorCode::Unsupported);
    }
}

/// Starts workers from a specifier that pins a bundle other than the one
/// they expect, counting the starts.
fn refusing() -> (
    impl Fn() -> AnonRpcWorker + Send + Sync + 'static,
    Arc<AtomicUsize>,
) {
    let starts = Arc::new(AtomicUsize::new(0));
    let counter = starts.clone();
    let start = move || {
        counter.fetch_add(1, Ordering::SeqCst);
        let chain = super::specifier::Chain {
            hash: [1; 32],
            resolvers: Vec::new(),
        };
        let mut init = crate::WorkerInit::new(
            "0x4fd77be300f31c5fe6ab266d35d27750a3478d27"
                .parse()
                .unwrap(),
            Arc::new(chain),
        );
        init.expected_worker_hash = Some([0xab; 32]);
        init.storage_dir = std::env::temp_dir().join("anon-rpc-replacing-tests");
        AnonRpcWorker::new(init)
    };
    (start, starts)
}

fn is_refusal(error: &Error) -> bool {
    error.code() == ErrorCode::ProtocolError
        && error
            .to_string()
            .starts_with("the specifier pins bundle 0x0101")
}

#[tokio::test]
async fn a_refused_bundle_hash_starts_no_other_worker_until_close() {
    let server = ok_server().await;
    let (start, starts) = refusing();
    let worker = AnonRpcWorker::replacing(start, ReplacingOptions::default());
    let mut errors = Vec::new();
    for _ in 0..3 {
        errors.push(fetch(&worker, &server).await.unwrap_err());
    }
    errors.push(
        timeout(PROMPTLY, worker.ready())
            .await
            .unwrap()
            .unwrap_err(),
    );
    assert!(errors.iter().all(is_refusal), "{errors:?}");
    assert!(
        errors
            .iter()
            .all(|e| e.to_string() == errors[0].to_string())
    );
    assert_eq!(starts.load(Ordering::SeqCst), 1);
    worker.close();
    assert_eq!(
        fetch(&worker, &server).await.unwrap_err().code(),
        ErrorCode::Closed
    );
    assert_eq!(starts.load(Ordering::SeqCst), 1);
}

#[tokio::test]
async fn another_start_failure_still_starts_the_next_worker() {
    let server = ok_server().await;
    let workers = Workers::new(vec![every(Answer::Ok)]);
    workers.start_as(Some(false));
    let worker = AnonRpcWorker::replacing(workers.start(), ReplacingOptions::default());
    assert!(fetch(&worker, &server).await.is_err());
    workers.start_as(Some(true));
    assert_eq!(fetch(&worker, &server).await.unwrap(), "ok");
    assert_eq!(workers.count(), 2);
}

#[tokio::test]
async fn a_refused_bundle_hash_fails_every_group_and_spare_refill_of_a_pool() {
    let server = ok_server().await;
    let (start, starts) = refusing();
    let mut options = budget(3, 1);
    options.call_timeout = millis(1000);
    let pool = WorkerPool::new(start, options).unwrap();
    // The first group starts the spare, which refuses the hash.
    let a = pool.group("a").unwrap();
    let b = pool.group("b").unwrap();
    let refused = timeout(PROMPTLY, async {
        loop {
            match pool.group("c") {
                Err(error) => break error,
                Ok(_) => sleep(Duration::from_millis(10)).await,
            }
        }
    })
    .await
    .unwrap();
    assert!(is_refusal(&refused));
    let errors = [
        fetch(&a, &server).await.unwrap_err(),
        fetch(&b, &server).await.unwrap_err(),
        timeout(PROMPTLY, a.ready()).await.unwrap().unwrap_err(),
        fetch(&b, &server).await.unwrap_err(),
    ];
    assert!(errors.iter().all(is_refusal), "{errors:?}");
    assert_eq!(starts.load(Ordering::SeqCst), 1);
    a.close();
    assert_eq!(
        fetch(&a, &server).await.unwrap_err().code(),
        ErrorCode::Closed
    );
    pool.close();
    assert_eq!(
        fetch(&b, &server).await.unwrap_err().code(),
        ErrorCode::Closed
    );
}

#[tokio::test]
async fn a_refused_bundle_hash_leaves_a_running_group_and_fails_later_groups() {
    let server = ok_server().await;
    let workers = Workers::new(vec![every(Answer::Ok)]);
    let (answer, refuse) = (workers.start(), refusing().0);
    let first = Arc::new(AtomicUsize::new(0));
    let start = move || {
        if first.fetch_add(1, Ordering::SeqCst) == 0 {
            answer()
        } else {
            refuse()
        }
    };
    let pool = WorkerPool::new(start, budget(2, 0)).unwrap();
    let a = pool.group("a").unwrap();
    assert_eq!(fetch(&a, &server).await.unwrap(), "ok");
    let b = pool.group("b").unwrap();
    assert!(is_refusal(&fetch(&b, &server).await.unwrap_err()));
    assert!(is_refusal(&pool.group("c").unwrap_err()));
    // The running group's worker passed its own hash check.
    assert_eq!(fetch(&a, &server).await.unwrap(), "ok");
    pool.close();
}

#[tokio::test]
async fn a_refused_bundle_hash_fails_a_group_waiting_for_a_place() {
    let server = ok_server().await;
    let (start, starts) = refusing();
    let pool = WorkerPool::new(start, budget(1, 0)).unwrap();
    let a = spawn_fetch(pool.group("a").unwrap(), &server);
    let b = spawn_fetch(pool.group("b").unwrap(), &server);
    for call in [a, b] {
        let error = timeout(PROMPTLY, call).await.unwrap().unwrap().unwrap_err();
        assert!(is_refusal(&error), "{error:?}");
    }
    assert_eq!(starts.load(Ordering::SeqCst), 1);
    pool.close();
}

#[tokio::test]
async fn a_body_still_open_at_the_call_deadline_fails_with_timeout_and_the_worker_stays() {
    let (slow, chunks) = streaming_server().await;
    let workers = Workers::new(vec![every(Answer::Ok)]);
    let options = ReplacingOptions {
        call_timeout: millis(300),
        ..Default::default()
    };
    let worker = AnonRpcWorker::replacing(workers.start(), options);
    let response = timeout(PROMPTLY, worker.fetch(get(&slow.url("/"))))
        .await
        .unwrap()
        .unwrap();
    chunks.send(Bytes::from_static(b"part")).await.unwrap();
    let mut body = response.into_body();
    let first = http_body_util::BodyExt::frame(&mut body)
        .await
        .unwrap()
        .unwrap();
    assert_eq!(first.into_data().unwrap(), "part");
    let error = timeout(PROMPTLY, http_body_util::BodyExt::frame(&mut body))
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
    let options = ReplacingOptions {
        call_timeout: millis(300),
        ..Default::default()
    };
    let worker = AnonRpcWorker::replacing(workers.start(), options);
    let response = timeout(PROMPTLY, worker.fetch(get(&slow.url("/"))))
        .await
        .unwrap()
        .unwrap();
    chunks.send(Bytes::from_static(b"late")).await.unwrap();
    sleep(Duration::from_millis(400)).await;
    let mut body = response.into_body();
    let error = timeout(PROMPTLY, http_body_util::BodyExt::frame(&mut body))
        .await
        .unwrap()
        .unwrap()
        .unwrap_err();
    assert_eq!(error.code(), ErrorCode::Timeout);
}

#[tokio::test]
async fn every_call_carries_one_empty_user_agent_after_the_hosts_headers() {
    let server = serve(|request| async move {
        let seen: Vec<String> = request
            .headers()
            .iter()
            .map(|(name, value)| format!("{name}={}", value.to_str().unwrap()))
            .collect();
        text(StatusCode::OK, seen.join("\n"))
    })
    .await;
    let workers = Workers::new(vec![every(Answer::Ok)]);
    let pool = pool(&workers, budget(2, 0));
    let replacing = AnonRpcWorker::replacing(workers.start(), ReplacingOptions::default());
    let plain = workers.start()();
    for worker in [plain, replacing, pool.group("a").unwrap()] {
        let request = http::Request::get(server.url("/"))
            .header("x-first", "1")
            .header("User-Agent", "host/1.0")
            .header("x-last", "2")
            .header("user-agent", "again")
            .body(crate::Body::empty())
            .unwrap();
        let seen = read_text(
            timeout(PROMPTLY, worker.fetch(request))
                .await
                .unwrap()
                .unwrap(),
        )
        .await;
        let seen: Vec<&str> = seen.lines().collect();
        let agents: Vec<&&str> = seen
            .iter()
            .filter(|line| line.starts_with("user-agent="))
            .collect();
        assert_eq!(agents, [&"user-agent="], "{seen:?}");
        let at = |header: &str| seen.iter().position(|line| *line == header).unwrap();
        assert!(at("x-first=1") < at("x-last=2"), "{seen:?}");
        assert!(at("x-last=2") < at("user-agent="), "{seen:?}");
    }
    pool.close();
}
