#![expect(
    clippy::disallowed_types,
    reason = "a start function is Fn + Sync, so it keeps the workers it makes behind a lock"
)]

use std::{
    collections::BTreeSet,
    future::{Future, poll_fn},
    net::{IpAddr, Ipv4Addr, SocketAddr},
    pin::pin,
    sync::{
        Arc, Mutex,
        atomic::{AtomicUsize, Ordering},
    },
    task::{Context, Poll, Waker},
    time::Duration,
};

use anon_rpc::{
    AnonRpcWorker, ErrorCode, ReplacingOptions, Request, WorkerPool, WorkerPoolOptions,
    vectors::{Events, NoEvents, Tor, TorError},
};
use channel::mpsc;
use poll_loop::{
    BoxFuture, ByteStream, Net, NetError,
    sim::{CANARIES, Faults, Injected, SimListener, World},
};

const SEEDS: &[u64] = &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
const HUNT_COUNT: u64 = 256;
const SETTLE_MS: u64 = 1_000;
const WITHIN_MS: u64 = 100;
const EVENTS_MAX: u32 = 4096;
const REPORTS_MAX: u32 = 256;
const READ_BYTES: usize = 4096;
const HEAD_BYTES_MAX: usize = 16 * 1024;
const BODY_BYTES_MAX: u64 = 40_000;
const KEYS: [Option<&str>; 3] = [None, Some("k0"), Some("k1")];
const CLIENTS_MAX: u64 = 4;
const CALLS_PER_CLIENT_MAX: u64 = 5;
const BAD_ROUTES_MAX: u64 = 4;
const POOL_WORKERS_MAX: u32 = 64;
const POOL_CALLS_MAX: u64 = 16;
const DELAY_MS_MAX: u64 = 300;
const CALL_TIMEOUT_MS: u64 = 500;
const READY_TIMEOUT_MS: u64 = 300;
const IDLE_MS: u64 = 15_000;

const _: () = assert!(WITHIN_MS < SETTLE_MS && READY_TIMEOUT_MS < CALL_TIMEOUT_MS);

#[derive(Clone, Debug, PartialEq, Eq)]
enum Verdict {
    Pass,
    Fail(String),
    Inconclusive(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Outcome {
    verdict: Verdict,
    digest: u64,
    injected: Injected,
    summary: String,
}

type Scenario = fn(u64, Option<&str>) -> Outcome;

fn faults(seed: u64) -> Faults {
    match seed % 3 {
        0 => Faults::default(),
        1 => Faults {
            connect_refused_per_mille: 200,
            reset_per_mille: 20,
            delay_ms_max: 0,
        },
        _ => Faults {
            delay_ms_max: 40,
            ..Faults::default()
        },
    }
}

fn faulty(seed: u64) -> bool {
    faults(seed) != Faults::default()
}

fn draw(net: &dyn Net, bound: u64) -> u64 {
    let mut bytes = [0_u8; 8];
    net.fill_entropy(&mut bytes).expect("the world's entropy");
    u64::from_le_bytes(bytes) % bound
}

fn world(seed: u64, canary: Option<&str>) -> World {
    let world = World::new(seed);
    world.set_faults(faults(seed));
    assert!(world.arm(canary), "a known canary");
    world
}

fn address(worker: u32) -> SocketAddr {
    let [_, _, high, low] = worker.to_be_bytes();
    SocketAddr::new(IpAddr::V4(Ipv4Addr::new(10, 1, high, low)), 80)
}

async fn sleep(net: &Arc<dyn Net>, ms: u64) {
    net.sleep_until_ms(net.now_ms() + ms)
        .await
        .expect("a sleep");
}

async fn within<T>(net: &Arc<dyn Net>, ms: u64, work: impl Future<Output = T>) -> Option<T> {
    let mut work = pin!(work);
    let mut deadline = net.sleep_until_ms(net.now_ms() + ms);
    poll_fn(|cx| {
        if let Poll::Ready(done) = work.as_mut().poll(cx) {
            return Poll::Ready(Some(done));
        }
        deadline.as_mut().poll(cx).map(|_| None)
    })
    .await
}

fn drain<T>(receiver: &mut mpsc::Receiver<T>) -> Vec<T> {
    let mut cx = Context::from_waker(Waker::noop());
    let mut items = Vec::new();
    while let Poll::Ready(Some(item)) = receiver.poll_recv(&mut cx) {
        items.push(item);
    }
    items
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Event {
    Accepted(u32),
    Begin(u32),
    End(u32),
}

struct Asked {
    method: String,
    path: String,
    body: Vec<u8>,
}

async fn read_some(stream: &mut dyn ByteStream, buffer: &mut Vec<u8>) -> Result<usize, NetError> {
    let start = buffer.len();
    buffer.resize(start + READ_BYTES, 0);
    let read = poll_fn(|cx| stream.poll_read(cx, &mut buffer[start..])).await;
    buffer.truncate(start + *read.as_ref().unwrap_or(&0));
    read
}

async fn write_all(stream: &mut dyn ByteStream, mut bytes: &[u8]) -> Result<(), NetError> {
    while !bytes.is_empty() {
        let written = poll_fn(|cx| stream.poll_write(cx, bytes)).await?;
        if written == 0 {
            return Err(NetError::Reset);
        }
        bytes = &bytes[written..];
    }
    Ok(())
}

fn head_end(buffer: &[u8]) -> Option<usize> {
    buffer.windows(4).position(|window| window == b"\r\n\r\n")
}

fn parse_head(head: &str) -> Option<(String, String, usize)> {
    let mut lines = head.split("\r\n");
    let mut request = lines.next()?.split(' ');
    let (method, path) = (request.next()?.to_owned(), request.next()?.to_owned());
    let length = lines
        .filter_map(|line| line.split_once(':'))
        .find(|(name, _)| name.eq_ignore_ascii_case("content-length"))
        .map_or(Some(0), |(_, value)| value.trim().parse().ok())?;
    Some((method, path, length))
}

async fn next_request(stream: &mut dyn ByteStream, buffer: &mut Vec<u8>) -> Option<Asked> {
    let end = loop {
        if let Some(end) = head_end(buffer) {
            break end;
        }
        if buffer.len() > HEAD_BYTES_MAX || read_some(stream, buffer).await.ok()? == 0 {
            return None;
        }
    };
    let head = String::from_utf8(buffer[..end].to_vec()).ok()?;
    let (method, path, length) = parse_head(&head)?;
    buffer.drain(..end + 4);
    while buffer.len() < length {
        if read_some(stream, buffer).await.ok()? == 0 {
            return None;
        }
    }
    let body = buffer.drain(..length).collect();
    Some(Asked { method, path, body })
}

fn pattern(length: usize) -> Vec<u8> {
    (0..length)
        .map(|at| u8::try_from(at % 251).expect("below 251"))
        .collect()
}

fn respond(body: &[u8], chunked: bool) -> Vec<u8> {
    if !chunked {
        let mut out =
            format!("HTTP/1.1 200 OK\r\ncontent-length: {}\r\n\r\n", body.len()).into_bytes();
        out.extend_from_slice(body);
        return out;
    }
    let mut out = b"HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n".to_vec();
    for chunk in body.chunks(1000) {
        out.extend_from_slice(format!("{:x}\r\n", chunk.len()).as_bytes());
        out.extend_from_slice(chunk);
        out.extend_from_slice(b"\r\n");
    }
    out.extend_from_slice(b"0\r\n\r\n");
    out
}

async fn answer(net: &Arc<dyn Net>, asked: &Asked) -> Vec<u8> {
    let mut parts = asked.path.trim_start_matches('/').split('/');
    match (
        asked.method.as_str(),
        parts.next(),
        parts.next(),
        parts.next(),
    ) {
        ("POST", Some("echo"), _, _) => respond(&asked.body, false),
        ("GET", Some("size"), Some(length), chunked) => {
            respond(&pattern(length.parse().unwrap_or(0)), chunked.is_some())
        }
        ("GET", Some("delay"), Some(ms), _) => {
            sleep(net, ms.parse().unwrap_or(0)).await;
            respond(b"ok", false)
        }
        _ => respond(b"ok", false),
    }
}

async fn serve_conn(
    net: Arc<dyn Net>,
    mut stream: Box<dyn ByteStream>,
    worker: u32,
    events: mpsc::Sender<Event>,
) {
    let mut buffer = Vec::new();
    while let Some(asked) = next_request(&mut *stream, &mut buffer).await {
        events.send(Event::Begin(worker)).await.ok();
        let out = answer(&net, &asked).await;
        let written = write_all(&mut *stream, &out).await;
        events.send(Event::End(worker)).await.ok();
        if written.is_err() {
            return;
        }
    }
}

async fn serve(net: Arc<dyn Net>, listener: SimListener, worker: u32, events: mpsc::Sender<Event>) {
    while let Ok(stream) = listener.accept().await {
        events.send(Event::Accepted(worker)).await.ok();
        let conn = serve_conn(net.clone(), stream, worker, events.clone());
        net.spawn(Box::pin(conn)).expect("a connection task");
    }
}

fn listen(world: &World, net: &Arc<dyn Net>, workers: u32, events: &mpsc::Sender<Event>) {
    for worker in 0..workers {
        let listener = world.listen(address(worker)).expect("a listener");
        let serving = serve(net.clone(), listener, worker, events.clone());
        net.spawn(Box::pin(serving)).expect("a server task");
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Route {
    Ok,
    Fail,
    Hang,
    Stuck,
}

#[derive(Clone, Debug)]
enum Act {
    Read(&'static [u8]),
    AwaitWrite,
    Fail(NetError),
}

#[derive(Clone, Debug)]
struct Script {
    acts: &'static [Act],
    writable: usize,
    write_error: NetError,
}

struct Scripted {
    script: Script,
    at: usize,
    offset: usize,
    writable: usize,
    wrote: bool,
}

impl ByteStream for Scripted {
    fn poll_read(
        &mut self,
        _cx: &mut Context<'_>,
        buf: &mut [u8],
    ) -> Poll<Result<usize, NetError>> {
        if matches!(self.script.acts.get(self.at), Some(Act::AwaitWrite)) {
            if !self.wrote {
                return Poll::Pending;
            }
            self.at += 1;
        }
        match self.script.acts.get(self.at) {
            None | Some(Act::AwaitWrite) => Poll::Ready(Ok(0)),
            Some(Act::Fail(error)) => Poll::Ready(Err(error.clone())),
            Some(Act::Read(bytes)) => {
                let rest = bytes.get(self.offset..).unwrap_or_default();
                let count = rest.len().min(buf.len());
                buf[..count].copy_from_slice(&rest[..count]);
                self.offset += count;
                self.wrote = false;
                if self.offset == bytes.len() {
                    self.at += 1;
                    self.offset = 0;
                }
                Poll::Ready(Ok(count))
            }
        }
    }

    fn poll_write(&mut self, _cx: &mut Context<'_>, buf: &[u8]) -> Poll<Result<usize, NetError>> {
        if self.writable == 0 {
            return Poll::Ready(Err(self.script.write_error.clone()));
        }
        let count = buf.len().min(self.writable);
        self.writable -= count;
        self.wrote = true;
        Poll::Ready(Ok(count))
    }

    fn poll_close(&mut self, _cx: &mut Context<'_>) -> Poll<Result<(), NetError>> {
        Poll::Ready(Ok(()))
    }
}

struct SimTor {
    net: Arc<dyn Net>,
    address: SocketAddr,
    route: Route,
    script: Option<Script>,
    opened: Arc<AtomicUsize>,
}

impl Tor for SimTor {
    fn isolated(&self) -> Arc<dyn Tor> {
        Arc::new(SimTor {
            net: self.net.clone(),
            address: self.address,
            route: self.route,
            script: self.script.clone(),
            opened: self.opened.clone(),
        })
    }

    fn bootstrap(&self) -> BoxFuture<Result<(), TorError>> {
        let stuck = self.route == Route::Stuck;
        Box::pin(async move {
            if stuck {
                std::future::pending::<()>().await;
            }
            Ok(())
        })
    }

    fn bootstrap_events(&self) -> Events {
        Box::pin(NoEvents)
    }

    fn connect(
        &self,
        _host: String,
        _port: u16,
    ) -> BoxFuture<Result<Box<dyn ByteStream>, TorError>> {
        let (net, address, route) = (self.net.clone(), self.address, self.route);
        let script = self.script.clone();
        self.opened.fetch_add(1, Ordering::Relaxed);
        Box::pin(async move {
            if let Some(script) = script {
                return Ok(Box::new(Scripted {
                    writable: script.writable,
                    script,
                    at: 0,
                    offset: 0,
                    wrote: false,
                }) as Box<dyn ByteStream>);
            }
            match route {
                Route::Fail => Err(TorError {
                    kind: Some("RemoteStreamError".into()),
                    ..TorError::new(ErrorCode::NetworkError, "no route")
                }),
                Route::Hang => std::future::pending().await,
                Route::Ok | Route::Stuck => net
                    .connect(address)
                    .await
                    .map_err(|error| TorError::new(ErrorCode::NetworkError, error.to_string())),
            }
        })
    }
}

fn sim_worker(net: &Arc<dyn Net>, worker: u32, route: Route) -> AnonRpcWorker {
    let tor = SimTor {
        net: net.clone(),
        address: address(worker),
        route,
        script: None,
        opened: Arc::default(),
    };
    AnonRpcWorker::for_tests(Arc::new(tor), Some(net.clone()), None)
}

type Report = Result<bool, ErrorCode>;

async fn call(worker: &AnonRpcWorker, request: Request, expected: &[u8]) -> Report {
    let response = worker.fetch(request).await.map_err(|error| error.code())?;
    let body = response
        .into_body()
        .bytes()
        .await
        .map_err(|error| error.code())?;
    Ok(body == expected)
}

struct Planned {
    request: Request,
    expected: Vec<u8>,
}

fn plan_call(net: &dyn Net) -> Planned {
    let key = KEYS[usize::try_from(draw(net, 3)).expect("small")];
    let length = usize::try_from(draw(net, BODY_BYTES_MAX)).expect("small");
    let (request, expected) = match draw(net, 3) {
        0 => {
            let body = pattern(length);
            let request = Request::post("http://rpc.sim/echo").with_body(body.clone());
            (request, body)
        }
        1 => (
            Request::get(format!("http://rpc.sim/size/{length}")),
            pattern(length),
        ),
        _ => (
            Request::get(format!("http://rpc.sim/size/{length}/chunked")),
            pattern(length),
        ),
    };
    let request = match key {
        Some(key) => request.with_fields(anon_rpc::RequestFields(vec![(
            "anonOptions".into(),
            anon_rpc::Value::Map(vec![(
                "isolationKey".into(),
                anon_rpc::Value::String(key.into()),
            )]),
        )])),
        None => request,
    };
    Planned { request, expected }
}

async fn client(worker: AnonRpcWorker, plans: Vec<Planned>, reports: mpsc::Sender<Report>) {
    for plan in plans {
        let report = call(&worker, plan.request, &plan.expected).await;
        reports.send(report).await.ok();
    }
}

fn judge_reports(seed: u64, reports: &[Report], allowed: &[ErrorCode]) -> Result<u32, String> {
    let mut answered = 0;
    for report in reports {
        match report {
            Ok(true) => answered += 1,
            Ok(false) => return Err("a body came back changed".to_owned()),
            Err(code) if faulty(seed) && allowed.contains(code) => {}
            Err(code) => return Err(format!("a call failed with {code:?}")),
        }
    }
    Ok(answered)
}

fn verdict(seed: u64, judged: Result<u32, String>, injected: Injected) -> Verdict {
    if !faulty(seed) && injected != Injected::default() {
        return Verdict::Fail("a fault came up that nobody asked for".to_owned());
    }
    match judged {
        Err(reason) => Verdict::Fail(reason),
        Ok(0) => Verdict::Inconclusive("faults failed every call".to_owned()),
        Ok(_) => Verdict::Pass,
    }
}

fn outcome(world: &World, seed: u64, judged: Result<u32, String>, summary: String) -> Outcome {
    let injected = world.injected();
    Outcome {
        verdict: verdict(seed, judged, injected),
        digest: world.digest(),
        injected,
        summary,
    }
}

fn run_worker(seed: u64, canary: Option<&str>) -> Outcome {
    let world = world(seed, canary);
    let net = world.net();
    let (events, mut arrivals) = mpsc::channel(EVENTS_MAX);
    listen(&world, &net, 1, &events);
    let worker = sim_worker(&net, 0, Route::Ok);
    let clients = 2 + draw(&*net, CLIENTS_MAX - 1);
    let (reports, mut received) = mpsc::channel(REPORTS_MAX);
    for _ in 0..clients {
        let calls = 1 + draw(&*net, CALLS_PER_CLIENT_MAX);
        let plans = (0..calls).map(|_| plan_call(&*net)).collect();
        let task = client(worker.clone(), plans, reports.clone());
        net.spawn(Box::pin(task)).expect("a client");
    }
    drop(reports);
    let settle = net.clone();
    let finished = world.block_on(async move {
        let mut all = Vec::new();
        while let Some(report) = received.recv().await {
            all.push(report);
        }
        worker.close();
        sleep(&settle, SETTLE_MS).await;
        all
    });
    let accepted = drain(&mut arrivals)
        .iter()
        .filter(|event| matches!(event, Event::Accepted(_)))
        .count();
    let judged = finished
        .map_err(|error| error.to_string())
        .and_then(|reports| {
            let bound = usize::try_from(clients).expect("small") * KEYS.len();
            if !faulty(seed) && accepted > bound {
                return Err(format!("{accepted} connections for {clients} clients"));
            }
            judge_reports(seed, &reports, &[ErrorCode::NetworkError])
        });
    let summary = format!("{clients} clients, {accepted} connections");
    outcome(&world, seed, judged, summary)
}

const ABANDON_DELAY_MS: u64 = 20;
const ABANDON_WITHIN_MS_MAX: u64 = 2 * ABANDON_DELAY_MS;

async fn abandoning(
    net: Arc<dyn Net>,
    worker: AnonRpcWorker,
    plans: Vec<Planned>,
    reports: mpsc::Sender<Report>,
) {
    for plan in plans {
        if draw(&*net, 2) == 0 {
            let slow = Request::get(format!("http://rpc.sim/delay/{ABANDON_DELAY_MS}"));
            let deadline_ms = 1 + draw(&*net, ABANDON_WITHIN_MS_MAX);
            let _ = within(&net, deadline_ms, call(&worker, slow, b"ok")).await;
        }
        let report = call(&worker, plan.request, &plan.expected).await;
        reports.send(report).await.ok();
    }
}

fn run_abandoning(seed: u64, canary: Option<&str>) -> Outcome {
    let world = world(seed, canary);
    let net = world.net();
    let (events, mut arrivals) = mpsc::channel(EVENTS_MAX);
    listen(&world, &net, 1, &events);
    let worker = sim_worker(&net, 0, Route::Ok);
    let clients = 2 + draw(&*net, CLIENTS_MAX - 1);
    let (reports, mut received) = mpsc::channel(REPORTS_MAX);
    for _ in 0..clients {
        let calls = 1 + draw(&*net, CALLS_PER_CLIENT_MAX);
        let plans = (0..calls).map(|_| plan_call(&*net)).collect();
        let task = abandoning(net.clone(), worker.clone(), plans, reports.clone());
        net.spawn(Box::pin(task)).expect("a client");
    }
    drop(reports);
    let settle = net.clone();
    let finished = world.block_on(async move {
        let mut all = Vec::new();
        while let Some(report) = received.recv().await {
            all.push(report);
        }
        worker.close();
        sleep(&settle, SETTLE_MS).await;
        all
    });
    let accepted = drain(&mut arrivals)
        .iter()
        .filter(|event| matches!(event, Event::Accepted(_)))
        .count();
    let judged = finished
        .map_err(|error| error.to_string())
        .and_then(|reports| judge_reports(seed, &reports, &[ErrorCode::NetworkError]));
    let summary = format!("{clients} clients, {accepted} connections");
    outcome(&world, seed, judged, summary)
}

struct Started {
    workers: Arc<Mutex<Vec<AnonRpcWorker>>>,
}

impl Started {
    fn new() -> Started {
        Started {
            workers: Arc::new(Mutex::new(Vec::new())),
        }
    }

    fn start(
        &self,
        net: &Arc<dyn Net>,
        routes: Vec<Route>,
    ) -> impl Fn() -> AnonRpcWorker + Send + Sync + 'static {
        let (workers, net) = (self.workers.clone(), net.clone());
        move || {
            let mut workers = workers.lock().unwrap();
            let index = u32::try_from(workers.len()).expect("few workers");
            let route = routes.get(workers.len()).copied().unwrap_or(Route::Ok);
            let worker = sim_worker(&net, index.min(POOL_WORKERS_MAX - 1), route);
            workers.push(worker.clone());
            worker
        }
    }

    fn all(&self) -> Vec<AnonRpcWorker> {
        self.workers.lock().unwrap().clone()
    }
}

async fn open_workers(net: &Arc<dyn Net>, workers: &[AnonRpcWorker]) -> Vec<usize> {
    let mut open = Vec::new();
    for (index, worker) in workers.iter().enumerate() {
        let ready = within(net, WITHIN_MS, worker.ready()).await;
        if !matches!(ready, Some(Err(error)) if error.code() == ErrorCode::Closed) {
            open.push(index);
        }
    }
    open
}

fn expected_code(route: Route) -> Report {
    match route {
        Route::Ok => Ok(true),
        Route::Fail => Err(ErrorCode::NetworkError),
        Route::Hang | Route::Stuck => Err(ErrorCode::Timeout),
    }
}

fn plan_routes(net: &dyn Net) -> Vec<Route> {
    (0..draw(net, BAD_ROUTES_MAX + 1))
        .map(|_| match draw(net, 3) {
            0 => Route::Fail,
            1 => Route::Hang,
            _ => Route::Stuck,
        })
        .collect()
}

const CLOSING_DELAY_MS: u64 = 200;
const CLOSE_AT_MS_MAX: u64 = CLOSING_DELAY_MS / 2;

fn judge_closing(seed: u64, warm: Report, slow: &[Report]) -> Result<u32, String> {
    for report in slow {
        match report {
            Err(ErrorCode::Closed) => {}
            Err(ErrorCode::NetworkError) if faulty(seed) => {}
            Ok(_) => return Err("a call outlived the close".to_owned()),
            Err(code) => return Err(format!("a slow call failed with {code:?}")),
        }
    }
    judge_reports(seed, &[warm], &[ErrorCode::NetworkError])
}

async fn slow_calls(
    net: Arc<dyn Net>,
    worker: AnonRpcWorker,
    clients: u64,
    close_at_ms: u64,
) -> (Report, Vec<Report>) {
    let warm = call(&worker, Request::get("http://rpc.sim/"), b"ok").await;
    let (reports, mut received) = mpsc::channel(REPORTS_MAX);
    for _ in 0..clients {
        let (worker, reports) = (worker.clone(), reports.clone());
        let task = async move {
            let slow = Request::get(format!("http://rpc.sim/delay/{CLOSING_DELAY_MS}"));
            reports.send(call(&worker, slow, b"ok").await).await.ok();
        };
        net.spawn(Box::pin(task)).expect("a slow call");
    }
    drop(reports);
    sleep(&net, close_at_ms).await;
    worker.close();
    let mut slow = Vec::new();
    while let Some(report) = received.recv().await {
        slow.push(report);
    }
    sleep(&net, SETTLE_MS).await;
    (warm, slow)
}

fn run_closing(seed: u64, canary: Option<&str>) -> Outcome {
    let world = world(seed, canary);
    let net = world.net();
    let (events, _arrivals) = mpsc::channel(EVENTS_MAX);
    listen(&world, &net, 1, &events);
    let worker = sim_worker(&net, 0, Route::Ok);
    let clients = 2 + draw(&*net, CLIENTS_MAX - 1);
    let close_at_ms = 1 + draw(&*net, CLOSE_AT_MS_MAX);
    let finished = world.block_on(slow_calls(net.clone(), worker, clients, close_at_ms));
    let judged = finished
        .map_err(|error| error.to_string())
        .and_then(|(warm, slow)| judge_closing(seed, warm, &slow));
    let summary = format!("{clients} slow calls, closed at {close_at_ms} ms");
    outcome(&world, seed, judged, summary)
}

async fn replace_calls(net: Arc<dyn Net>, worker: AnonRpcWorker, calls: usize) -> Vec<Report> {
    let mut reports = Vec::new();
    for _ in 0..calls {
        reports.push(call(&worker, Request::get("http://rpc.sim/"), b"ok").await);
    }
    let (burst, mut received) = mpsc::channel(4);
    for _ in 0..3 {
        let (worker, burst) = (worker.clone(), burst.clone());
        let task = async move {
            let report = call(&worker, Request::get("http://rpc.sim/delay/50"), b"ok").await;
            burst.send(report).await.ok();
        };
        net.spawn(Box::pin(task)).expect("a burst call");
    }
    drop(burst);
    while let Some(report) = received.recv().await {
        reports.push(report);
    }
    worker.close();
    sleep(&net, SETTLE_MS).await;
    reports
}

fn judge_replacing(
    seed: u64,
    routes: &[Route],
    reports: &[Report],
    open: &[usize],
) -> Result<u32, String> {
    if !open.is_empty() {
        return Err(format!("workers {open:?} stayed open after close"));
    }
    let allowed = [
        ErrorCode::NetworkError,
        ErrorCode::Timeout,
        ErrorCode::Closed,
    ];
    if faulty(seed) {
        return judge_reports(seed, reports, &allowed);
    }
    let (planned, rest) = reports.split_at(routes.len());
    let expected: Vec<Report> = routes.iter().map(|route| expected_code(*route)).collect();
    if planned != expected {
        return Err(format!("calls settled as {reports:?} on routes {routes:?}"));
    }
    judge_reports(seed, rest, &allowed)
}

fn run_replacing(seed: u64, canary: Option<&str>) -> Outcome {
    let world = world(seed, canary);
    let net = world.net();
    let (events, _seen) = mpsc::channel(EVENTS_MAX);
    listen(&world, &net, POOL_WORKERS_MAX, &events);
    let routes = plan_routes(&*net);
    let started = Started::new();
    let mut options = ReplacingOptions::default();
    options.call_timeout = Some(Duration::from_millis(CALL_TIMEOUT_MS));
    options.ready_timeout = Some(Duration::from_millis(READY_TIMEOUT_MS));
    let start = started.start(&net, routes.clone());
    let worker = AnonRpcWorker::replacing_for_tests(start, options, net.clone());
    let calls = routes.len() + 2;
    let (task_net, check_net) = (net.clone(), net.clone());
    let all = started.workers.clone();
    let finished = world.block_on(async move {
        let reports = replace_calls(task_net, worker, calls).await;
        let workers = all.lock().unwrap().clone();
        (reports, open_workers(&check_net, &workers).await)
    });
    let count = started.all().len();
    let judged = finished
        .map_err(|error| error.to_string())
        .and_then(|(reports, open)| judge_replacing(seed, &routes, &reports, &open));
    let summary = format!("{} bad routes, {count} workers", routes.len());
    outcome(&world, seed, judged, summary)
}

fn busiest(events: &[Event]) -> Result<usize, String> {
    let mut busy: Vec<u32> = vec![0; POOL_WORKERS_MAX as usize];
    let mut most = 0;
    for event in events {
        match *event {
            Event::Begin(worker) => busy[worker as usize] += 1,
            Event::End(worker) => {
                let slot = &mut busy[worker as usize];
                *slot = slot.checked_sub(1).ok_or("a request ended twice")?;
            }
            Event::Accepted(_) => {}
        }
        most = most.max(busy.iter().filter(|count| **count > 0).count());
    }
    Ok(most)
}

fn pool_options(net: &dyn Net) -> WorkerPoolOptions {
    let max_workers = 1 + usize::try_from(draw(net, 3)).expect("small");
    let mut options = WorkerPoolOptions::new(max_workers);
    options.spare = usize::try_from(draw(net, 2))
        .expect("small")
        .min(max_workers);
    if draw(net, 2) == 0 {
        options.idle_close = Some(Duration::from_millis(100 + draw(net, 200)));
    }
    options
}

fn spawn_pool_calls(net: &Arc<dyn Net>, pool: &WorkerPool, reports: &mpsc::Sender<Report>) -> u64 {
    let groups = 2 + draw(&**net, 4);
    let calls = 4 + draw(&**net, POOL_CALLS_MAX - 3);
    for _ in 0..calls {
        let key = format!("g{}", draw(&**net, groups));
        let (start_ms, delay_ms) = (draw(&**net, 400), draw(&**net, DELAY_MS_MAX));
        let (task_net, reports) = (net.clone(), reports.clone());
        let group = pool.group(&key).expect("an open pool");
        let task = async move {
            sleep(&task_net, start_ms).await;
            let url = format!("http://rpc.sim/delay/{delay_ms}");
            let report = call(&group, Request::get(url), b"ok").await;
            reports.send(report).await.ok();
        };
        net.spawn(Box::pin(task)).expect("a pool call");
    }
    calls
}

fn run_pool(seed: u64, canary: Option<&str>) -> Outcome {
    let world = world(seed, canary);
    let net = world.net();
    let (events, mut arrivals) = mpsc::channel(EVENTS_MAX);
    listen(&world, &net, POOL_WORKERS_MAX, &events);
    let options = pool_options(&*net);
    let max_workers = options.max_workers;
    let started = Started::new();
    let pool =
        WorkerPool::for_tests(started.start(&net, Vec::new()), options, &net).expect("a pool");
    let (reports, mut received) = mpsc::channel(REPORTS_MAX);
    let calls = spawn_pool_calls(&net, &pool, &reports);
    drop(reports);
    let (check_net, all) = (net.clone(), started.workers.clone());
    let finished = world.block_on(async move {
        let mut reports = Vec::new();
        while let Some(report) = received.recv().await {
            reports.push(report);
        }
        pool.close();
        sleep(&check_net, SETTLE_MS).await;
        let workers = all.lock().unwrap().clone();
        (reports, open_workers(&check_net, &workers).await)
    });
    let count = started.all().len();
    let events = drain(&mut arrivals);
    let judged = finished
        .map_err(|error| error.to_string())
        .and_then(|(reports, open)| judge_pool(seed, &reports, &open, &events, max_workers, count));
    let summary = format!("{calls} calls, max {max_workers}, {count} workers");
    outcome(&world, seed, judged, summary)
}

fn judge_pool(
    seed: u64,
    reports: &[Report],
    open: &[usize],
    events: &[Event],
    max_workers: usize,
    count: usize,
) -> Result<u32, String> {
    if count >= POOL_WORKERS_MAX as usize {
        return Err(format!("the pool started {count} workers"));
    }
    if !open.is_empty() {
        return Err(format!(
            "workers {open:?} stayed open after the pool closed"
        ));
    }
    let busiest = busiest(events)?;
    if !faulty(seed) && busiest > max_workers {
        return Err(format!(
            "{busiest} workers served at once over a budget of {max_workers}"
        ));
    }
    judge_reports(seed, reports, &[ErrorCode::NetworkError, ErrorCode::Closed])
}

fn run_set(scenario: Scenario, canary: Option<&str>) -> Vec<(u64, Outcome)> {
    SEEDS
        .iter()
        .map(|&seed| (seed, scenario(seed, canary)))
        .collect()
}

fn judge_set(outcomes: &[(u64, Outcome)]) -> Result<(), String> {
    let mut total = Injected::default();
    for (seed, outcome) in outcomes {
        if let Verdict::Fail(reason) = &outcome.verdict {
            return Err(format!("seed {seed}: {reason}"));
        }
        total.refused += outcome.injected.refused;
        total.resets += outcome.injected.resets;
        total.delayed += outcome.injected.delayed;
    }
    if total.refused == 0 || total.delayed == 0 {
        return Err(format!(
            "the seeds asked for faults that never came up: {total:?}"
        ));
    }
    Ok(())
}

fn replays(name: &str, scenario: Scenario) {
    let first = run_set(scenario, None);
    let again = run_set(scenario, None);
    assert_eq!(first, again, "{name}: a seed replayed differently");
    judge_set(&first).unwrap_or_else(|reason| panic!("{name}: {reason}"));
    let digests: BTreeSet<u64> = first.iter().map(|(_, outcome)| outcome.digest).collect();
    assert_eq!(
        digests.len(),
        SEEDS.len(),
        "{name}: the digest tells every seed apart"
    );
    let passed = first
        .iter()
        .filter(|(_, outcome)| outcome.verdict == Verdict::Pass)
        .count();
    println!("{name}: {} seeds, {passed} passed", SEEDS.len());
    for (seed, outcome) in &first {
        println!("  seed {seed}: {:?}, {}", outcome.verdict, outcome.summary);
    }
}

fn caught(name: &str, scenario: Scenario) -> Vec<&'static str> {
    let mut caught = Vec::new();
    for canary in CANARIES {
        match judge_set(&run_set(scenario, Some(canary.name))) {
            Err(reason) => {
                println!("{name}: canary {} caught, {reason}", canary.name);
                caught.push(canary.name);
            }
            Ok(()) => println!("{name}: canary {} not caught", canary.name),
        }
    }
    caught
}

#[test]
fn worker_seeds_pass_and_replay() {
    replays("worker", run_worker);
}

#[test]
fn abandoning_seeds_pass_and_replay() {
    replays("abandoning", run_abandoning);
}

#[test]
fn closing_seeds_pass_and_replay() {
    replays("closing", run_closing);
}

#[test]
fn replacing_seeds_pass_and_replay() {
    replays("replacing", run_replacing);
}

#[test]
fn pool_seeds_pass_and_replay() {
    replays("pool", run_pool);
}

#[test]
fn worker_seeds_catch_canaries() {
    let caught = caught("worker", run_worker);
    assert!(caught.contains(&"pipe-drops-a-byte"), "{caught:?}");
    assert!(caught.contains(&"reader-wake-lost"), "{caught:?}");
}

#[test]
fn abandoning_seeds_catch_canaries() {
    let caught = caught("abandoning", run_abandoning);
    assert!(caught.contains(&"pipe-drops-a-byte"), "{caught:?}");
}

#[test]
fn closing_seeds_catch_canaries() {
    let caught = caught("closing", run_closing);
    assert!(caught.contains(&"pipe-drops-a-byte"), "{caught:?}");
}

#[test]
fn replacing_seeds_catch_canaries() {
    let caught = caught("replacing", run_replacing);
    assert!(caught.contains(&"pipe-drops-a-byte"), "{caught:?}");
}

#[test]
fn pool_seeds_catch_canaries() {
    let caught = caught("pool", run_pool);
    assert!(caught.contains(&"pipe-drops-a-byte"), "{caught:?}");
}

#[test]
fn the_comparator_sees_a_changed_run() {
    let first = run_worker(1, None);
    let mut changed = first.clone();
    changed.digest ^= 1;
    assert_ne!(first, changed);
    assert_ne!(run_worker(1, None).digest, run_worker(2, None).digest);
}

#[test]
fn drops_a_connection_idle_for_fifteen_seconds() {
    let world = World::new(0);
    let net = world.net();
    let (events, mut arrivals) = mpsc::channel(EVENTS_MAX);
    listen(&world, &net, 1, &events);
    let worker = sim_worker(&net, 0, Route::Ok);
    let accepted = |seen: &mut mpsc::Receiver<Event>| drain(seen).len();
    let task_net = net.clone();
    let counts = world.block_on(async move {
        let mut counts = Vec::new();
        for idle_ms in [0, IDLE_MS - 1_000, IDLE_MS] {
            sleep(&task_net, idle_ms).await;
            let report = call(&worker, Request::get("http://rpc.sim/"), b"ok").await;
            assert_eq!(report, Ok(true));
            sleep(&task_net, 1).await;
            counts.push(accepted(&mut arrivals));
        }
        counts
    });
    let counts = counts.expect("the run finishes");
    assert_eq!(
        counts,
        [3, 2, 3],
        "accepted, begun and ended events per call"
    );
}

const WHOLE_REPLY: &[u8] = b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok";
const HEAD_PART: &[u8] = b"HTTP/1.1 200 OK\r\nContent-Le";
const BODY_PART: &[u8] = b"HTTP/1.1 200 OK\r\nContent-Length: 10\r\n\r\n01234";
const REFUSAL_KIND: &str = "ExitPolicyRejected";
const REFUSED: NetError = NetError::Failed(REFUSAL_KIND);
const COLLAPSED: NetError = NetError::Failed("CircuitCollapse");
const ENDED: NetError = NetError::Failed("RemoteStreamReset");
const PARTIAL_WRITE_BYTES: usize = 8;

struct Loss {
    name: &'static str,
    url: &'static str,
    script: Script,
    calls: usize,
    kind: Option<&'static str>,
}

const fn script(acts: &'static [Act]) -> Script {
    Script {
        acts,
        writable: usize::MAX,
        write_error: NetError::Reset,
    }
}

const LOSSES: &[Loss] = &[
    Loss {
        name: "tls refused before CONNECTED",
        url: "https://rpc.sim/echo",
        script: script(&[Act::Fail(REFUSED)]),
        calls: 1,
        kind: Some(REFUSAL_KIND),
    },
    Loss {
        name: "tls lost in the handshake after CONNECTED",
        url: "https://rpc.sim/echo",
        script: script(&[Act::Fail(NetError::Reset)]),
        calls: 1,
        kind: None,
    },
    Loss {
        name: "plain refused with the request queued",
        url: "http://rpc.sim/echo",
        script: script(&[Act::Fail(REFUSED)]),
        calls: 1,
        kind: None,
    },
    Loss {
        name: "lost after part of the request",
        url: "http://rpc.sim/echo",
        script: Script {
            writable: PARTIAL_WRITE_BYTES,
            write_error: COLLAPSED,
            ..script(&[])
        },
        calls: 1,
        kind: None,
    },
    Loss {
        name: "circuit collapse after the request",
        url: "http://rpc.sim/echo",
        script: script(&[Act::Fail(COLLAPSED)]),
        calls: 1,
        kind: None,
    },
    Loss {
        name: "lost in the response head",
        url: "http://rpc.sim/echo",
        script: script(&[Act::Read(HEAD_PART), Act::Fail(COLLAPSED)]),
        calls: 1,
        kind: None,
    },
    Loss {
        name: "lost in the response body",
        url: "http://rpc.sim/echo",
        script: script(&[Act::Read(BODY_PART), Act::Fail(ENDED)]),
        calls: 1,
        kind: None,
    },
    Loss {
        name: "lost on a reused connection",
        url: "http://rpc.sim/echo",
        script: script(&[
            Act::Read(WHOLE_REPLY),
            Act::AwaitWrite,
            Act::Fail(COLLAPSED),
        ]),
        calls: 2,
        kind: None,
    },
];

fn script_worker(net: &Arc<dyn Net>, script: Script) -> (AnonRpcWorker, Arc<AtomicUsize>) {
    let opened = Arc::new(AtomicUsize::new(0));
    let tor = SimTor {
        net: net.clone(),
        address: address(0),
        route: Route::Ok,
        script: Some(script),
        opened: opened.clone(),
    };
    let worker = AnonRpcWorker::for_tests(Arc::new(tor), Some(net.clone()), None);
    (worker, opened)
}

async fn lose(worker: &AnonRpcWorker, loss: &Loss) -> Result<anon_rpc::Error, String> {
    // Bound: a loss makes at most `loss.calls` calls.
    for call in 1..=loss.calls {
        let request = Request::post(loss.url).with_body(b"{}".to_vec());
        let outcome = match worker.fetch(request).await {
            Ok(response) => response.into_body().bytes().await.map(drop),
            Err(error) => Err(error),
        };
        match (outcome, call == loss.calls) {
            (Err(error), true) => return Ok(error),
            (Err(error), false) => return Err(format!("call {call} failed: {error:?}")),
            (Ok(()), true) => return Err(format!("call {call} succeeded")),
            (Ok(()), false) => {}
        }
    }
    Err("no call ran".into())
}

#[test]
fn only_a_stream_lost_before_any_request_byte_is_an_exit_failure() {
    let mut wrong = Vec::new();
    for loss in LOSSES {
        let world = World::new(0);
        let net = world.net();
        let (worker, opened) = script_worker(&net, loss.script.clone());
        let error = world
            .block_on(async move { lose(&worker, loss).await })
            .expect("the run finishes")
            .unwrap_or_else(|why| panic!("{}: {why}", loss.name));
        let kind = error
            .details()
            .iter()
            .find_map(|(name, value)| match value {
                anon_rpc::Value::String(kind) if name == "torKind" => Some(kind.clone()),
                _ => None,
            });
        let got = (
            opened.load(Ordering::Relaxed),
            error.code(),
            kind.as_deref(),
            error.is_tor_exit_failure(),
        );
        let wanted = (1, ErrorCode::NetworkError, loss.kind, loss.kind.is_some());
        if got != wanted {
            wrong.push(format!("{}: {got:?}, expected {wanted:?}", loss.name));
        }
    }
    assert!(
        wrong.is_empty(),
        "{} of {} rows:\n{}",
        wrong.len(),
        LOSSES.len(),
        wrong.join("\n")
    );
}

#[test]
#[ignore = "a hunt: SIM_FROM and SIM_COUNT pick the seeds, SIM_TRACE prints each event"]
fn hunt() {
    let from: u64 = std::env::var("SIM_FROM").map_or(0, |value| value.parse().expect("SIM_FROM"));
    let count: u64 =
        std::env::var("SIM_COUNT").map_or(HUNT_COUNT, |value| value.parse().expect("SIM_COUNT"));
    let scenarios: [(&str, Scenario); 5] = [
        ("worker", run_worker),
        ("abandoning", run_abandoning),
        ("closing", run_closing),
        ("replacing", run_replacing),
        ("pool", run_pool),
    ];
    let mut failed = Vec::new();
    for (name, scenario) in scenarios {
        let (mut passed, mut inconclusive, mut failures) = (0, 0, 0);
        for seed in from..from + count {
            match scenario(seed, None).verdict {
                Verdict::Pass => passed += 1,
                Verdict::Inconclusive(_) => inconclusive += 1,
                Verdict::Fail(reason) => {
                    failures += 1;
                    failed.push(format!("{name} seed {seed}: {reason}"));
                }
            }
        }
        println!(
            "{name}: {count} seeds, {passed} passed, {failures} failed, {inconclusive} inconclusive"
        );
    }
    assert!(failed.is_empty(), "{failed:#?}");
}
