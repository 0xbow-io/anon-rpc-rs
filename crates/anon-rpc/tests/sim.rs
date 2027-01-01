#![expect(
    clippy::disallowed_types,
    reason = "a start function is Fn + Sync, so it keeps the workers it makes behind a lock"
)]

use std::{
    borrow::Cow,
    collections::BTreeSet,
    future::{Future, poll_fn},
    net::{IpAddr, Ipv4Addr, SocketAddr},
    pin::{Pin, pin},
    sync::{
        Arc, Mutex,
        atomic::{AtomicBool, AtomicUsize, Ordering},
    },
    task::{Context, Poll, Waker},
    time::Duration,
};

use anon_rpc::{
    AnonRpcWorker, ErrorCode, GroupOptions, HostLoop, ReplacingOptions, Request, Stream as _,
    WorkerPool, WorkerPoolOptions,
    vectors::{Clients, Events, Name, Network, NetworkError, NoEvents, SharedClients},
};
use anon_rpc_catalog::{
    TOR_EXIT_FAILURE_KINDS,
    losses::{LOSSES, Loss, WHOLE_REPLY},
};
use channel::mpsc;
use http1::sim::{GzipShape, gzip_peer};
use poll_loop::{
    BoxFuture, ByteStream, HOST_TASKS_MAX, Net, NetError,
    sim::{CANARIES, Faults, Injected, SimListener, World},
};

const SEEDS: &[u64] = &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
const HUNT_COUNT: u64 = 256;
const SETTLE_MS: u64 = 1_000;
const WITHIN_MS: u64 = 100;
const CLOSED_WITHIN_MS: u64 = 10;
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
const STALL_HEAD: &[u8] = b"HTTP/1.1 200 OK\r\ncontent-length: 10\r\n\r\n01234";
const STALL_REST: &[u8] = b"56789";
const DEAD_HOST: &str = "dead.sim";
const FAIL_AT_MS_MAX: u64 = 80;
const FAILED_SLOW_MS: u64 = 200;
const AFTER_FAILURE_CALLS_MAX: usize = 8;
const HEALTH_SLOW_MS: u64 = 200;
const SPARE_READY_MS: u64 = 100;
const IDLE_CLOSE_MS: u64 = 100;
const POOL_LIMIT: usize = 4096;
const WARM_GROUPS: u32 = 6;
const REFUSED_CODE: ErrorCode = ErrorCode::PermissionDenied;
const REJECTED_CALLS: u64 = 3;
const LATE_START: &str = "the worker did not start in time";
const REASON_READ_MS_MAX: u64 = 1_000;
const LATE_STREAM: u64 = 0x6c61_7465;
const POOL_STREAM: u64 = 0x706f_6f6c;
const LATE_POOL_SEEDS_FROM: u64 = 1 << 32;
const LATE_POOL_SEEDS: &[u64] = &[
    LATE_POOL_SEEDS_FROM,
    LATE_POOL_SEEDS_FROM + 1,
    LATE_POOL_SEEDS_FROM + 4,
    LATE_POOL_SEEDS_FROM + 7,
];
const HOLD_MS: u64 = 600;
const GZIP_PIECE_GAP_MS: u64 = 1;
const GZIP_CALLS_MAX: u64 = 10;
const GZIP_KEYS: u64 = 4;
const FLOOD_GROUPS: u32 = 300;
const FLOOD_HANDLES: u64 = 1 << 14;
const TABLE_HANDLES: u64 = 1 << 16;
const HANDLES_PER_TURN_MAX: u64 = 200;
const HANDLE_IDLE_MS: u64 = 100;
const HANDLE_CALL_MS: u64 = 5_000;
const LATE_MS: u64 = 100;

const _: () = assert!(WITHIN_MS < SETTLE_MS && READY_TIMEOUT_MS < CALL_TIMEOUT_MS);
const _: () = assert!(FAILED_SLOW_MS > FAIL_AT_MS_MAX + 40 && HEALTH_SLOW_MS > WITHIN_MS);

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
    let ours = canary.filter(|name| anon_rpc::sim::is_known(name));
    anon_rpc::sim::arm(ours);
    assert!(
        world.arm(canary.filter(|_| ours.is_none())),
        "a known canary"
    );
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
    coding: Option<String>,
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

fn header_value<'h>(head: &'h str, name: &str) -> Option<&'h str> {
    head.split("\r\n")
        .skip(1)
        .filter_map(|line| line.split_once(':'))
        .find(|(line_name, _)| line_name.eq_ignore_ascii_case(name))
        .map(|(_, value)| value.trim())
}

fn parse_head(head: &str) -> Option<(String, String, usize)> {
    let mut lines = head.split("\r\n");
    let mut request = lines.next()?.split(' ');
    let (method, path) = (request.next()?.to_owned(), request.next()?.to_owned());
    let hop_by_hop = lines
        .filter_map(|line| line.split_once(':'))
        .any(|(name, _)| {
            CALLER_FIELDS
                .iter()
                .any(|(field, _)| name.eq_ignore_ascii_case(field))
        });
    if hop_by_hop {
        return None;
    }
    let length =
        header_value(head, "content-length").map_or(Some(0), |value| value.parse().ok())?;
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
    let coding = header_value(&head, "accept-encoding").map(str::to_owned);
    Some(Asked {
        method,
        path,
        body,
        coding,
    })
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

async fn answer(net: &Arc<dyn Net>, asked: &Asked, worker: u32) -> Vec<u8> {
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
        ("GET", Some("who"), Some(ms), _) => {
            sleep(net, ms.parse().unwrap_or(0)).await;
            respond(worker.to_string().as_bytes(), false)
        }
        _ => respond(b"ok", false),
    }
}

async fn stall(net: &Arc<dyn Net>, stream: &mut dyn ByteStream, ms: u64) -> Result<(), NetError> {
    write_all(stream, STALL_HEAD).await?;
    sleep(net, ms).await;
    write_all(stream, STALL_REST).await
}

async fn serve_conn(
    net: Arc<dyn Net>,
    mut stream: Box<dyn ByteStream>,
    worker: u32,
    mut events: mpsc::Sender<Event>,
) {
    let mut buffer = Vec::new();
    while let Some(asked) = next_request(&mut *stream, &mut buffer).await {
        events.send(Event::Begin(worker)).await.ok();
        let written = match (
            asked.path.strip_prefix("/stall/"),
            asked.path.strip_prefix("/gz/"),
        ) {
            (Some(ms), _) => stall(&net, &mut *stream, ms.parse().unwrap_or(0)).await,
            (None, Some(plan)) => serve_gzip(&net, &mut *stream, &asked, plan).await,
            (None, None) => write_all(&mut *stream, &answer(&net, &asked, worker).await).await,
        };
        events.send(Event::End(worker)).await.ok();
        if written.is_err() {
            return;
        }
    }
}

async fn serve(
    net: Arc<dyn Net>,
    listener: SimListener,
    worker: u32,
    mut events: mpsc::Sender<Event>,
) {
    while let Ok(stream) = listener.accept().await {
        events.send(Event::Accepted(worker)).await.ok();
        let conn = serve_conn(net.clone(), stream, worker, events.clone());
        net.spawn(Box::pin(conn)).expect("a connection task");
    }
}

fn gzip_plan(plan: &str) -> Option<(GzipShape, u64)> {
    let (shape, seed) = plan.split_once('/')?;
    let shape = *GzipShape::ALL.get(shape.parse::<usize>().ok()?)?;
    Some((shape, seed.parse().ok()?))
}

fn gzip_head(asked: &Asked, gzipped: bool, chunked: bool, body_bytes: usize) -> String {
    let mut head = String::from("HTTP/1.1 200 OK\r\n");
    if gzipped {
        head.push_str("content-encoding: gzip\r\n");
    }
    if let Some(coding) = &asked.coding {
        head = format!("{head}x-seen-accept-encoding: {coding}\r\n");
    }
    if chunked {
        head.push_str("transfer-encoding: chunked\r\n\r\n");
    } else {
        head = format!("{head}content-length: {body_bytes}\r\n\r\n");
    }
    head
}

async fn serve_gzip(
    net: &Arc<dyn Net>,
    stream: &mut dyn ByteStream,
    asked: &Asked,
    plan: &str,
) -> Result<(), NetError> {
    let Some((shape, seed)) = gzip_plan(plan) else {
        return write_all(stream, &respond(b"no such plan", false)).await;
    };
    let encoded = gzip_peer(shape, seed);
    let gzipped = asked
        .coding
        .as_deref()
        .is_some_and(|coding| coding.contains("gzip"));
    let chunked = gzipped && seed % 2 == 0;
    let (body, cuts) = if gzipped {
        (&encoded.wire[..], &encoded.cuts[..])
    } else {
        (&encoded.payload[..], &[][..])
    };
    let head = gzip_head(asked, gzipped, chunked, body.len());
    write_all(stream, head.as_bytes()).await?;
    if asked.method == "HEAD" {
        return Ok(());
    }
    let mut from = 0;
    for &cut in cuts.iter().chain(std::iter::once(&body.len())) {
        let piece = &body[from..cut];
        from = cut;
        if chunked {
            write_all(stream, format!("{:x}\r\n", piece.len()).as_bytes()).await?;
            write_all(stream, piece).await?;
            write_all(stream, b"\r\n").await?;
        } else {
            write_all(stream, piece).await?;
        }
        sleep(net, GZIP_PIECE_GAP_MS).await;
    }
    if chunked {
        write_all(stream, b"0\r\n\r\n").await?;
    }
    Ok(())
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
    Waiting(&'static str),
    Unread,
    Refused,
}

#[derive(Clone, Debug)]
enum Act {
    Read(&'static [u8]),
    AwaitWrite,
    Fail(NetError),
    Sleep(u64),
    Answer,
    Stall,
}

#[derive(Clone, Debug)]
struct Script {
    acts: Cow<'static, [Act]>,
    writable: usize,
    write_error: NetError,
    answered: bool,
}

struct Scripted {
    answered: bool,
    net: Arc<dyn Net>,
    sleep: Option<BoxFuture<Result<(), NetError>>>,
    closed: Arc<AtomicUsize>,
    script: Script,
    at: usize,
    offset: usize,
    writable: usize,
    wrote: bool,
}

impl Drop for Scripted {
    fn drop(&mut self) {
        self.closed.fetch_add(1, Ordering::Relaxed);
    }
}

impl ByteStream for Scripted {
    fn poll_read(&mut self, cx: &mut Context<'_>, buf: &mut [u8]) -> Poll<Result<usize, NetError>> {
        if let Some(Act::Sleep(ms)) = self.script.acts.get(self.at) {
            let net = &self.net;
            let sleep = self
                .sleep
                .get_or_insert_with(|| net.sleep_until_ms(net.now_ms().saturating_add(*ms)));
            if sleep.as_mut().poll(cx).is_pending() {
                return Poll::Pending;
            }
            self.sleep = None;
            self.at += 1;
        }
        if matches!(self.script.acts.get(self.at), Some(Act::Answer)) {
            self.answered = true;
            self.at += 1;
        }
        if matches!(self.script.acts.get(self.at), Some(Act::AwaitWrite)) {
            if !self.wrote {
                return Poll::Pending;
            }
            self.at += 1;
        }
        match self.script.acts.get(self.at) {
            None | Some(Act::AwaitWrite | Act::Sleep(_) | Act::Answer) => Poll::Ready(Ok(0)),
            Some(Act::Stall) => Poll::Pending,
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

    fn answered(&self) -> Option<bool> {
        Some(self.answered)
    }
}

struct SimTor {
    name: Name,
    net: Arc<dyn Net>,
    address: SocketAddr,
    route: Route,
    script: Option<Script>,
    opened: Arc<AtomicUsize>,
    closed: Arc<AtomicUsize>,
}

impl Network for SimTor {
    fn name(&self) -> Name {
        self.name
    }

    fn isolated(&self) -> Arc<dyn Network> {
        Arc::new(SimTor {
            name: self.name,
            net: self.net.clone(),
            address: self.address,
            route: self.route,
            script: self.script.clone(),
            opened: self.opened.clone(),
            closed: self.closed.clone(),
        })
    }

    fn bootstrap(&self) -> BoxFuture<Result<(), NetworkError>> {
        let route = self.route;
        Box::pin(async move {
            match route {
                Route::Stuck | Route::Waiting(_) | Route::Unread => {
                    std::future::pending::<()>().await;
                }
                Route::Refused => {
                    return Err(NetworkError::new(Name::Tor, REFUSED_CODE, "refused"));
                }
                Route::Ok | Route::Fail | Route::Hang => {}
            }
            Ok(())
        })
    }

    fn bootstrap_events(&self) -> Events {
        Box::pin(NoEvents)
    }

    fn boot_waiting(&self) -> BoxFuture<Option<NetworkError>> {
        let route = self.route;
        Box::pin(async move {
            if route == Route::Unread {
                std::future::pending::<()>().await;
            }
            let Route::Waiting(kind) = route else {
                return None;
            };
            Some(NetworkError {
                kind: Some(kind.into()),
                ..NetworkError::new(Name::Tor, ErrorCode::NetworkError, wait_reason(kind))
            })
        })
    }

    fn connect(
        &self,
        host: String,
        _port: u16,
    ) -> BoxFuture<Result<Box<dyn ByteStream>, NetworkError>> {
        let (net, address) = (self.net.clone(), self.address);
        let route = if host == DEAD_HOST {
            Route::Fail
        } else {
            self.route
        };
        let script = self.script.clone();
        let closed = self.closed.clone();
        self.opened.fetch_add(1, Ordering::Relaxed);
        Box::pin(async move {
            if let Some(script) = script {
                return Ok(Box::new(Scripted {
                    answered: script.answered,
                    net,
                    sleep: None,
                    closed,
                    writable: script.writable,
                    script,
                    at: 0,
                    offset: 0,
                    wrote: false,
                }) as Box<dyn ByteStream>);
            }
            match route {
                Route::Fail => Err(NetworkError {
                    kind: Some("RemoteStreamError".into()),
                    ..NetworkError::new(Name::Tor, ErrorCode::NetworkError, "no route")
                }),
                Route::Hang => std::future::pending().await,
                Route::Ok | Route::Stuck | Route::Waiting(_) | Route::Unread | Route::Refused => {
                    net.connect(address).await.map_err(|error| {
                        NetworkError::new(Name::Tor, ErrorCode::NetworkError, error.to_string())
                    })
                }
            }
        })
    }
}

fn sim_worker(net: &Arc<dyn Net>, worker: u32, route: Route) -> AnonRpcWorker {
    let tor = SimTor {
        name: Name::Tor,
        net: net.clone(),
        address: address(worker),
        route,
        script: None,
        opened: Arc::default(),
        closed: Arc::default(),
    };
    AnonRpcWorker::for_tests(Arc::new(tor), Some(net.clone()), None)
}

type Report = Result<bool, ErrorCode>;

async fn call(worker: &AnonRpcWorker, request: Request, expected: &[u8]) -> Report {
    call_kept(worker, request, expected)
        .await
        .map_err(|error| error.code())
}

async fn call_kept(
    worker: &AnonRpcWorker,
    request: Request,
    expected: &[u8],
) -> Result<bool, anon_rpc::Error> {
    let response = worker.fetch(request).await?;
    let body = response.into_body().bytes().await?;
    Ok(body == expected)
}

type Timed = (Result<bool, anon_rpc::Error>, u64);

fn mixed(seed: u64, stream: u64, index: u64) -> u64 {
    let mut z = seed
        .wrapping_add(stream.wrapping_mul(0x9e37_79b9_7f4a_7c15))
        .wrapping_add(index.wrapping_mul(0xd1b5_4a32_d192_ed03));
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn late_route(seed: u64, stream: u64, index: u64) -> Route {
    let kinds = anon_rpc_tor::kind::Kind::ALL;
    let drawn = mixed(seed, stream, index);
    let kind = drawn / 3 % u64::try_from(kinds.len()).expect("few kinds");
    match drawn % 3 {
        0 => Route::Stuck,
        1 => Route::Unread,
        _ => Route::Waiting(kinds[usize::try_from(kind).expect("few kinds")].name()),
    }
}

fn is_late(route: Route) -> bool {
    matches!(route, Route::Stuck | Route::Waiting(_) | Route::Unread)
}

fn wait_reason(kind: &str) -> String {
    format!("no directory cache can be reached ({kind})")
}

fn late_start_matches(error: &anon_rpc::Error, route: Route, took_ms: u64) -> Result<(), String> {
    let wanted = match route {
        Route::Waiting(kind) => format!("{LATE_START}: {}", wait_reason(kind)),
        _ => LATE_START.to_owned(),
    };
    if error.code() != ErrorCode::Timeout || error.to_string() != wanted {
        return Err(format!(
            "a late start on {route:?} ended {:?} {error}, not \"{wanted}\"",
            error.code()
        ));
    }
    let kind = match route {
        Route::Waiting(kind) if !TOR_EXIT_FAILURE_KINDS.contains(&kind) => Some(kind),
        _ => None,
    };
    if error.is_tor_exit_failure() || tor_kind(error).as_deref() != kind {
        return Err(format!(
            "a late start on {route:?} carries the details {:?}, not the kind {kind:?}",
            error.details()
        ));
    }
    let read_ms = if route == Route::Unread {
        REASON_READ_MS_MAX
    } else {
        0
    };
    let limit_ms = READY_TIMEOUT_MS + read_ms + WITHIN_MS;
    if took_ms > limit_ms {
        return Err(format!(
            "a late start on {route:?} ended after {took_ms} ms, over {limit_ms}"
        ));
    }
    Ok(())
}

fn judge_late_starts(routes: &[Route], timed: &[Timed]) -> Result<(), String> {
    for (route, (ended, took_ms)) in routes.iter().zip(timed) {
        if !is_late(*route) {
            continue;
        }
        let Err(error) = ended else {
            return Err(format!("a late start on {route:?} answered"));
        };
        late_start_matches(error, *route, *took_ms)?;
    }
    Ok(())
}

struct Planned {
    request: Request,
    expected: Vec<u8>,
}

const CALLER_FIELDS: [(&str, &str); 7] = [
    ("Connection", "upgrade"),
    ("Keep-Alive", "timeout=5"),
    ("TE", "trailers"),
    ("Trailer", "x-sum"),
    ("Upgrade", "h2c"),
    ("Proxy-Connection", "keep-alive"),
    ("Expect", "100-continue"),
];

fn with_caller_fields(request: Request) -> Request {
    CALLER_FIELDS
        .iter()
        .fold(request, |request, (name, value)| {
            request.header(name, *value).expect("a valid field")
        })
}

fn plan_call(net: &dyn Net) -> Planned {
    let key = KEYS[usize::try_from(draw(net, 3)).expect("small")];
    let length = usize::try_from(draw(net, BODY_BYTES_MAX)).expect("small");
    let (request, expected) = match draw(net, 3) {
        0 => {
            let body = pattern(length);
            let request = Request::post("http://rpc.sim/echo").with_body(body.clone());
            (with_caller_fields(request), body)
        }
        1 => (
            with_caller_fields(Request::get(format!("http://rpc.sim/size/{length}"))),
            pattern(length),
        ),
        _ => (
            with_caller_fields(Request::get(format!(
                "http://rpc.sim/size/{length}/chunked"
            ))),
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

async fn client(worker: AnonRpcWorker, plans: Vec<Planned>, mut reports: mpsc::Sender<Report>) {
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
    mut reports: mpsc::Sender<Report>,
) {
    for plan in plans {
        if draw(&*net, 2) == 0 {
            let slow = Request::get(format!("http://rpc.sim/delay/{ABANDON_DELAY_MS}"));
            let deadline_ms = 1 + draw(&*net, ABANDON_WITHIN_MS_MAX);
            if let Some(settled) = within(&net, deadline_ms, call(&worker, slow, b"ok")).await {
                reports.send(settled).await.ok();
            }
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
    most_alive: Arc<AtomicUsize>,
}

impl Started {
    fn new() -> Started {
        Started {
            workers: Arc::new(Mutex::new(Vec::new())),
            most_alive: Arc::default(),
        }
    }

    fn start(
        &self,
        net: &Arc<dyn Net>,
        routes: Vec<Route>,
    ) -> impl Fn() -> AnonRpcWorker + Send + Sync + 'static {
        let (workers, net) = (self.workers.clone(), net.clone());
        let most_alive = self.most_alive.clone();
        move || {
            let mut workers = workers.lock().unwrap();
            let alive = workers.iter().filter(|old| !old.closed_for_tests()).count();
            most_alive.fetch_max(alive + 1, Ordering::Relaxed);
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

    fn count(&self) -> usize {
        self.workers.lock().unwrap().len()
    }

    fn most_alive(&self) -> usize {
        self.most_alive.load(Ordering::Relaxed)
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
        Route::Hang | Route::Stuck | Route::Waiting(_) | Route::Unread => Err(ErrorCode::Timeout),
        Route::Refused => Err(REFUSED_CODE),
    }
}

fn plan_routes(net: &dyn Net, seed: u64) -> Vec<Route> {
    (0..draw(net, BAD_ROUTES_MAX + 1))
        .map(|index| match draw(net, 3) {
            0 => Route::Fail,
            1 => Route::Hang,
            _ => late_route(seed, LATE_STREAM, index),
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
        let (worker, mut reports) = (worker.clone(), reports.clone());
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

const PARKED_CALLERS_MAX: u64 = 4;
const PARKED_REPORTS_MAX: u32 = 4;
const PARKED_START_MS_MAX: u64 = 200;

fn parked_worker(net: &Arc<dyn Net>) -> AnonRpcWorker {
    let tor = SimTor {
        name: Name::Tor,
        net: net.clone(),
        address: address(0),
        route: Route::Ok,
        script: None,
        opened: Arc::default(),
        closed: Arc::default(),
    };
    AnonRpcWorker::parked_for_tests(Arc::new(tor), net)
}

async fn parked_calls(
    net: Arc<dyn Net>,
    worker: AnonRpcWorker,
    starts_ms: Vec<u64>,
    close_at_ms: Option<u64>,
) -> Vec<(u64, u64, Report)> {
    let (reports, mut received) = mpsc::channel(PARKED_REPORTS_MAX);
    for start_ms in starts_ms {
        let (at, worker, mut reports) = (net.clone(), worker.clone(), reports.clone());
        let task = async move {
            sleep(&at, start_ms).await;
            let report = call(&worker, Request::get("http://rpc.sim/"), b"ok").await;
            reports.send((start_ms, at.now_ms(), report)).await.ok();
        };
        net.spawn(Box::pin(task)).expect("a caller");
    }
    drop(reports);
    if let Some(close_at_ms) = close_at_ms {
        sleep(&net, close_at_ms).await;
        worker.close();
    }
    drop(worker);
    let mut all = Vec::new();
    while let Some(report) = received.recv().await {
        all.push(report);
    }
    all
}

fn judge_parked(
    seed: u64,
    close_at_ms: Option<u64>,
    reports: &[(u64, u64, Report)],
) -> Result<u32, String> {
    let mut answered = 0;
    for (start_ms, end_ms, report) in reports {
        let closed = close_at_ms.is_some_and(|close_ms| close_ms <= *end_ms);
        match report {
            Ok(true) if close_at_ms.is_none_or(|close_ms| close_ms > *start_ms) => answered += 1,
            Err(ErrorCode::Closed) if closed => {}
            Err(ErrorCode::NetworkError | ErrorCode::Timeout) if faulty(seed) => {}
            other => {
                return Err(format!(
                    "a call from {start_ms} ms settled as {other:?} with the close at {close_at_ms:?}"
                ));
            }
        }
    }
    Ok(answered.max(u32::from(close_at_ms.is_some())))
}

fn run_parked(seed: u64, canary: Option<&str>) -> Outcome {
    let world = world(seed, canary);
    let net = world.net();
    let (events, _arrivals) = mpsc::channel(EVENTS_MAX);
    listen(&world, &net, 1, &events);
    let worker = parked_worker(&net);
    let callers = 1 + draw(&*net, PARKED_CALLERS_MAX);
    let starts_ms: Vec<u64> = (0..callers)
        .map(|_| draw(&*net, PARKED_START_MS_MAX))
        .collect();
    let close_at_ms = (draw(&*net, 2) == 0).then(|| draw(&*net, PARKED_START_MS_MAX));
    let summary = format!("calls from {starts_ms:?} ms, closed at {close_at_ms:?}");
    let finished = world.block_on(parked_calls(net.clone(), worker, starts_ms, close_at_ms));
    let judged = finished
        .map_err(|error| error.to_string())
        .and_then(|reports| judge_parked(seed, close_at_ms, &reports));
    outcome(&world, seed, judged, summary)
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

async fn replace_calls(
    net: Arc<dyn Net>,
    worker: AnonRpcWorker,
    calls: usize,
) -> (Vec<Report>, Vec<Timed>) {
    let (mut reports, mut timed) = (Vec::new(), Vec::new());
    for _ in 0..calls {
        let began_ms = net.now_ms();
        let ended = call_kept(&worker, Request::get("http://rpc.sim/"), b"ok").await;
        reports.push(ended.as_ref().copied().map_err(anon_rpc::Error::code));
        timed.push((ended, net.now_ms() - began_ms));
    }
    let (burst, mut received) = mpsc::channel(4);
    for _ in 0..3 {
        let (worker, mut burst) = (worker.clone(), burst.clone());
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
    (reports, timed)
}

fn judge_replacing(
    seed: u64,
    routes: &[Route],
    (reports, timed): &(Vec<Report>, Vec<Timed>),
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
    let (planned, rest) = reports.split_at(routes.len());
    let expected: Vec<Report> = routes.iter().map(|route| expected_code(*route)).collect();
    if planned != expected {
        return Err(format!("calls settled as {reports:?} on routes {routes:?}"));
    }
    judge_late_starts(routes, timed)?;
    judge_reports(seed, rest, &allowed)
}

fn run_replacing(seed: u64, canary: Option<&str>) -> Outcome {
    let world = world(seed, canary);
    let net = world.net();
    let (events, _seen) = mpsc::channel(EVENTS_MAX);
    listen(&world, &net, POOL_WORKERS_MAX, &events);
    let routes = plan_routes(&*net, seed);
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
        .and_then(|(ended, open)| judge_replacing(seed, &routes, &ended, &open));
    let summary = format!("{} bad routes, {count} workers", routes.len());
    outcome(&world, seed, judged, summary)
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

type Served = (u64, Result<u32, ErrorCode>);

async fn who(worker: &AnonRpcWorker, request: Request) -> Result<u32, ErrorCode> {
    who_kept(worker, request)
        .await
        .map_err(|error| error.code())
}

async fn who_kept(worker: &AnonRpcWorker, request: Request) -> Result<u32, anon_rpc::Error> {
    let response = worker.fetch(request).await?;
    let body = response.into_body().bytes().await?;
    std::str::from_utf8(&body)
        .ok()
        .and_then(|text| text.parse().ok())
        .ok_or_else(|| anon_rpc::Error::new(ErrorCode::InternalError, "not a worker index"))
}

fn pool_late_route(seed: u64) -> Option<Route> {
    (seed >= LATE_POOL_SEEDS_FROM).then(|| late_route(seed, POOL_STREAM, 0))
}

type LateEnds = Arc<Mutex<Vec<Result<bool, String>>>>;

fn pool_late_end(error: &anon_rpc::Error, route: Route, took_ms: u64) -> Result<bool, String> {
    match late_start_matches(error, route, took_ms) {
        Ok(()) => Ok(matches!(route, Route::Waiting(_))),
        Err(reason) => late_start_matches(error, Route::Stuck, took_ms)
            .map(|()| false)
            .map_err(|_| reason),
    }
}

fn judge_pool_late(late: Option<Route>, ends: &[Result<bool, String>]) -> Result<(), String> {
    let mut reasoned = false;
    for end in ends {
        reasoned |= end.clone()?;
    }
    if let Some(route @ Route::Waiting(_)) = late
        && !ends.is_empty()
        && !reasoned
    {
        return Err(format!("no late start on {route:?} gave its reason"));
    }
    Ok(())
}

fn spawn_pool_calls(
    net: &Arc<dyn Net>,
    pool: &WorkerPool,
    reports: &mpsc::Sender<Served>,
    (late, late_ends): (Option<Route>, &LateEnds),
) -> u64 {
    let groups = 2 + draw(&**net, 4);
    let calls = 4 + draw(&**net, POOL_CALLS_MAX - 3);
    for _ in 0..calls {
        let key = draw(&**net, groups);
        let (start_ms, delay_ms) = (draw(&**net, 400), draw(&**net, DELAY_MS_MAX));
        let (task_net, mut reports, late_ends) = (net.clone(), reports.clone(), late_ends.clone());
        let group = pool.group(&format!("g{key}")).expect("an open pool");
        let task = async move {
            sleep(&task_net, start_ms).await;
            let url = format!("http://rpc.sim/who/{delay_ms}");
            let began_ms = task_net.now_ms();
            let served = who_kept(&group, Request::get(url)).await;
            let took_ms = task_net.now_ms() - began_ms;
            if let (Err(error), Some(route)) = (&served, late)
                && error.code() == ErrorCode::Timeout
            {
                let judged = pool_late_end(error, route, took_ms);
                late_ends.lock().unwrap().push(judged);
            }
            reports
                .send((key, served.map_err(|error| error.code())))
                .await
                .ok();
        };
        net.spawn(Box::pin(task)).expect("a pool call");
    }
    calls
}

async fn close_and_free(
    net: &Arc<dyn Net>,
    pool: &WorkerPool,
    all: &Mutex<Vec<AnonRpcWorker>>,
    key: &str,
) -> Result<(), String> {
    let group = pool.group(key).expect("an open pool");
    let Ok(index) = who(&group, Request::get("http://rpc.sim/who/0")).await else {
        return Ok(());
    };
    group.close();
    drop(group);
    sleep(net, CLOSED_WITHIN_MS).await;
    let served = all.lock().unwrap().get(index as usize).cloned();
    if served.is_some_and(|worker| !worker.closed_for_tests()) {
        return Err(format!(
            "worker {index} stayed open after its group closed and its handle was freed"
        ));
    }
    Ok(())
}

fn flood(pool: &WorkerPool) {
    // Bound: FLOOD_GROUPS groups, more than the pool's mailbox holds.
    for n in 0..FLOOD_GROUPS {
        drop(pool.group(&format!("flood{n}")).expect("an open pool"));
    }
}

async fn close_in_a_full_turn(
    net: &Arc<dyn Net>,
    pool: &WorkerPool,
    all: &Mutex<Vec<AnonRpcWorker>>,
) -> Result<(), String> {
    let group = pool.group("flooded").expect("an open pool");
    let Ok(index) = who(&group, Request::get("http://rpc.sim/who/0")).await else {
        return Ok(());
    };
    flood(pool);
    group.close();
    sleep(net, CLOSED_WITHIN_MS).await;
    let served = all.lock().unwrap().get(index as usize).cloned();
    if served.is_some_and(|worker| !worker.closed_for_tests()) {
        return Err(format!(
            "worker {index} stayed open after its group closed on a full mailbox"
        ));
    }
    Ok(())
}

fn run_pool(seed: u64, canary: Option<&str>) -> Outcome {
    let world = world(seed, canary);
    let net = world.net();
    let (events, _seen) = mpsc::channel(EVENTS_MAX);
    listen(&world, &net, POOL_WORKERS_MAX, &events);
    let mut options = pool_options(&*net);
    let max_workers = options.max_workers;
    let started = Started::new();
    let late = pool_late_route(seed);
    if late.is_some() {
        options.ready_timeout = Some(Duration::from_millis(READY_TIMEOUT_MS));
    }
    let routes = late.into_iter().collect();
    let pool = WorkerPool::for_tests(started.start(&net, routes), options, &net).expect("a pool");
    let (reports, mut received) = mpsc::channel(REPORTS_MAX);
    let late_ends = LateEnds::default();
    let calls = spawn_pool_calls(&net, &pool, &reports, (late, &late_ends));
    drop(reports);
    let (check_net, all) = (net.clone(), started.workers.clone());
    let finished = world.block_on(async move {
        let mut reports = Vec::new();
        while let Some(report) = received.recv().await {
            reports.push(report);
        }
        let freed = close_and_free(&check_net, &pool, &all, "closing").await;
        pool.close();
        sleep(&check_net, SETTLE_MS).await;
        let workers = all.lock().unwrap().clone();
        (reports, freed, open_workers(&check_net, &workers).await)
    });
    let (count, most_alive) = (started.count(), started.most_alive());
    let judged = finished
        .map_err(|error| error.to_string())
        .and_then(|(reports, freed, open)| {
            freed?;
            judge_budget(count, most_alive, max_workers, &open)?;
            judge_pool_late(late, &late_ends.lock().unwrap())?;
            judge_pool(seed, &reports, late.is_some())
        });
    let summary = match late {
        Some(route) => format!("{calls} calls, max {max_workers}, {count} workers, late {route:?}"),
        None => format!("{calls} calls, max {max_workers}, {count} workers"),
    };
    outcome(&world, seed, judged, summary)
}

fn free_handles(pool: &WorkerPool, key: &str, count: u64) {
    for _ in 0..count {
        drop(pool.group(key).expect("an open pool"));
    }
}

async fn cut_call_frees_its_worker(
    net: &Arc<dyn Net>,
    pool: &WorkerPool,
    all: &Mutex<Vec<AnonRpcWorker>>,
    idle_ms: u64,
) -> Result<bool, String> {
    let group = pool.group("cut").expect("an open pool");
    let Ok(index) = who(&group, Request::get("http://rpc.sim/who/0")).await else {
        return Ok(false);
    };
    let slow = Request::get(format!("http://rpc.sim/who/{HANDLE_CALL_MS}"));
    let mut call = Box::pin(who(&group, slow));
    let wait_ms = 1 + draw(&**net, 20);
    if within(net, wait_ms, call.as_mut()).await.is_some() {
        return Ok(false);
    }
    free_handles(pool, "flood", FLOOD_HANDLES + draw(&**net, 1024));
    drop(call);
    sleep(net, idle_ms + WITHIN_MS).await;
    let served = all.lock().unwrap().get(index as usize).cloned();
    if served.is_some_and(|worker| !worker.closed_for_tests()) {
        return Err(format!(
            "worker {index} stayed open {idle_ms} ms after its group's last call was cut"
        ));
    }
    Ok(true)
}

async fn free_handles_past_a_table(net: &Arc<dyn Net>, pool: &WorkerPool) {
    let mut left = TABLE_HANDLES + draw(&**net, 512);
    // Bound: each turn frees at least one handle.
    while left > 0 {
        let turn = (1 + draw(&**net, HANDLES_PER_TURN_MAX)).min(left);
        free_handles(pool, "kept", turn);
        left -= turn;
        sleep(net, 1).await;
    }
}

fn run_pool_handles(seed: u64, canary: Option<&str>) -> Outcome {
    let world = world(seed, canary);
    let net = world.net();
    let (events, _seen) = mpsc::channel(EVENTS_MAX);
    listen(&world, &net, POOL_WORKERS_MAX, &events);
    let idle_ms = HANDLE_IDLE_MS + draw(&*net, 100);
    let mut options = WorkerPoolOptions::new(2);
    options.idle_close = Some(Duration::from_millis(idle_ms));
    let started = Started::new();
    let pool =
        WorkerPool::for_tests(started.start(&net, Vec::new()), options, &net).expect("a pool");
    let (check_net, all) = (net.clone(), started.workers.clone());
    let finished = world.block_on(async move {
        let cut = cut_call_frees_its_worker(&check_net, &pool, &all, idle_ms).await;
        free_handles_past_a_table(&check_net, &pool).await;
        let freed = close_and_free(&check_net, &pool, &all, "kept").await;
        let flooded = close_in_a_full_turn(&check_net, &pool, &all).await;
        pool.close();
        sleep(&check_net, SETTLE_MS).await;
        (cut, freed.and(flooded))
    });
    let count = started.count();
    let judged = finished
        .map_err(|error| error.to_string())
        .and_then(|(cut, freed)| {
            freed?;
            Ok(u32::from(cut?))
        });
    outcome(
        &world,
        seed,
        judged,
        format!("{count} workers, idle {idle_ms} ms"),
    )
}

fn judge_budget(
    count: usize,
    most_alive: usize,
    max_workers: usize,
    open: &[usize],
) -> Result<(), String> {
    if count >= POOL_WORKERS_MAX as usize {
        return Err(format!("the pool started {count} workers"));
    }
    if most_alive > max_workers {
        return Err(format!(
            "{most_alive} workers alive at once over a budget of {max_workers}"
        ));
    }
    if !open.is_empty() {
        return Err(format!(
            "workers {open:?} stayed open after the pool closed"
        ));
    }
    Ok(())
}

fn judge_pool(seed: u64, reports: &[Served], late: bool) -> Result<u32, String> {
    let mut owners = std::collections::BTreeMap::new();
    for (group, served) in reports {
        let Ok(worker) = served else { continue };
        let owner = *owners.entry(*worker).or_insert(*group);
        if owner != *group {
            return Err(format!(
                "worker {worker} served groups g{owner} and g{group}"
            ));
        }
    }
    let reports: Vec<Report> = reports
        .iter()
        .filter(|(_, served)| !late || *served != Err(ErrorCode::Timeout))
        .map(|(_, served)| served.map(|_| true))
        .collect();
    judge_reports(
        seed,
        &reports,
        &[ErrorCode::NetworkError, ErrorCode::Closed],
    )
}

fn keyed(request: Request, key: &str) -> Request {
    request.with_fields(anon_rpc::RequestFields(vec![(
        "anonOptions".into(),
        anon_rpc::Value::Map(vec![(
            "isolationKey".into(),
            anon_rpc::Value::String(key.into()),
        )]),
    )]))
}

fn replacing(started: &Started, net: &Arc<dyn Net>, routes: Vec<Route>) -> AnonRpcWorker {
    let mut options = ReplacingOptions::default();
    options.call_timeout = Some(Duration::from_millis(CALL_TIMEOUT_MS));
    options.ready_timeout = Some(Duration::from_millis(READY_TIMEOUT_MS));
    AnonRpcWorker::replacing_for_tests(started.start(net, routes), options, net.clone())
}

type Who = Result<u32, ErrorCode>;

struct Failure {
    failed: Option<usize>,
    slow: Who,
    after: Vec<Who>,
}

async fn fail_mid_call(
    net: Arc<dyn Net>,
    worker: AnonRpcWorker,
    all: Arc<Mutex<Vec<AnonRpcWorker>>>,
    fail_at_ms: u64,
) -> Failure {
    let _ = who(&worker, keyed(Request::get("http://rpc.sim/who/0"), "k0")).await;
    let (mut sender, mut slow) = mpsc::channel(1);
    let task_worker = worker.clone();
    let task = async move {
        let slow = Request::get(format!("http://rpc.sim/who/{FAILED_SLOW_MS}"));
        sender
            .send(who(&task_worker, keyed(slow, "k0")).await)
            .await
            .ok();
    };
    net.spawn(Box::pin(task)).expect("a slow call");
    sleep(&net, fail_at_ms).await;
    let failed = {
        let workers = all.lock().unwrap();
        let last = workers.last().cloned();
        last.map(|last| {
            last.fail_for_tests(anon_rpc::Error::new(ErrorCode::InternalError, "failed"));
            workers.len() - 1
        })
    };
    let slow = slow.recv().await.unwrap_or(Err(ErrorCode::Closed));
    let mut after = Vec::new();
    // Bound: at most AFTER_FAILURE_CALLS_MAX calls.
    for _ in 0..AFTER_FAILURE_CALLS_MAX {
        let served = who(&worker, keyed(Request::get("http://rpc.sim/who/0"), "k1")).await;
        let answered = served.is_ok();
        after.push(served);
        if answered {
            break;
        }
    }
    worker.close();
    sleep(&net, SETTLE_MS).await;
    Failure {
        failed,
        slow,
        after,
    }
}

fn judge_failure(seed: u64, failure: &Failure) -> Result<u32, String> {
    let Some(failed) = failure.failed else {
        return Err("no worker started before the failure".to_owned());
    };
    if let Ok(worker) = failure.slow {
        return Err(format!("worker {worker} answered after it failed"));
    }
    match failure.after.last() {
        Some(Ok(worker)) if *worker as usize > failed => Ok(1),
        Some(Ok(worker)) => Err(format!(
            "a call after the worker failed reached worker {worker}"
        )),
        _ if faulty(seed) => Ok(0),
        _ => Err(format!(
            "no call was answered after the worker failed: {:?}",
            failure.after
        )),
    }
}

fn run_failed_worker(seed: u64, canary: Option<&str>) -> Outcome {
    let world = world(seed, canary);
    let net = world.net();
    let (events, _seen) = mpsc::channel(EVENTS_MAX);
    listen(&world, &net, POOL_WORKERS_MAX, &events);
    let started = Started::new();
    let worker = replacing(&started, &net, Vec::new());
    let fail_at_ms = 1 + draw(&*net, FAIL_AT_MS_MAX);
    let failing = fail_mid_call(net.clone(), worker, started.workers.clone(), fail_at_ms);
    let judged = world
        .block_on(failing)
        .map_err(|error| error.to_string())
        .and_then(|failure| judge_failure(seed, &failure));
    let summary = format!("failed at {fail_at_ms} ms, {} workers", started.count());
    outcome(&world, seed, judged, summary)
}

fn run_abandoned(seed: u64, canary: Option<&str>) -> Outcome {
    let world = world(seed, canary);
    let net = world.net();
    let (events, _seen) = mpsc::channel(EVENTS_MAX);
    listen(&world, &net, POOL_WORKERS_MAX, &events);
    let started = Started::new();
    let worker = replacing(&started, &net, Vec::new());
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
    let count = started.count();
    let judged = finished
        .map_err(|error| error.to_string())
        .and_then(|reports| judge_abandoned(seed, &reports, count));
    let summary = format!("{clients} clients, {count} workers");
    outcome(&world, seed, judged, summary)
}

fn judge_abandoned(seed: u64, reports: &[Report], count: usize) -> Result<u32, String> {
    let failed = reports
        .iter()
        .filter(|report| matches!(report, Err(ErrorCode::NetworkError | ErrorCode::Timeout)))
        .count();
    if count > 1 + failed {
        return Err(format!(
            "{count} workers started for {failed} failed calls besides the abandoned ones"
        ));
    }
    let allowed = [
        ErrorCode::NetworkError,
        ErrorCode::Timeout,
        ErrorCode::Closed,
    ];
    judge_reports(seed, reports, &allowed)
}

async fn stalled_body(net: Arc<dyn Net>, worker: AnonRpcWorker, stall_ms: u64) -> (Report, u64) {
    let began_ms = net.now_ms();
    let url = format!("http://rpc.sim/stall/{stall_ms}");
    let report = call(&worker, Request::get(url), b"0123456789").await;
    let took_ms = net.now_ms() - began_ms;
    worker.close();
    sleep(&net, SETTLE_MS).await;
    (report, took_ms)
}

fn judge_deadline(seed: u64, report: Report, took_ms: u64) -> Result<u32, String> {
    match report {
        Ok(_) => Err(format!(
            "a body outlived the call deadline, ending after {took_ms} ms"
        )),
        Err(ErrorCode::Timeout) if took_ms <= READY_TIMEOUT_MS + CALL_TIMEOUT_MS + WITHIN_MS => {
            Ok(1)
        }
        Err(ErrorCode::Timeout) => Err(format!("a body timed out only after {took_ms} ms")),
        Err(ErrorCode::NetworkError) if faulty(seed) => Ok(0),
        Err(code) => Err(format!("a stalled body failed with {code:?}")),
    }
}

fn run_deadline(seed: u64, canary: Option<&str>) -> Outcome {
    let world = world(seed, canary);
    let net = world.net();
    let (events, _seen) = mpsc::channel(EVENTS_MAX);
    listen(&world, &net, POOL_WORKERS_MAX, &events);
    let started = Started::new();
    let worker = replacing(&started, &net, Vec::new());
    let stall_ms = CALL_TIMEOUT_MS + WITHIN_MS + draw(&*net, CALL_TIMEOUT_MS);
    let judged = world
        .block_on(stalled_body(net.clone(), worker, stall_ms))
        .map_err(|error| error.to_string())
        .and_then(|(report, took_ms)| judge_deadline(seed, report, took_ms));
    let summary = format!("stalled {stall_ms} ms");
    outcome(&world, seed, judged, summary)
}

struct Closing {
    waiting: u32,
    settled: Vec<Option<Who>>,
    later: Option<ErrorCode>,
    open: Vec<usize>,
}

async fn close_with_a_waiter(
    net: Arc<dyn Net>,
    pool: WorkerPool,
    all: Arc<Mutex<Vec<AnonRpcWorker>>>,
    (hold_ms, close_at_ms): (u64, u64),
) -> Closing {
    // Bound: WARM_GROUPS calls, one after another.
    for warm in 0..WARM_GROUPS {
        let group = pool.group(&format!("w{warm}")).expect("an open pool");
        let _ = who(&group, Request::get("http://rpc.sim/who/0")).await;
    }
    let (sender, mut received) = mpsc::channel(2);
    for (key, ms) in [("a", hold_ms), ("b", 0)] {
        let (group, mut sender) = (pool.group(key).expect("an open pool"), sender.clone());
        let task = async move {
            let served = who(&group, Request::get(format!("http://rpc.sim/who/{ms}"))).await;
            sender.send(served).await.ok();
        };
        net.spawn(Box::pin(task)).expect("a group call");
        sleep(&net, close_at_ms / 2).await;
    }
    let waiting = pool.waiting_for_tests().await;
    flood(&pool);
    pool.close();
    let mut settled = Vec::new();
    for _ in 0..2 {
        settled.push(within(&net, WITHIN_MS, received.recv()).await.flatten());
    }
    let later = pool.group("c").err().map(|error| error.code());
    sleep(&net, SETTLE_MS).await;
    let workers = all.lock().unwrap().clone();
    let open = open_workers(&net, &workers).await;
    Closing {
        waiting,
        settled,
        later,
        open,
    }
}

fn judge_closing_pool(seed: u64, closing: &Closing) -> Result<u32, String> {
    if closing.waiting != 1 {
        if faulty(seed) {
            return Ok(0);
        }
        return Err(format!("{} groups waited for a place", closing.waiting));
    }
    for settled in &closing.settled {
        match settled {
            None => return Err("a call was still pending after the pool closed".to_owned()),
            Some(Ok(worker)) => {
                return Err(format!("worker {worker} answered after the pool closed"));
            }
            Some(Err(ErrorCode::Closed)) => {}
            Some(Err(ErrorCode::NetworkError)) if faulty(seed) => {}
            Some(Err(code)) => return Err(format!("a call failed with {code:?} at close")),
        }
    }
    if closing.later != Some(ErrorCode::Closed) {
        return Err(format!("group() after close gave {:?}", closing.later));
    }
    if !closing.open.is_empty() {
        return Err(format!(
            "workers {:?} stayed open after the pool closed",
            closing.open
        ));
    }
    Ok(1)
}

fn run_closing_pool(seed: u64, canary: Option<&str>) -> Outcome {
    let world = world(seed, canary);
    let net = world.net();
    let (events, _seen) = mpsc::channel(EVENTS_MAX);
    listen(&world, &net, POOL_WORKERS_MAX, &events);
    let started = Started::new();
    let start = started.start(&net, Vec::new());
    let pool = WorkerPool::for_tests(start, WorkerPoolOptions::new(1), &net).expect("a pool");
    let close_at_ms = CLOSE_AT_MS_MAX + draw(&*net, CLOSE_AT_MS_MAX);
    let hold_ms = 2 * close_at_ms + draw(&*net, DELAY_MS_MAX);
    let closing = close_with_a_waiter(
        net.clone(),
        pool,
        started.workers.clone(),
        (hold_ms, close_at_ms),
    );
    let judged = world
        .block_on(closing)
        .map_err(|error| error.to_string())
        .and_then(|closing| judge_closing_pool(seed, &closing));
    let summary = format!("held {hold_ms} ms, closed at {close_at_ms} ms");
    outcome(&world, seed, judged, summary)
}

fn expect(got: Who, wanted: Who, what: &str) -> Result<(), String> {
    if got == wanted {
        return Ok(());
    }
    Err(format!("{what}: {got:?}, expected {wanted:?}"))
}

fn quietly<F, Fut>(canary: Option<&str>, check: F) -> Result<(), String>
where
    F: FnOnce(Arc<dyn Net>, Started) -> Fut,
    Fut: Future<Output = Result<(), String>> + 'static,
{
    let world = world(0, canary);
    let net = world.net();
    let (events, _seen) = mpsc::channel(EVENTS_MAX);
    listen(&world, &net, POOL_WORKERS_MAX, &events);
    world
        .block_on(check(net.clone(), Started::new()))
        .map_err(|error| error.to_string())?
}

fn live(ms: u64) -> Request {
    Request::get(format!("http://live.sim/who/{ms}"))
}

async fn fail_dead(worker: &AnonRpcWorker, key: Option<&str>, calls: usize) -> Result<(), String> {
    // Bound: at most `calls` calls.
    for _ in 0..calls {
        let request = Request::get(format!("http://{DEAD_HOST}/"));
        let request = match key {
            Some(key) => keyed(request, key),
            None => request,
        };
        if worker.fetch(request).await.is_ok() {
            return Err(format!("{DEAD_HOST} answered"));
        }
    }
    Ok(())
}

async fn route_health(net: Arc<dyn Net>, started: Started) -> Result<(), String> {
    let worker = replacing(&started, &net, Vec::new());
    expect(who(&worker, live(0)).await, Ok(0), "the first call")?;
    fail_dead(&worker, Some("k0"), 3).await?;
    let after_keyed = who(&worker, live(0)).await;
    expect(after_keyed, Ok(0), "failed keyed calls retired the route")?;
    let (mut sender, mut slow) = mpsc::channel(1);
    let task_worker = worker.clone();
    let task = async move {
        let served = who(&task_worker, live(HEALTH_SLOW_MS)).await;
        sender.send(served).await.ok();
    };
    net.spawn(Box::pin(task)).expect("a slow call");
    sleep(&net, HEALTH_SLOW_MS / 4).await;
    fail_dead(&worker, None, 2).await?;
    let slow = slow.recv().await.unwrap_or(Err(ErrorCode::Closed));
    expect(slow, Ok(0), "failures on another host retired the route")?;
    fail_dead(&worker, None, 2).await?;
    let replaced = who(&worker, live(0)).await;
    expect(
        replaced,
        Ok(1),
        "two failures in a row after an answer kept the route",
    )?;
    worker.close();
    Ok(())
}

fn spare_options(ready_ms: u64) -> WorkerPoolOptions {
    let mut options = WorkerPoolOptions::new(2);
    options.spare = 1;
    options.ready_timeout = Some(Duration::from_millis(ready_ms));
    options
}

async fn spares(net: Arc<dyn Net>, started: Started) -> Result<(), String> {
    let start = started.start(&net, Vec::new());
    let pool = WorkerPool::for_tests(start, spare_options(READY_TIMEOUT_MS), &net)
        .map_err(|error| error.to_string())?;
    let group = pool.group("a").map_err(|error| error.to_string())?;
    sleep(&net, WITHIN_MS).await;
    if started.count() != 1 {
        return Err(format!("{} workers started for one spare", started.count()));
    }
    let served = who(&group, Request::get("http://rpc.sim/who/0")).await;
    expect(served, Ok(0), "the group did not take the spare")?;
    sleep(&net, WITHIN_MS).await;
    if started.count() != 2 {
        return Err(format!(
            "{} workers after a group took the spare",
            started.count()
        ));
    }
    pool.close();
    Ok(())
}

async fn failed_spares(net: Arc<dyn Net>, started: Started) -> Result<(), String> {
    let start = started.start(&net, vec![Route::Stuck; POOL_WORKERS_MAX as usize]);
    let pool = WorkerPool::for_tests(start, spare_options(SPARE_READY_MS), &net)
        .map_err(|error| error.to_string())?;
    let _group = pool.group("a").map_err(|error| error.to_string())?;
    sleep(&net, 10 * SPARE_READY_MS).await;
    if started.count() != 1 {
        return Err(format!(
            "a failed spare was started again: {} workers",
            started.count()
        ));
    }
    if !started.all().iter().all(AnonRpcWorker::closed_for_tests) {
        return Err("the failed spare stayed open".to_owned());
    }
    pool.close();
    Ok(())
}

async fn idling(net: Arc<dyn Net>, started: Started) -> Result<(), String> {
    let mut options = WorkerPoolOptions::new(1);
    options.idle_close = Some(Duration::from_millis(IDLE_CLOSE_MS));
    let pool = WorkerPool::for_tests(started.start(&net, Vec::new()), options, &net)
        .map_err(|error| error.to_string())?;
    let group = pool.group("a").map_err(|error| error.to_string())?;
    expect(
        who(&group, Request::get("http://rpc.sim/who/0")).await,
        Ok(0),
        "the first call",
    )?;
    sleep(&net, IDLE_CLOSE_MS + WITHIN_MS).await;
    if !started.all().iter().all(AnonRpcWorker::closed_for_tests) {
        return Err("the idle worker stayed open past idle_close".to_owned());
    }
    expect(
        who(&group, Request::get("http://rpc.sim/who/0")).await,
        Ok(1),
        "the call after idling",
    )?;
    pool.close();
    Ok(())
}

async fn group_timeouts(net: Arc<dyn Net>, started: Started) -> Result<(), String> {
    let mut options = WorkerPoolOptions::new(1);
    options.call_timeout = Some(Duration::from_millis(CALL_TIMEOUT_MS));
    let pool = WorkerPool::for_tests(started.start(&net, Vec::new()), options, &net)
        .map_err(|error| error.to_string())?;
    let mut patient = GroupOptions::default();
    patient.call_timeout = Some(Duration::from_millis(4 * CALL_TIMEOUT_MS));
    let download = pool
        .group_with("download", patient)
        .map_err(|error| error.to_string())?;
    let read = pool.group("read").map_err(|error| error.to_string())?;
    let (mut sender, mut waited) = mpsc::channel(1);
    let task_net = net.clone();
    let waiting = async move {
        sleep(&task_net, WITHIN_MS).await;
        sender.send(who(&read, live(0)).await).await.ok();
        sender
            .send(who(&read, live(2 * CALL_TIMEOUT_MS)).await)
            .await
            .ok();
    };
    net.spawn(Box::pin(waiting)).expect("a waiting call");
    expect(
        who(&download, live(2 * CALL_TIMEOUT_MS)).await,
        Ok(0),
        "a drained group with its own call timeout",
    )?;
    let after = waited.recv().await.unwrap_or(Err(ErrorCode::Closed));
    expect(after, Ok(1), "the group that waited for the download")?;
    let slow = waited.recv().await.unwrap_or(Err(ErrorCode::Closed));
    expect(
        slow,
        Err(ErrorCode::Timeout),
        "a group with the pool's call timeout",
    )?;
    pool.close();
    Ok(())
}

async fn turnover(net: Arc<dyn Net>, started: Started) -> Result<(), String> {
    let pool = WorkerPool::for_tests(
        started.start(&net, Vec::new()),
        WorkerPoolOptions::new(2),
        &net,
    )
    .map_err(|error| error.to_string())?;
    let group = |key: &str| pool.group(key).expect("an open pool");
    let (oldest, newest, waiting) = (group("a"), group("c"), group("b"));
    let call = || Request::get("http://rpc.sim/who/0");
    expect(who(&oldest, call()).await, Ok(0), "the oldest group")?;
    sleep(&net, WITHIN_MS / 10).await;
    expect(who(&newest, call()).await, Ok(1), "the newest group")?;
    sleep(&net, WITHIN_MS / 10).await;
    expect(who(&waiting, call()).await, Ok(2), "the waiting group")?;
    let closed: Vec<bool> = started
        .all()
        .iter()
        .map(AnonRpcWorker::closed_for_tests)
        .collect();
    if closed != [true, false, false] {
        return Err(format!(
            "turnover closed {closed:?}, not the least recently used group's worker"
        ));
    }
    expect(
        who(&newest, call()).await,
        Ok(1),
        "the newest group after turnover",
    )?;
    pool.close();
    Ok(())
}

fn refuses_bad_options(canary: Option<&str>) -> Result<(), String> {
    let world = world(0, canary);
    let net = world.net();
    let started = Started::new();
    for (max_workers, spare) in [(0, 0), (POOL_LIMIT + 1, 0), (2, 3), (1, 1)] {
        let mut options = WorkerPoolOptions::new(max_workers);
        options.spare = spare;
        let made = WorkerPool::for_tests(started.start(&net, Vec::new()), options, &net);
        let wanted = max_workers == 0 || max_workers > POOL_LIMIT || spare > max_workers;
        let refused = made.err().map(|error| error.code());
        if refused != wanted.then_some(ErrorCode::Unsupported) {
            return Err(format!(
                "the pool with max_workers {max_workers} and spare {spare} gave {refused:?}"
            ));
        }
    }
    Ok(())
}

fn quiet_check(
    name: &str,
    check: fn(Option<&str>) -> Result<(), String>,
    canaries: &[(&str, &str)],
) {
    check(None).unwrap_or_else(|reason| panic!("{name}: {reason}"));
    for (canary, reason) in canaries {
        let got = check(Some(canary)).err();
        println!("{name}: canary {canary}: {got:?}");
        assert!(
            got.as_deref().is_some_and(|got| got.contains(reason)),
            "{name}: canary {canary} was not caught by the check for \"{reason}\": {got:?}"
        );
    }
}

struct Rejected {
    waiting: Vec<Who>,
    after: Vec<Who>,
}

async fn rejected_start(net: Arc<dyn Net>, worker: AnonRpcWorker) -> Rejected {
    let (sender, mut received) = mpsc::channel(4);
    // Bound: REJECTED_CALLS calls.
    for _ in 0..REJECTED_CALLS {
        let (worker, mut sender) = (worker.clone(), sender.clone());
        let task = async move {
            let served = who(&worker, Request::get("http://rpc.sim/who/0")).await;
            sender.send(served).await.ok();
        };
        net.spawn(Box::pin(task)).expect("a waiting call");
    }
    drop(sender);
    let mut waiting = Vec::new();
    while let Some(served) = received.recv().await {
        waiting.push(served);
    }
    let mut after = Vec::new();
    // Bound: AFTER_FAILURE_CALLS_MAX calls, each under its own key so each opens a connection.
    for key in 0..AFTER_FAILURE_CALLS_MAX {
        let request = keyed(Request::get("http://rpc.sim/who/0"), &format!("k{key}"));
        after.push(who(&worker, request).await);
    }
    worker.close();
    sleep(&net, SETTLE_MS).await;
    Rejected { waiting, after }
}

fn judge_rejected(seed: u64, rejected: &Rejected, most_alive: usize) -> Result<u32, String> {
    let refused = rejected
        .waiting
        .iter()
        .filter(|got| **got == Err(REFUSED_CODE))
        .count();
    let wrong = rejected.waiting.iter().any(|got| match got {
        Ok(worker) => *worker == 0,
        Err(code) => *code != REFUSED_CODE && !faulty(seed),
    });
    if refused == 0 || wrong {
        return Err(format!(
            "calls waiting for a rejected worker got {:?}",
            rejected.waiting
        ));
    }
    if most_alive > 1 {
        return Err(format!("{most_alive} workers alive at once"));
    }
    if rejected.after.contains(&Ok(0)) {
        return Err("a call reached the rejected worker".to_owned());
    }
    let answered = rejected
        .after
        .iter()
        .filter(|served| served.is_ok())
        .count();
    if answered == 0 && !faulty(seed) {
        return Err(format!(
            "no call was answered after the rejection: {:?}",
            rejected.after
        ));
    }
    Ok(u32::try_from(answered).expect("few calls"))
}

fn run_rejected(seed: u64, canary: Option<&str>, pooled: bool) -> Outcome {
    let world = world(seed, canary);
    let net = world.net();
    let (events, _seen) = mpsc::channel(EVENTS_MAX);
    listen(&world, &net, POOL_WORKERS_MAX, &events);
    let started = Started::new();
    let routes = vec![Route::Refused];
    let mut pool = None;
    let worker = if pooled {
        let mut options = WorkerPoolOptions::new(1);
        options.ready_timeout = Some(Duration::from_millis(READY_TIMEOUT_MS));
        let made = WorkerPool::for_tests(started.start(&net, routes), options, &net);
        let made = made.expect("a pool");
        let group = made
            .group(&format!("g{}", draw(&*net, 4)))
            .expect("a group");
        pool = Some(made);
        group
    } else {
        replacing(&started, &net, routes)
    };
    let judged = world
        .block_on(rejected_start(net.clone(), worker))
        .map_err(|error| error.to_string())
        .and_then(|rejected| judge_rejected(seed, &rejected, started.most_alive()));
    drop(pool);
    let summary = format!("{} workers", started.count());
    outcome(&world, seed, judged, summary)
}

fn run_rejected_replacing(seed: u64, canary: Option<&str>) -> Outcome {
    run_rejected(seed, canary, false)
}

fn run_rejected_pool(seed: u64, canary: Option<&str>) -> Outcome {
    run_rejected(seed, canary, true)
}

async fn timed(net: Arc<dyn Net>, worker: AnonRpcWorker, url: String) -> (Who, u64) {
    let served = who(&worker, Request::get(url)).await;
    (served, net.now_ms())
}

fn spawn_timed(
    net: &Arc<dyn Net>,
    worker: &AnonRpcWorker,
    url: &str,
) -> mpsc::Receiver<(Who, u64)> {
    let (mut sender, received) = mpsc::channel(1);
    let task = timed(net.clone(), worker.clone(), url.to_owned());
    let task = async move {
        sender.send(task.await).await.ok();
    };
    net.spawn(Box::pin(task)).expect("a timed call");
    received
}

async fn settled_within(
    net: &Arc<dyn Net>,
    ms: u64,
    received: &mut mpsc::Receiver<(Who, u64)>,
) -> Option<(Who, u64)> {
    within(net, ms, received.recv()).await.flatten()
}

fn pool_with(
    net: &Arc<dyn Net>,
    started: &Started,
    options: WorkerPoolOptions,
) -> Result<WorkerPool, String> {
    WorkerPool::for_tests(started.start(net, Vec::new()), options, net)
        .map_err(|error| error.to_string())
}

async fn drained_waits_for_calls(net: Arc<dyn Net>, started: Started) -> Result<(), String> {
    let pool = pool_with(&net, &started, WorkerPoolOptions::new(1))?;
    let (held, late) = (
        pool.group("a").expect("a group"),
        pool.group("b").expect("a group"),
    );
    let mut holding = spawn_timed(&net, &held, &format!("http://rpc.sim/who/{HOLD_MS}"));
    sleep(&net, LATE_MS).await;
    let mut waiting = spawn_timed(&net, &late, "http://rpc.sim/who/0");
    let held = settled_within(&net, SETTLE_MS, &mut holding).await;
    let late = settled_within(&net, SETTLE_MS, &mut waiting).await;
    let (Some((held, _)), Some((late, late_ms))) = (held, late) else {
        return Err("a call never settled".to_owned());
    };
    expect(held, Ok(0), "the drained worker's call")?;
    expect(late, Ok(1), "the waiting group")?;
    if late_ms < HOLD_MS {
        return Err(format!(
            "the waiting group was served at {late_ms} ms, before the drained call ended"
        ));
    }
    pool.close();
    Ok(())
}

async fn drained_closes_at_call_timeout(net: Arc<dyn Net>, started: Started) -> Result<(), String> {
    let mut options = WorkerPoolOptions::new(1);
    options.call_timeout = Some(Duration::from_millis(CALL_TIMEOUT_MS));
    let pool = pool_with(&net, &started, options)?;
    let (held, late) = (
        pool.group("a").expect("a group"),
        pool.group("b").expect("a group"),
    );
    let body = held
        .fetch(Request::get(format!("http://rpc.sim/stall/{SETTLE_MS}")))
        .await
        .map_err(|error| error.to_string())?;
    let drained_ms = net.now_ms() + LATE_MS;
    sleep(&net, LATE_MS).await;
    let mut waiting = spawn_timed(&net, &late, "http://rpc.sim/who/0");
    let late = settled_within(&net, CALL_TIMEOUT_MS + WITHIN_MS, &mut waiting).await;
    drop(body);
    let Some((late, late_ms)) = late else {
        return Err("the drained worker outlived call_timeout with a body open".to_owned());
    };
    expect(late, Ok(1), "the waiting group")?;
    if late_ms < drained_ms + CALL_TIMEOUT_MS - WITHIN_MS {
        return Err(format!(
            "the drained worker closed {} ms after draining, with a body open",
            late_ms - drained_ms
        ));
    }
    pool.close();
    Ok(())
}

async fn waiting_groups_in_order(net: Arc<dyn Net>, started: Started) -> Result<(), String> {
    let pool = pool_with(&net, &started, WorkerPoolOptions::new(1))?;
    let group = |key: &str| pool.group(key).expect("an open pool");
    let _holding = spawn_timed(&net, &group("a"), &format!("http://rpc.sim/who/{HOLD_MS}"));
    sleep(&net, LATE_MS).await;
    let mut first = spawn_timed(&net, &group("b"), "http://rpc.sim/who/0");
    sleep(&net, LATE_MS / 10).await;
    let mut second = spawn_timed(&net, &group("c"), "http://rpc.sim/who/0");
    let first = settled_within(&net, SETTLE_MS, &mut first)
        .await
        .map(|(who, _)| who);
    let second = settled_within(&net, SETTLE_MS, &mut second)
        .await
        .map(|(who, _)| who);
    if (first, second) != (Some(Ok(1)), Some(Ok(2))) {
        return Err(format!(
            "waiting groups were served out of order: {first:?}, then {second:?}"
        ));
    }
    pool.close();
    Ok(())
}

async fn an_abort_ends_one_wait(net: Arc<dyn Net>, started: Started) -> Result<(), String> {
    let pool = pool_with(&net, &started, WorkerPoolOptions::new(1))?;
    let group = |key: &str| pool.group(key).expect("an open pool");
    let _holding = spawn_timed(&net, &group("a"), &format!("http://rpc.sim/who/{HOLD_MS}"));
    sleep(&net, LATE_MS).await;
    let (shared, alone) = (group("b"), group("c"));
    let mut kept = spawn_timed(&net, &shared, "http://rpc.sim/who/0");
    let call = |worker| Box::pin(who(worker, Request::get("http://rpc.sim/who/0")));
    let (mut beside, mut only) = (call(&shared), call(&alone));
    let polled = within(&net, LATE_MS / 10, async {
        poll_fn(|cx| {
            if beside.as_mut().poll(cx).is_ready() || only.as_mut().poll(cx).is_ready() {
                return Poll::Ready(());
            }
            Poll::Pending
        })
        .await;
    })
    .await;
    if polled.is_some() {
        return Err("a call was served while every place was held".to_owned());
    }
    drop((beside, only));
    let mut later = spawn_timed(&net, &group("d"), "http://rpc.sim/who/0");
    for (what, received) in [
        ("beside an aborted one", &mut kept),
        ("after the aborts", &mut later),
    ] {
        match settled_within(&net, 2 * HOLD_MS + SETTLE_MS, received).await {
            Some((Ok(_), _)) => {}
            other => return Err(format!("the call waiting {what} ended {other:?}")),
        }
    }
    pool.close();
    Ok(())
}

async fn freed_place_before_spare(net: Arc<dyn Net>, started: Started) -> Result<(), String> {
    let pool = pool_with(&net, &started, spare_options(READY_TIMEOUT_MS))?;
    let group = |key: &str| pool.group(key).expect("an open pool");
    let call = || Request::get("http://rpc.sim/who/0");
    expect(who(&group("a"), call()).await, Ok(0), "the first group")?;
    expect(who(&group("b"), call()).await, Ok(1), "the second group")?;
    let mut waiting = spawn_timed(&net, &group("c"), "http://rpc.sim/who/0");
    let Some((served, _)) = settled_within(&net, SETTLE_MS, &mut waiting).await else {
        return Err("the waiting group was not served when a place freed".to_owned());
    };
    if served != Ok(2) {
        return Err(format!(
            "the waiting group was not served when a place freed: {served:?}"
        ));
    }
    pool.close();
    Ok(())
}

async fn wait_counts_toward_ready_timeout(
    net: Arc<dyn Net>,
    started: Started,
) -> Result<(), String> {
    let mut options = WorkerPoolOptions::new(1);
    options.ready_timeout = Some(Duration::from_millis(READY_TIMEOUT_MS));
    let pool = pool_with(&net, &started, options)?;
    let _holding = spawn_timed(
        &net,
        &pool.group("a").expect("a group"),
        &format!("http://rpc.sim/who/{}", 3 * READY_TIMEOUT_MS),
    );
    sleep(&net, LATE_MS).await;
    let asked_ms = net.now_ms();
    let mut waiting = spawn_timed(
        &net,
        &pool.group("b").expect("a group"),
        "http://rpc.sim/who/0",
    );
    let settled = settled_within(&net, SETTLE_MS, &mut waiting).await;
    match settled {
        Some((Err(ErrorCode::Timeout), at_ms))
            if at_ms <= asked_ms + READY_TIMEOUT_MS + WITHIN_MS => {}
        other => {
            return Err(format!(
                "the wait for a place outlived ready_timeout: {other:?}"
            ));
        }
    }
    pool.close();
    Ok(())
}

async fn a_read_body_does_not_hold_off_idling(
    net: Arc<dyn Net>,
    started: Started,
) -> Result<(), String> {
    let mut options = WorkerPoolOptions::new(1);
    options.idle_close = Some(Duration::from_millis(IDLE_CLOSE_MS));
    let pool = pool_with(&net, &started, options)?;
    let group = pool.group("a").expect("a group");
    let url = format!("http://rpc.sim/stall/{SETTLE_MS}");
    let response = group
        .fetch(Request::get(url))
        .await
        .map_err(|error| error.to_string())?;
    sleep(&net, IDLE_CLOSE_MS + WITHIN_MS).await;
    let closed = started.all().iter().all(AnonRpcWorker::closed_for_tests);
    drop(response);
    if !closed {
        return Err("a body being read kept the worker from idling out".to_owned());
    }
    pool.close();
    Ok(())
}

async fn timeouts_with_an_answer_between(
    net: Arc<dyn Net>,
    started: Started,
) -> Result<(), String> {
    let worker = replacing(&started, &net, Vec::new());
    let other = |ms: u64| format!("http://other.sim/who/{ms}");
    expect(who(&worker, live(0)).await, Ok(0), "the first call")?;
    let slow = format!("http://live.sim/who/{}", 4 * CALL_TIMEOUT_MS);
    let mut timing = vec![
        spawn_timed(&net, &worker, &slow),
        spawn_timed(&net, &worker, &slow),
    ];
    let mut answered = spawn_timed(&net, &worker, &other(LATE_MS));
    sleep(&net, 3 * LATE_MS).await;
    let mut waiting = spawn_timed(&net, &worker, &other(CALL_TIMEOUT_MS - LATE_MS));
    for timing in &mut timing {
        let got = settled_within(&net, SETTLE_MS, timing)
            .await
            .map(|(who, _)| who);
        if got != Some(Err(ErrorCode::Timeout)) {
            return Err(format!("a call past its deadline gave {got:?}"));
        }
    }
    let answered = settled_within(&net, SETTLE_MS, &mut answered)
        .await
        .map(|(who, _)| who);
    let waiting = settled_within(&net, SETTLE_MS, &mut waiting)
        .await
        .map(|(who, _)| who);
    if (answered, waiting) != (Some(Ok(0)), Some(Ok(0))) {
        return Err(format!(
            "timeouts retired a route that answered during their deadline: {answered:?}, {waiting:?}"
        ));
    }
    expect(
        who(&worker, live(0)).await,
        Ok(0),
        "the call after the timeouts",
    )?;
    worker.close();
    Ok(())
}

fn run_set(scenario: Scenario, canary: Option<&str>) -> Vec<(u64, Outcome)> {
    run_seeds(SEEDS, scenario, canary)
}

fn run_seeds(seeds: &[u64], scenario: Scenario, canary: Option<&str>) -> Vec<(u64, Outcome)> {
    seeds
        .iter()
        .map(|&seed| (seed, scenario(seed, canary)))
        .collect()
}

fn late_pool_seeds_hold() {
    let first = run_seeds(LATE_POOL_SEEDS, run_pool, None);
    let again = run_seeds(LATE_POOL_SEEDS, run_pool, None);
    assert_eq!(first, again, "late pool: a seed replayed differently");
    for (seed, outcome) in &first {
        println!(
            "  late pool seed {seed}: {:?}, {}",
            outcome.verdict, outcome.summary
        );
        if let Verdict::Fail(reason) = &outcome.verdict {
            panic!("late pool seed {seed}: {reason}");
        }
    }
    assert!(
        first
            .iter()
            .any(|(_, outcome)| outcome.verdict == Verdict::Pass),
        "no late pool seed passed"
    );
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ask {
    Open,
    Coding(&'static str),
    Range,
    Head,
}

#[derive(Clone, Copy, Debug)]
struct GzipCall {
    shape: GzipShape,
    seed: u64,
    ask: Ask,
    key: u64,
}

struct Gzipped {
    body: Vec<u8>,
    seen: Option<Vec<u8>>,
    coded: bool,
    sized: bool,
}

fn plan_gzip(net: &dyn Net) -> GzipCall {
    let ask = match draw(net, 9) {
        0 => Ask::Coding("gzip"),
        1 => Ask::Coding("identity"),
        2 => Ask::Range,
        3 => Ask::Head,
        _ => Ask::Open,
    };
    let shapes = if ask == Ask::Open { 5 } else { 2 };
    let shape = GzipShape::ALL[usize::try_from(draw(net, shapes)).expect("small")];
    GzipCall {
        shape,
        seed: draw(net, u64::MAX),
        ask,
        key: draw(net, GZIP_KEYS),
    }
}

async fn gzip_call(worker: &AnonRpcWorker, call: GzipCall) -> Result<Gzipped, anon_rpc::Error> {
    let shape = GzipShape::ALL
        .iter()
        .position(|shape| *shape == call.shape)
        .expect("a shape");
    let url = format!("http://rpc.sim/gz/{shape}/{}", call.seed);
    let request = match call.ask {
        Ask::Open => Request::get(url),
        Ask::Head => Request::new(anon_rpc::Method::HEAD, url),
        Ask::Coding(coding) => Request::get(url).header("Accept-Encoding", coding)?,
        Ask::Range => Request::get(url).header("Range", "bytes=0-")?,
    };
    let request = request.with_fields(anon_rpc::RequestFields(vec![(
        "anonOptions".into(),
        anon_rpc::Value::Map(vec![(
            "isolationKey".into(),
            anon_rpc::Value::String(format!("g{}", call.key)),
        )]),
    )]));
    let response = worker.fetch(request).await?;
    let headers = response.headers();
    let seen = headers.get("x-seen-accept-encoding").map(<[u8]>::to_vec);
    let (coded, sized) = (
        headers.contains("content-encoding"),
        headers.contains("content-length"),
    );
    let body = response.into_body().bytes().await?;
    Ok(Gzipped {
        body,
        seen,
        coded,
        sized,
    })
}

fn judge_failed_gzip(call: GzipCall, code: ErrorCode) -> Result<(), String> {
    let expected = match call.shape {
        GzipShape::Truncated | GzipShape::Corrupt => ErrorCode::ProtocolError,
        GzipShape::Bomb => ErrorCode::TooLarge,
        GzipShape::Whole | GzipShape::Members => {
            return Err(format!("a gzip call failed with {code:?}: {call:?}"));
        }
    };
    if call.ask != Ask::Open || code != expected {
        return Err(format!("a gzip call failed with {code:?}: {call:?}"));
    }
    Ok(())
}

fn judge_gzip(call: GzipCall, got: &Gzipped) -> Result<(), String> {
    let encoded = gzip_peer(call.shape, call.seed);
    let (seen, body, coded) = match call.ask {
        Ask::Open => (Some("gzip"), &encoded.payload[..], false),
        Ask::Coding("gzip") => (Some("gzip"), &encoded.wire[..], true),
        Ask::Coding(coding) => (Some(coding), &encoded.payload[..], false),
        Ask::Range => (None, &encoded.payload[..], false),
        Ask::Head => (Some("gzip"), &[][..], true),
    };
    match call.shape {
        GzipShape::Truncated if call.ask == Ask::Open => {
            return Err(format!("a truncated gzip body ended clean: {call:?}"));
        }
        GzipShape::Bomb if call.ask == Ask::Open => {
            return Err(format!("a gzip bomb decoded: {call:?}"));
        }
        _ => {}
    }
    if got.seen.as_deref() != seen.map(str::as_bytes) {
        return Err(format!(
            "Accept-Encoding went out over the caller's: {call:?} sent {:?}",
            got.seen.as_deref().map(String::from_utf8_lossy)
        ));
    }
    if call.ask == Ask::Open && (got.coded || got.sized) {
        return Err(format!(
            "a decoded gzip response kept its length or coding: {call:?}"
        ));
    }
    if got.body != body || got.coded != coded {
        return Err(format!("a gzip body came back changed: {call:?}"));
    }
    Ok(())
}

fn judge_gzip_calls(
    seed: u64,
    results: &[(GzipCall, Result<Gzipped, ErrorCode>)],
) -> Result<u32, String> {
    let mut answered = 0;
    for (call, result) in results {
        match result {
            Ok(got) => {
                judge_gzip(*call, got)?;
                answered += 1;
            }
            Err(ErrorCode::NetworkError) if faulty(seed) => {}
            Err(code) => {
                judge_failed_gzip(*call, *code)?;
                answered += 1;
            }
        }
    }
    Ok(answered)
}

fn run_encoded(seed: u64, canary: Option<&str>) -> Outcome {
    let world = world(seed, canary);
    let net = world.net();
    let (events, _arrivals) = mpsc::channel(EVENTS_MAX);
    listen(&world, &net, 1, &events);
    let worker = sim_worker(&net, 0, Route::Ok);
    let count = 1 + draw(&*net, GZIP_CALLS_MAX);
    let calls: Vec<GzipCall> = (0..count).map(|_| plan_gzip(&*net)).collect();
    let settle = net.clone();
    let finished = world.block_on(async move {
        let mut results = Vec::new();
        for call in calls {
            let result = gzip_call(&worker, call).await.map_err(|error| error.code());
            results.push((call, result));
        }
        worker.close();
        sleep(&settle, SETTLE_MS).await;
        results
    });
    let summary = finished.as_ref().map_or_else(
        |_| String::new(),
        |results| {
            let shapes: Vec<String> = results
                .iter()
                .map(|(call, result)| format!("{:?}/{:?}:{}", call.shape, call.ask, result.is_ok()))
                .collect();
            shapes.join(" ")
        },
    );
    let judged = finished
        .map_err(|error| error.to_string())
        .and_then(|results| judge_gzip_calls(seed, &results));
    outcome(
        &world,
        seed,
        judged,
        format!("{count} gzip calls: {summary}"),
    )
}

const HOST_CALLS_MAX: u64 = 8;
const HOST_CLOSE_AT_MS_MAX: u64 = 400;
const PLANTED_PANIC: &str = "a host call panics on the worker's loop";

#[derive(Clone, Copy, PartialEq, Eq)]
enum HostEnd {
    Answers,
    PanicsBeforeFetch,
    PanicsMidBody,
}

fn plan_host_end(net: &dyn Net) -> HostEnd {
    match draw(net, 3) {
        0 => HostEnd::PanicsBeforeFetch,
        1 => HostEnd::PanicsMidBody,
        _ => HostEnd::Answers,
    }
}

fn quiet_planted_panics() {
    static QUIET: std::sync::Once = std::sync::Once::new();
    QUIET.call_once(|| {
        let shown = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            let payload = info.payload();
            let text = payload
                .downcast_ref::<String>()
                .map(String::as_str)
                .or_else(|| payload.downcast_ref::<&str>().copied());
            if text != Some(PLANTED_PANIC) {
                shown(info);
            }
        }));
    });
}

async fn host_call(
    worker: AnonRpcWorker,
    plan: Planned,
    end: HostEnd,
    mut reports: mpsc::Sender<Report>,
) {
    assert!(end != HostEnd::PanicsBeforeFetch, "{PLANTED_PANIC}");
    let report = match worker.fetch(plan.request).await {
        Ok(response) if end == HostEnd::PanicsMidBody => {
            let mut body = response.into_body();
            let _ = poll_fn(|cx| Pin::new(&mut body).poll_next(cx)).await;
            panic!("{PLANTED_PANIC}")
        }
        Ok(response) => match response.into_body().bytes().await {
            Ok(body) => Ok(body == plan.expected),
            Err(error) => Err(error.code()),
        },
        Err(error) => Err(error.code()),
    };
    reports.send(report).await.ok();
}

fn judge_host(
    seed: u64,
    reports: &[Report],
    last: Option<Report>,
    closed: bool,
) -> Result<u32, String> {
    let mut allowed = vec![ErrorCode::NetworkError];
    if closed {
        allowed.push(ErrorCode::Closed);
    }
    let answered = judge_reports(seed, reports, &allowed)?;
    match last {
        Some(Ok(true)) | None => Ok(answered + 1),
        Some(Err(ErrorCode::NetworkError)) if faulty(seed) => Ok(answered),
        Some(other) => Err(format!(
            "the worker outlived its panicking calls: {other:?}"
        )),
    }
}

fn run_host(seed: u64, canary: Option<&str>) -> Outcome {
    quiet_planted_panics();
    let world = world(seed, canary);
    let net = world.net();
    let (events, _seen) = mpsc::channel(EVENTS_MAX);
    listen(&world, &net, 1, &events);
    let worker = sim_worker(&net, 0, Route::Ok);
    let host = worker.host_loop().expect("a worker names its loop");
    if !host.runs_on(&net) {
        return outcome(
            &world,
            seed,
            Err("the worker named another loop".to_owned()),
            String::new(),
        );
    }
    let calls = 1 + draw(&*net, HOST_CALLS_MAX);
    let close_at_ms = (draw(&*net, 2) == 0).then(|| draw(&*net, HOST_CLOSE_AT_MS_MAX));
    let (reports, mut received) = mpsc::channel(REPORTS_MAX);
    for _ in 0..calls {
        let task = host_call(
            worker.clone(),
            plan_call(&*net),
            plan_host_end(&*net),
            reports.clone(),
        );
        host.spawn(Box::pin(task)).expect("a host call");
    }
    drop(reports);
    let settle = net.clone();
    let finished = world.block_on(async move {
        if let Some(at_ms) = close_at_ms {
            sleep(&settle, at_ms).await;
            worker.close();
        }
        let mut all = Vec::new();
        while let Some(report) = received.recv().await {
            all.push(report);
        }
        let plan = plan_call(&*settle);
        let last = match close_at_ms {
            Some(_) => None,
            None => Some(call(&worker, plan.request, &plan.expected).await),
        };
        worker.close();
        sleep(&settle, SETTLE_MS).await;
        (all, last)
    });
    let judged = finished
        .map_err(|error| error.to_string())
        .and_then(|(reports, last)| judge_host(seed, &reports, last, close_at_ms.is_some()));
    let summary = format!("{calls} host calls, closed at {close_at_ms:?} ms");
    outcome(&world, seed, judged, summary)
}

const WAVES_MAX: u64 = 3;
const WAVE_CALLS_MAX: u64 = 600;
const WAVE_GAP_MS_MAX: u64 = 200;
const WAVE_HOLD_MS_MAX: u64 = 300;
const WAVE_RESULTS_MAX: u32 = 2048;
const WAVE_FETCH_ONE_IN: u64 = 8;

const _: () = assert!(WAVES_MAX * WAVE_CALLS_MAX <= WAVE_RESULTS_MAX as u64);

struct Live(Arc<AtomicUsize>);

impl Live {
    fn hold(count: &Arc<AtomicUsize>) -> Live {
        count.fetch_add(1, Ordering::Relaxed);
        Live(count.clone())
    }
}

impl Drop for Live {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::Relaxed);
    }
}

#[derive(Default)]
struct Waves {
    calls: u32,
    started: u32,
    noticed: u32,
    refused: Vec<(ErrorCode, usize)>,
}

fn wave_worker(net: &Arc<dyn Net>) -> (AnonRpcWorker, &'static [ErrorCode]) {
    if draw(&**net, 2) == 0 {
        return (sim_worker(net, 0, Route::Ok), &[ErrorCode::NetworkError]);
    }
    let joined = net.clone();
    let start = move || sim_worker(&joined, 0, Route::Ok);
    let worker =
        AnonRpcWorker::replacing_for_tests(start, ReplacingOptions::default(), net.clone());
    (worker, &[ErrorCode::NetworkError, ErrorCode::Closed])
}

fn host_wave(
    net: &Arc<dyn Net>,
    host: &HostLoop,
    worker: &AnonRpcWorker,
    live: &Arc<AtomicUsize>,
    results: &mpsc::Sender<Report>,
    waves: &mut Waves,
) {
    let calls = 1 + draw(&**net, WAVE_CALLS_MAX);
    // Bound: at most WAVE_CALLS_MAX calls a wave.
    for _ in 0..calls {
        waves.calls += 1;
        let (done, finished) = channel::oneshot::channel::<()>();
        let (task_net, task_worker, mut task_results) =
            (net.clone(), worker.clone(), results.clone());
        let hold_ms = draw(&**net, WAVE_HOLD_MS_MAX);
        let plan = (draw(&**net, WAVE_FETCH_ONE_IN) == 0).then(|| plan_call(&**net));
        let held = Live::hold(live);
        let operation = async move {
            let _held = held;
            let answer = match plan {
                Some(plan) => call(&task_worker, plan.request, &plan.expected).await,
                None => task_worker
                    .ready()
                    .await
                    .map(|()| true)
                    .map_err(|error| error.code()),
            };
            sleep(&task_net, hold_ms).await;
            let _ = done.send(());
            task_results.send(answer).await.ok();
        };
        if let Err(error) = host.spawn(Box::pin(operation)) {
            waves
                .refused
                .push((error.code(), live.load(Ordering::Relaxed)));
            continue;
        }
        waves.started += 1;
        let held = Live::hold(live);
        let notice = async move {
            let _held = held;
            let _ = finished.await;
        };
        if host.spawn(Box::pin(notice)).is_ok() {
            waves.noticed += 1;
        }
    }
}

fn judge_waves(
    seed: u64,
    waves: &Waves,
    results: &[Report],
    allowed: &[ErrorCode],
) -> Result<u32, String> {
    let bound = usize::try_from(HOST_TASKS_MAX).unwrap_or(usize::MAX);
    for (code, live) in &waves.refused {
        if *code != ErrorCode::QueueFull {
            return Err(format!("a refused host call ended with {code:?}"));
        }
        if *live < bound {
            return Err(format!(
                "the loop refused a host call with {live} host tasks live"
            ));
        }
    }
    let started = usize::try_from(waves.started).unwrap_or(usize::MAX);
    if results.len() != started {
        return Err(format!(
            "a refused host call was reported as started: {} results for {started} calls",
            results.len()
        ));
    }
    judge_reports(seed, results, allowed)
}

fn run_wave(seed: u64, canary: Option<&str>) -> Outcome {
    let world = world(seed, canary);
    let net = world.net();
    let (events, _seen) = mpsc::channel(EVENTS_MAX);
    listen(&world, &net, 1, &events);
    let (worker, allowed) = wave_worker(&net);
    let count = 1 + draw(&*net, WAVES_MAX);
    let live = Arc::new(AtomicUsize::new(0));
    let (results, mut received) = mpsc::channel(WAVE_RESULTS_MAX);
    let host = worker.host_loop().expect("a worker names its loop");
    let (driver_net, driver_worker) = (net.clone(), worker.clone());
    let finished = world.block_on(async move {
        let mut waves = Waves::default();
        // Bound: at most WAVES_MAX waves.
        for _ in 0..count {
            sleep(&driver_net, draw(&*driver_net, WAVE_GAP_MS_MAX)).await;
            host_wave(
                &driver_net,
                &host,
                &driver_worker,
                &live,
                &results,
                &mut waves,
            );
        }
        drop(results);
        let mut all = Vec::new();
        while let Some(result) = received.recv().await {
            all.push(result);
        }
        driver_worker.close();
        sleep(&driver_net, SETTLE_MS).await;
        (waves, all)
    });
    let mut summary = String::new();
    let judged = finished
        .map_err(|error| error.to_string())
        .and_then(|(waves, all)| {
            summary = format!(
                "{} host calls in {count} waves, {} refused, {} noticed",
                waves.calls,
                waves.refused.len(),
                waves.noticed
            );
            judge_waves(seed, &waves, &all, allowed)
        });
    outcome(&world, seed, judged, summary)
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

fn catches(name: &str, scenario: Scenario, canary: &str, reason: &str) {
    catches_in(SEEDS, name, scenario, canary, reason);
}

fn catches_in(seeds: &[u64], name: &str, scenario: Scenario, canary: &str, reason: &str) {
    let failures: Vec<String> = run_seeds(seeds, scenario, Some(canary))
        .into_iter()
        .filter_map(|(seed, outcome)| match outcome.verdict {
            Verdict::Fail(why) => Some(format!("seed {seed}: {why}")),
            Verdict::Pass | Verdict::Inconclusive(_) => None,
        })
        .collect();
    let targeted = failures.iter().filter(|why| why.contains(reason)).count();
    println!(
        "{name}: canary {canary} failed {} seeds, {targeted} by \"{reason}\"",
        failures.len()
    );
    assert!(
        targeted > 0,
        "{name}: canary {canary} was not caught by the check for \"{reason}\": {failures:#?}"
    );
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
fn parked_seeds_pass_and_replay() {
    replays("parked", run_parked);
}

#[test]
fn parked_seeds_catch_canaries() {
    catches(
        "parked",
        run_parked,
        "worker-never-spawns-its-parked-actor",
        "every task waits",
    );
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
    late_pool_seeds_hold();
}

#[test]
fn encoded_seeds_pass_and_replay() {
    replays("encoded", run_encoded);
}

#[test]
fn encoded_seeds_catch_canaries() {
    let caught = caught("encoded", run_encoded);
    assert!(caught.contains(&"pipe-drops-a-byte"), "{caught:?}");
    for (canary, reason) in [
        (
            "gzip-asked-over-caller-coding",
            "Accept-Encoding went out over the caller's",
        ),
        ("gzip-keeps-length", "kept its length or coding"),
        (
            "gzip-truncated-ends-clean",
            "a truncated gzip body ended clean",
        ),
        ("gzip-bomb-unbounded", "a gzip bomb decoded"),
    ] {
        catches("encoded", run_encoded, canary, reason);
    }
}

#[test]
fn worker_seeds_catch_canaries() {
    let caught = caught("worker", run_worker);
    assert!(caught.contains(&"pipe-drops-a-byte"), "{caught:?}");
    assert!(caught.contains(&"reader-wake-lost"), "{caught:?}");
    catches(
        "worker",
        run_worker,
        "shelf-drops-every-connection",
        "connections for",
    );
    catches(
        "worker",
        run_worker,
        "inbox-rest-keeps-a-byte",
        "a call failed",
    );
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
    catches(
        "replacing",
        run_replacing,
        "replacing-never-retires-a-route",
        "calls settled as",
    );
    catches(
        "replacing",
        run_replacing,
        "replacing-close-keeps-the-worker",
        "stayed open after close",
    );
    catches(
        "replacing",
        run_replacing,
        "replacing-late-start-drops-reason",
        "a late start on",
    );
    catches(
        "replacing",
        run_replacing,
        "replacing-late-start-drops-kind",
        "not the kind",
    );
    catches(
        "replacing",
        run_replacing,
        "replacing-reason-read-unbounded",
        "no event is due",
    );
}

#[test]
fn pool_seeds_catch_canaries() {
    let caught = caught("pool", run_pool);
    assert!(caught.contains(&"pipe-drops-a-byte"), "{caught:?}");
    for (canary, reason) in [
        ("pool-groups-share-a-worker", "served groups"),
        ("shelf-shares-across-workers", "served groups"),
        ("pool-overspends-its-budget", "alive at once"),
        (
            "pool-close-keeps-spares",
            "stayed open after the pool closed",
        ),
        (
            "pool-close-skips-its-group",
            "stayed open after its group closed",
        ),
    ] {
        catches("pool", run_pool, canary, reason);
    }
    for (canary, reason) in [
        ("replacing-late-start-drops-reason", "late start on"),
        ("replacing-late-start-drops-kind", "not the kind"),
        ("replacing-reason-read-unbounded", "no event is due"),
    ] {
        catches_in(LATE_POOL_SEEDS, "late pool", run_pool, canary, reason);
    }
}

#[test]
fn pool_handle_seeds_pass_and_replay() {
    replays("pool handles", run_pool_handles);
}

#[test]
fn pool_handle_seeds_catch_canaries() {
    for (canary, reason) in [
        ("pool-ends-a-call-on-a-full-queue", "last call was cut"),
        (
            "pool-binds-handles-in-a-table",
            "stayed open after its group closed",
        ),
        ("pool-loses-a-close-on-a-full-mailbox", "on a full mailbox"),
    ] {
        catches("pool handles", run_pool_handles, canary, reason);
    }
}

#[test]
fn host_seeds_pass_and_replay() {
    replays("host", run_host);
}

#[test]
fn host_seeds_catch_their_canary() {
    catches("host", run_host, "panic-ends-the-loop", "outlived");
}

#[test]
fn wave_seeds_pass_and_replay() {
    replays("wave", run_wave);
}

#[test]
fn wave_seeds_catch_their_canary() {
    catches("wave", run_wave, "host-refusal-lost", "reported as started");
}

#[test]
fn failed_worker_seeds_pass_and_replay() {
    replays("failed worker", run_failed_worker);
}

#[test]
fn failed_worker_seeds_catch_their_canary() {
    catches(
        "failed worker",
        run_failed_worker,
        "replacing-keeps-a-failed-worker",
        "after the worker failed",
    );
}

#[test]
fn abandoned_seeds_pass_and_replay() {
    replays("abandoned", run_abandoned);
}

#[test]
fn abandoned_seeds_catch_their_canary() {
    catches(
        "abandoned",
        run_abandoned,
        "replacing-counts-abandoned-calls",
        "besides the abandoned ones",
    );
}

#[test]
fn deadline_seeds_pass_and_replay() {
    replays("deadline", run_deadline);
}

#[test]
fn deadline_seeds_catch_their_canary() {
    catches(
        "deadline",
        run_deadline,
        "replacing-body-outlives-deadline",
        "outlived the call deadline",
    );
}

#[test]
fn closing_pool_seeds_pass_and_replay() {
    replays("closing pool", run_closing_pool);
}

#[test]
fn closing_pool_seeds_catch_their_canary() {
    catches(
        "closing pool",
        run_closing_pool,
        "pool-close-spares-groups",
        "after the pool closed",
    );
    catches(
        "closing pool",
        run_closing_pool,
        "pool-loses-a-close-on-a-full-mailbox",
        "after the pool closed",
    );
}

#[test]
fn route_health_follows_hosts_and_keys() {
    quiet_check(
        "route health",
        |canary| quietly(canary, route_health),
        &[
            ("replacing-counts-keyed-calls", "failed keyed calls"),
            ("replacing-one-host-for-all", "another host"),
            ("replacing-never-retires-a-route", "kept the route"),
        ],
    );
}

#[test]
fn a_group_takes_a_spare_and_a_failed_spare_is_not_restarted() {
    quiet_check(
        "spares",
        |canary| quietly(canary, spares),
        &[("pool-spare-passed-over", "did not take the spare")],
    );
    quiet_check(
        "failed spares",
        |canary| quietly(canary, failed_spares),
        &[("pool-failed-spare-restarts", "started again")],
    );
}

#[test]
fn an_idle_group_frees_its_worker() {
    quiet_check(
        "idling",
        |canary| quietly(canary, idling),
        &[("pool-idle-never-closes", "past idle_close")],
    );
}

#[test]
fn a_groups_call_timeout_replaces_the_pools() {
    quiet_check(
        "group timeouts",
        |canary| quietly(canary, group_timeouts),
        &[(
            "pool-group-keeps-the-pools-timeout",
            "with its own call timeout",
        )],
    );
}

#[test]
fn turnover_drains_the_least_recently_used_group() {
    quiet_check(
        "turnover",
        |canary| quietly(canary, turnover),
        &[("pool-turnover-drains-newest", "least recently used")],
    );
}

#[test]
fn the_pool_refuses_options_out_of_range() {
    quiet_check(
        "options",
        refuses_bad_options,
        &[("pool-takes-zero-workers", "max_workers 0")],
    );
}

#[test]
fn rejected_start_seeds_pass_and_replay() {
    replays("rejected replacing", run_rejected_replacing);
    replays("rejected pool", run_rejected_pool);
}

#[test]
fn rejected_start_seeds_catch_their_canaries() {
    for scenario in [run_rejected_replacing as Scenario, run_rejected_pool] {
        catches(
            "rejected",
            scenario,
            "replacing-start-error-lost",
            "waiting for a rejected worker",
        );
    }
    catches(
        "rejected pool",
        run_rejected_pool,
        "replacing-keeps-a-rejected-worker",
        "after the rejection",
    );
}

#[test]
fn a_drained_worker_closes_when_its_calls_end_or_at_call_timeout() {
    quiet_check(
        "drained calls",
        |canary| quietly(canary, drained_waits_for_calls),
        &[("pool-drain-cuts-calls", "drained worker's call")],
    );
    quiet_check(
        "drained deadline",
        |canary| quietly(canary, drained_closes_at_call_timeout),
        &[
            ("pool-drain-never-times-out", "outlived call_timeout"),
            ("pool-drain-ignores-bodies", "with a body open"),
        ],
    );
}

#[test]
fn waiting_groups_take_freed_places_in_order_before_spares() {
    quiet_check(
        "waiting order",
        |canary| quietly(canary, waiting_groups_in_order),
        &[("pool-serves-newest-waiter-first", "out of order")],
    );
    quiet_check(
        "freed place",
        |canary| quietly(canary, freed_place_before_spare),
        &[(
            "pool-freed-place-goes-to-a-spare",
            "not served when a place freed",
        )],
    );
}

#[test]
fn an_abort_ends_the_wait_for_that_call_only() {
    quiet_check(
        "abort",
        |canary| quietly(canary, an_abort_ends_one_wait),
        &[("pool-abort-ends-its-group", "beside an aborted one")],
    );
}

#[test]
fn the_wait_for_a_place_counts_toward_ready_timeout() {
    quiet_check(
        "wait",
        |canary| quietly(canary, wait_counts_toward_ready_timeout),
        &[(
            "replacing-wait-outside-ready-timeout",
            "outlived ready_timeout",
        )],
    );
}

#[test]
fn a_body_being_read_does_not_hold_off_idling() {
    quiet_check(
        "idle body",
        |canary| quietly(canary, a_read_body_does_not_hold_off_idling),
        &[("pool-idle-waits-for-bodies", "kept the worker from idling")],
    );
}

#[test]
fn timeouts_keep_a_route_that_answered_during_their_deadline() {
    quiet_check(
        "timeouts",
        |canary| quietly(canary, timeouts_with_an_answer_between),
        &[(
            "replacing-timeout-ignores-answers",
            "answered during their deadline",
        )],
    );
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

const PARTIAL_WRITE_BYTES: usize = 8;

const MIXNET_LOSSES: [(Name, usize, NetError, Loss); 6] = [
    (
        Name::Nym,
        2,
        NetError::Reset,
        Loss {
            name: "tls lost in the handshake over Nym",
            https: true,
            ..MIXNET_LOSS
        },
    ),
    (
        Name::Nym,
        2,
        NetError::Failed("GatewayUnavailable"),
        Loss {
            name: "tls lost with the gateway over Nym",
            https: true,
            ..MIXNET_LOSS
        },
    ),
    (
        Name::Nym,
        1,
        NetError::Failed("RemoteConnectionRefused"),
        Loss {
            name: "tls refused by the server over Nym",
            https: true,
            ..MIXNET_LOSS
        },
    ),
    (
        Name::Nym,
        1,
        NetError::Reset,
        Loss {
            name: "plain lost after the request over Nym",
            ..MIXNET_LOSS
        },
    ),
    (
        Name::Nox,
        2,
        NetError::Failed("ExitUnavailable"),
        Loss {
            name: "tls lost with the exit over Nox",
            https: true,
            ..MIXNET_LOSS
        },
    ),
    (
        Name::Nox,
        1,
        NetError::Failed("GatewayUnavailable"),
        Loss {
            name: "tls lost without a link over Nox",
            https: true,
            ..MIXNET_LOSS
        },
    ),
];

const MIXNET_LOSS: Loss = Loss {
    name: "",
    https: false,
    connected: true,
    reused: false,
    reply: b"",
    end: None,
    code: "network-error",
    kind: None,
};

fn script(acts: impl Into<Cow<'static, [Act]>>) -> Script {
    Script {
        acts: acts.into(),
        writable: usize::MAX,
        write_error: NetError::Reset,
        answered: true,
    }
}

fn losing(loss: &Loss) -> Script {
    let mut acts = Vec::new();
    if loss.reused {
        acts.extend([Act::Read(WHOLE_REPLY), Act::AwaitWrite]);
    }
    if !loss.reply.is_empty() {
        acts.push(Act::Read(loss.reply));
    }
    acts.extend(loss.end.map(|kind| Act::Fail(NetError::Failed(kind))));
    Script {
        answered: loss.connected,
        ..script(acts)
    }
}

struct Scripts {
    worker: AnonRpcWorker,
    opened: Arc<AtomicUsize>,
    closed: Arc<AtomicUsize>,
}

fn script_worker(net: &Arc<dyn Net>, name: Name, script: Script) -> Scripts {
    let (opened, closed) = (Arc::default(), Arc::default());
    let tor = SimTor {
        name,
        net: net.clone(),
        address: address(0),
        route: Route::Ok,
        script: Some(script),
        opened: Arc::clone(&opened),
        closed: Arc::clone(&closed),
    };
    let worker = AnonRpcWorker::for_tests(Arc::new(tor), Some(net.clone()), None);
    Scripts {
        worker,
        opened,
        closed,
    }
}

fn tor_kind(error: &anon_rpc::Error) -> Option<String> {
    error
        .details()
        .iter()
        .find_map(|(name, value)| match value {
            anon_rpc::Value::String(kind) if name == "torKind" => Some(kind.clone()),
            _ => None,
        })
}

const RELEASED: &[Act] = &[
    Act::Read(WHOLE_REPLY),
    Act::AwaitWrite,
    Act::Fail(NetError::Unsent),
];
const LOST: &[Act] = &[
    Act::Read(WHOLE_REPLY),
    Act::AwaitWrite,
    Act::Fail(NetError::Reset),
];
const RELEASED_LATE: &[Act] = &[
    Act::Sleep(100),
    Act::Read(WHOLE_REPLY),
    Act::AwaitWrite,
    Act::Fail(NetError::Unsent),
];
const NEVER_KEPT: &[Act] = &[Act::Fail(NetError::Unsent)];

fn resends(
    canary: Option<&str>,
    acts: &'static [Act],
    grouped: bool,
) -> Result<(Vec<bool>, usize), String> {
    let world = world(0, canary);
    let net = world.net();
    let scripts = script_worker(&net, Name::Nox, script(acts));
    let worker = scripts.worker;
    let calls = world.block_on(async move {
        let mut calls = Vec::new();
        for _ in 0..2 {
            let mut request = Request::post("http://rpc.sim/").with_body(b"{}".to_vec());
            if grouped {
                request = keyed(request, "a");
            }
            calls.push(worker.fetch(request).await.is_ok());
        }
        calls
    });
    let calls = calls.map_err(|error| format!("the calls never ended: {error:?}"))?;
    Ok((calls, scripts.opened.load(Ordering::Relaxed)))
}

fn resend_with_two_kept(canary: Option<&str>) -> Result<(), String> {
    let world = world(0, canary);
    let net = world.net();
    let scripts = script_worker(&net, Name::Nox, script(RELEASED_LATE));
    let (worker, opened) = (scripts.worker, Arc::clone(&scripts.opened));
    let post = || Request::post("http://rpc.sim/").with_body(b"{}".to_vec());
    let after = world.block_on(async move {
        let mut first = Box::pin(worker.fetch(post()));
        let mut second = Box::pin(worker.fetch(post()));
        let (mut one, mut two) = (None, None);
        poll_fn(|cx| {
            for (call, done) in [(&mut first, &mut one), (&mut second, &mut two)] {
                if done.is_none()
                    && let Poll::Ready(answer) = call.as_mut().poll(cx)
                {
                    *done = Some(answer.is_ok());
                }
            }
            if one.is_some() && two.is_some() {
                Poll::Ready(())
            } else {
                Poll::Pending
            }
        })
        .await;
        let before = opened.load(Ordering::Relaxed);
        let third = worker.fetch(post()).await.is_ok();
        (one, two, third, opened.load(Ordering::Relaxed) - before)
    });
    let after = after.map_err(|error| format!("the calls never ended: {error:?}"))?;
    if after != (Some(true), Some(true), true, 1) {
        return Err(format!("two kept connections gave {after:?}"));
    }
    Ok(())
}

fn released_connections(canary: Option<&str>) -> Result<(), String> {
    for grouped in [false, true] {
        for (name, acts, wanted) in [
            ("a released connection", RELEASED, (vec![true, true], 2)),
            ("a lost connection", LOST, (vec![true, false], 1)),
            ("a fresh connection", NEVER_KEPT, (vec![false, false], 4)),
        ] {
            let got = resends(canary, acts, grouped)?;
            if got != wanted {
                return Err(format!("{name} gave {got:?}, not {wanted:?}"));
            }
        }
    }
    resend_with_two_kept(canary)
}

#[test]
fn a_call_on_a_released_connection_is_sent_again_once() {
    quiet_check(
        "released connections",
        released_connections,
        &[
            (
                "released-connection-fails-the-call",
                "a released connection gave ([true, false], 1)",
            ),
            (
                "resent-call-takes-a-kept-connection",
                "two kept connections gave (Some(true), Some(true), false",
            ),
        ],
    );
}

const HANDSHAKE_STALL_MS: u64 = 30_000;
const STALLED: &[Act] = &[Act::Stall];
const SLOW: &[Act] = &[
    Act::Sleep(HANDSHAKE_STALL_MS - 1_000),
    Act::Fail(NetError::Reset),
];

const ANSWERED_MS: u64 = 5_000;
const ANSWERED_LATE: &[Act] = &[Act::Sleep(ANSWERED_MS), Act::Answer, Act::Stall];
const NEVER_ANSWERED: &[Act] = &[
    Act::Sleep(HANDSHAKE_STALL_MS + ANSWERED_MS),
    Act::Fail(NetError::Reset),
];

fn handshake(
    canary: Option<&str>,
    acts: &'static [Act],
    answered: bool,
) -> Result<Handshook, String> {
    let world = world(0, canary);
    let net = world.net();
    let scripts = script_worker(
        &net,
        Name::Tor,
        Script {
            answered,
            ..script(acts)
        },
    );
    let worker = scripts.worker;
    let task_net = net.clone();
    let (first, second, elapsed_ms) = world
        .block_on(async move {
            let started_ms = task_net.now_ms();
            let first = worker.fetch(Request::get("https://rpc.sim/")).await.err();
            let elapsed_ms = task_net.now_ms() - started_ms;
            let second = worker.fetch(Request::get("https://rpc.sim/")).await.err();
            (first, second, elapsed_ms)
        })
        .map_err(|error| format!("the handshake never ended: {error:?}"))?;
    let first = first.ok_or("the first call succeeded")?;
    Ok(Handshook {
        code: first.code(),
        kind: tor_kind(&first),
        exit_failure: first.is_tor_exit_failure(),
        elapsed_ms,
        second: second.map(|error| error.code()),
        opened: scripts.opened.load(Ordering::Relaxed),
        closed: scripts.closed.load(Ordering::Relaxed),
    })
}

#[derive(Debug, PartialEq, Eq)]
struct Handshook {
    code: ErrorCode,
    kind: Option<String>,
    exit_failure: bool,
    elapsed_ms: u64,
    second: Option<ErrorCode>,
    opened: usize,
    closed: usize,
}

fn stalled_handshake(canary: Option<&str>) -> Result<(), String> {
    let got = handshake(canary, STALLED, true)?;
    let wanted = Handshook {
        code: ErrorCode::Timeout,
        kind: Some("RemoteNetworkTimeout".into()),
        exit_failure: true,
        elapsed_ms: HANDSHAKE_STALL_MS,
        second: Some(ErrorCode::Timeout),
        opened: 2,
        closed: 2,
    };
    if got != wanted {
        return Err(format!("a stalled handshake gave {got:?}, not {wanted:?}"));
    }
    let got = handshake(canary, SLOW, true)?;
    let wanted = Handshook {
        code: ErrorCode::NetworkError,
        kind: None,
        exit_failure: false,
        elapsed_ms: HANDSHAKE_STALL_MS - 1_000,
        second: Some(ErrorCode::NetworkError),
        opened: 2,
        closed: 2,
    };
    if got != wanted {
        return Err(format!("a slow handshake gave {got:?}, not {wanted:?}"));
    }
    Ok(())
}

fn answered_handshake(canary: Option<&str>) -> Result<(), String> {
    let got = handshake(canary, ANSWERED_LATE, false)?;
    let wanted = Handshook {
        code: ErrorCode::Timeout,
        kind: Some("RemoteNetworkTimeout".into()),
        exit_failure: true,
        elapsed_ms: ANSWERED_MS + HANDSHAKE_STALL_MS,
        second: Some(ErrorCode::Timeout),
        opened: 2,
        closed: 2,
    };
    if got != wanted {
        return Err(format!(
            "a handshake answered late gave {got:?}, not {wanted:?}"
        ));
    }
    let got = handshake(canary, NEVER_ANSWERED, false)?;
    let wanted = Handshook {
        code: ErrorCode::NetworkError,
        kind: None,
        exit_failure: false,
        elapsed_ms: HANDSHAKE_STALL_MS + ANSWERED_MS,
        second: Some(ErrorCode::NetworkError),
        opened: 2,
        closed: 2,
    };
    if got != wanted {
        return Err(format!(
            "an unanswered handshake gave {got:?}, not {wanted:?}"
        ));
    }
    Ok(())
}

#[test]
fn a_tls_handshake_that_stalls_after_connected_ends_as_an_exit_failure() {
    quiet_check(
        "stalled handshake",
        stalled_handshake,
        &[("tls-stall-unbounded", "the handshake never ended")],
    );
    quiet_check(
        "answered handshake",
        answered_handshake,
        &[
            ("tls-stall-unbounded", "the handshake never ended"),
            ("tls-stall-answer-unheard", "the handshake never ended"),
        ],
    );
}

async fn lose(worker: &AnonRpcWorker, loss: &Loss) -> Result<anon_rpc::Error, String> {
    let scheme = if loss.https { "https" } else { "http" };
    let calls = 1 + usize::from(loss.reused);
    // Bound: a loss makes at most two calls.
    for call in 1..=calls {
        let request = Request::post(format!("{scheme}://rpc.sim/echo")).with_body(b"{}".to_vec());
        let outcome = match worker.fetch(request).await {
            Ok(response) => response.into_body().bytes().await.map(drop),
            Err(error) => Err(error),
        };
        match (outcome, call == calls) {
            (Err(error), true) => return Ok(error),
            (Err(error), false) => return Err(format!("call {call} failed: {error:?}")),
            (Ok(()), true) => return Err(format!("call {call} succeeded")),
            (Ok(()), false) => {}
        }
    }
    Err("no call ran".into())
}

struct Staged {
    network: Name,
    opened: usize,
    script: Script,
}

impl Staged {
    fn over_tor(script: Script) -> Staged {
        Staged {
            network: Name::Tor,
            opened: 1,
            script,
        }
    }
}

fn judge_loss(canary: Option<&str>, loss: &'static Loss, staged: Staged) -> Result<(), String> {
    let world = world(0, canary);
    let net = world.net();
    let Scripts { worker, opened, .. } = script_worker(&net, staged.network, staged.script);
    let error = world
        .block_on(async move { lose(&worker, loss).await })
        .map_err(|error| format!("the call never ended: {error:?}"))??;
    let kind = tor_kind(&error);
    let got = (
        opened.load(Ordering::Relaxed),
        error.code().as_str(),
        kind.as_deref(),
        error.is_tor_exit_failure(),
    );
    let wanted = (staged.opened, loss.code, loss.kind, loss.kind.is_some());
    if got != wanted {
        return Err(format!("{got:?}, expected {wanted:?}"));
    }
    Ok(())
}

fn judge_losses(canary: Option<&str>) -> Result<(), String> {
    let mut wrong = Vec::new();
    for loss in LOSSES {
        if let Err(why) = judge_loss(canary, loss, Staged::over_tor(losing(loss))) {
            wrong.push(format!("{}: {why}", loss.name));
        }
    }
    let partial = Script {
        writable: PARTIAL_WRITE_BYTES,
        write_error: NetError::Failed("CircuitCollapse"),
        ..script(Vec::new())
    };
    let after = LOSSES.iter().find(|loss| !loss.https && loss.connected);
    let after = after.ok_or("no plain loss in the table")?;
    if let Err(why) = judge_loss(canary, after, Staged::over_tor(partial)) {
        wrong.push(format!("lost after part of the request: {why}"));
    }
    for (network, opened, lost, loss) in &MIXNET_LOSSES {
        let staged = Staged {
            network: *network,
            opened: *opened,
            script: script(vec![Act::Fail(lost.clone())]),
        };
        if let Err(why) = judge_loss(canary, loss, staged) {
            wrong.push(format!("{}: {why}", loss.name));
        }
    }
    if wrong.is_empty() {
        return Ok(());
    }
    Err(format!("{} rows:\n{}", wrong.len(), wrong.join("\n")))
}

#[test]
fn only_a_stream_lost_before_any_request_byte_is_an_exit_failure() {
    quiet_check(
        "losses",
        judge_losses,
        &[
            ("tls-loss-unnamed", "tls closed in the handshake"),
            (
                "nym-handshake-lost-once-fails-the-call",
                "tls lost in the handshake over Nym",
            ),
            (
                "lost-exit-fails-the-nox-call",
                "tls lost with the exit over Nox",
            ),
            (
                "lost-gateway-fails-the-call",
                "tls lost with the gateway over Nym",
            ),
        ],
    );
}

#[test]
#[ignore = "a hunt: SIM_FROM and SIM_COUNT pick the seeds, SIM_SCENARIO one scenario, SIM_CANARY arms a canary, SIM_TRACE prints each event"]
fn hunt() {
    let from: u64 = std::env::var("SIM_FROM").map_or(0, |value| value.parse().expect("SIM_FROM"));
    let count: u64 =
        std::env::var("SIM_COUNT").map_or(HUNT_COUNT, |value| value.parse().expect("SIM_COUNT"));
    let scenarios: [(&str, Scenario); 13] = [
        ("worker", run_worker),
        ("encoded", run_encoded),
        ("abandoning", run_abandoning),
        ("closing", run_closing),
        ("replacing", run_replacing),
        ("pool", run_pool),
        ("failed worker", run_failed_worker),
        ("abandoned", run_abandoned),
        ("deadline", run_deadline),
        ("closing pool", run_closing_pool),
        ("rejected replacing", run_rejected_replacing),
        ("rejected pool", run_rejected_pool),
        ("shared", run_shared),
    ];
    let mut failed = Vec::new();
    let only = std::env::var("SIM_SCENARIO").ok();
    let canary = std::env::var("SIM_CANARY").ok();
    for (name, scenario) in scenarios {
        if only.as_deref().is_some_and(|only| only != name) {
            continue;
        }
        let (mut passed, mut inconclusive, mut failures) = (0, 0, 0);
        for seed in from..from + count {
            match scenario(seed, canary.as_deref()).verdict {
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

const EARLY_READ_BYTES: usize = 1024;
const EARLY_BODY_BYTES: usize = 256 * 1024;
const EARLY_CHUNK_BYTES: usize = 4096;
const EARLY_ANSWER: &[u8] =
    b"HTTP/1.1 413 Payload Too Large\r\ncontent-length: 8\r\nconnection: close\r\n\r\ntoo big!";
const EARLY_HOLD_MS: u64 = 10 * CALL_TIMEOUT_MS;

const _: () = assert!(EARLY_BODY_BYTES > 2 * 64 * 1024 && EARLY_READ_BYTES < EARLY_BODY_BYTES);

fn early_address() -> SocketAddr {
    SocketAddr::new(IpAddr::V4(Ipv4Addr::new(10, 2, 0, 1)), 80)
}

async fn answer_early(net: Arc<dyn Net>, listener: SimListener, answer: &[u8], close: bool) {
    let Ok(mut stream) = listener.accept().await else {
        return;
    };
    let mut buffer = Vec::new();
    // Bound: each turn reads at least one byte, up to the head and EARLY_READ_BYTES more.
    loop {
        if head_end(&buffer).is_some_and(|end| buffer.len() >= end + 4 + EARLY_READ_BYTES) {
            break;
        }
        if read_some(&mut *stream, &mut buffer).await.unwrap_or(0) == 0 {
            return;
        }
    }
    if write_all(&mut *stream, answer).await.is_err() || close {
        return;
    }
    sleep(&net, EARLY_HOLD_MS).await;
}

struct Pieces(usize);

impl anon_rpc::Stream for Pieces {
    type Item = Result<Vec<u8>, anon_rpc::Error>;

    fn poll_next(mut self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Option<Self::Item>> {
        if self.0 == 0 {
            return Poll::Ready(None);
        }
        self.0 -= 1;
        Poll::Ready(Some(Ok(pattern(EARLY_CHUNK_BYTES))))
    }
}

fn early_body(chunked: bool) -> anon_rpc::Body {
    if chunked {
        anon_rpc::Body::from_stream(Pieces(EARLY_BODY_BYTES / EARLY_CHUNK_BYTES))
    } else {
        anon_rpc::Body::from(pattern(EARLY_BODY_BYTES))
    }
}

async fn early_call(worker: &AnonRpcWorker, chunked: bool) -> Result<(u16, Vec<u8>), ErrorCode> {
    let request = Request::post("http://early.sim/upload").with_body(early_body(chunked));
    let response = worker.fetch(request).await.map_err(|error| error.code())?;
    let status = response.status();
    let body = response
        .into_body()
        .bytes()
        .await
        .map_err(|error| error.code())?;
    Ok((status, body))
}

fn early_answer_is_delivered(canary: Option<&str>) -> Result<(), String> {
    let mut wrong = Vec::new();
    for (chunked, close) in [(false, false), (true, false), (false, true), (true, true)] {
        let world = world(0, canary);
        let net = world.net();
        let listener = world.listen(early_address()).expect("a listener");
        net.spawn(Box::pin(answer_early(
            net.clone(),
            listener,
            EARLY_ANSWER,
            close,
        )))
        .expect("a server task");
        let tor = SimTor {
            name: Name::Tor,
            net: net.clone(),
            address: early_address(),
            route: Route::Ok,
            script: None,
            opened: Arc::default(),
            closed: Arc::default(),
        };
        let worker = AnonRpcWorker::for_tests(Arc::new(tor), Some(net.clone()), None);
        let checked = net.clone();
        let got = world
            .block_on(async move {
                let began_ms = checked.now_ms();
                let got = within(&checked, WITHIN_MS, early_call(&worker, chunked)).await;
                let took_ms = checked.now_ms() - began_ms;
                worker.close();
                (got, took_ms)
            })
            .map_err(|error| error.to_string())?;
        let body = if chunked { "chunked" } else { "known-length" };
        let then = if close { "closes" } else { "holds" };
        match got {
            (Some(Ok((413, answer))), _) if answer == b"too big!" => {}
            (Some(got), took_ms) => wrong.push(format!(
                "{body} body, server {then}: an early answer gave {got:?} after {took_ms} ms"
            )),
            (None, _) => wrong.push(format!(
                "{body} body, server {then}: an early answer was not delivered within {WITHIN_MS} ms"
            )),
        }
    }
    if wrong.is_empty() {
        Ok(())
    } else {
        Err(wrong.join("; "))
    }
}

const EARLY_OK_HEAD: &[u8] = b"HTTP/1.1 200 OK\r\ncontent-length: 3\r\n\r\n";
const EARLY_OK_CLOSE_HEAD: &[u8] =
    b"HTTP/1.1 200 OK\r\ncontent-length: 3\r\nconnection: close\r\n\r\n";
const EARLY_OK_CLOSE: &[u8] =
    b"HTTP/1.1 200 OK\r\ncontent-length: 3\r\nconnection: close\r\n\r\nall";
const CHUNKED_END: &[u8] = b"\r\n0\r\n\r\n";

fn early_expected(chunked: bool) -> Vec<u8> {
    if chunked {
        (0..EARLY_BODY_BYTES / EARLY_CHUNK_BYTES)
            .flat_map(|_| pattern(EARLY_CHUNK_BYTES))
            .collect()
    } else {
        pattern(EARLY_BODY_BYTES)
    }
}

fn unchunk(mut framed: &[u8]) -> Option<Vec<u8>> {
    let mut body = Vec::new();
    // Bound: each turn takes one chunk of the framed body.
    loop {
        let line = framed.windows(2).position(|pair| pair == b"\r\n")?;
        let size = usize::from_str_radix(std::str::from_utf8(&framed[..line]).ok()?, 16).ok()?;
        framed = framed.get(line + 2..)?;
        if size == 0 {
            return Some(body);
        }
        body.extend_from_slice(framed.get(..size)?);
        framed = framed.get(size + 2..)?;
    }
}

async fn answer_then_read(
    listener: SimListener,
    chunked: bool,
    head: &'static [u8],
    mut received: mpsc::Sender<bool>,
) {
    let Ok(mut stream) = listener.accept().await else {
        return;
    };
    let mut buffer = Vec::new();
    let mut answered = false;
    let expected = early_expected(chunked);
    // Bound: each turn reads at least one byte, up to the head and the whole body.
    let body = loop {
        if let Some(end) = head_end(&buffer) {
            let framed = &buffer[end + 4..];
            if !answered && framed.len() >= EARLY_READ_BYTES {
                if write_all(&mut *stream, head).await.is_err() {
                    return;
                }
                answered = true;
            }
            if chunked && framed.ends_with(CHUNKED_END) {
                break unchunk(framed);
            }
            if !chunked && framed.len() >= expected.len() {
                break Some(framed.to_vec());
            }
        }
        if read_some(&mut *stream, &mut buffer).await.unwrap_or(0) == 0 {
            break None;
        }
    };
    let whole = body.as_deref() == Some(expected.as_slice());
    received.send(whole).await.ok();
    let reply: &[u8] = if whole { b"all" } else { b"bad" };
    write_all(&mut *stream, reply).await.ok();
}

fn early_ok_keeps_sending(canary: Option<&str>) -> Result<(), String> {
    let mut wrong = Vec::new();
    let variants = [
        (false, EARLY_OK_HEAD),
        (true, EARLY_OK_HEAD),
        (false, EARLY_OK_CLOSE_HEAD),
        (true, EARLY_OK_CLOSE_HEAD),
    ];
    for (chunked, head) in variants {
        let world = world(0, canary);
        let net = world.net();
        let listener = world.listen(early_address()).expect("a listener");
        let (received, mut got_body) = mpsc::channel(1);
        net.spawn(Box::pin(answer_then_read(
            listener, chunked, head, received,
        )))
        .expect("a server task");
        let tor = SimTor {
            name: Name::Tor,
            net: net.clone(),
            address: early_address(),
            route: Route::Ok,
            script: None,
            opened: Arc::default(),
            closed: Arc::default(),
        };
        let worker = AnonRpcWorker::for_tests(Arc::new(tor), Some(net.clone()), None);
        let checked = net.clone();
        let got = world
            .block_on(async move {
                let got = within(&checked, WITHIN_MS, early_call(&worker, chunked)).await;
                worker.close();
                got
            })
            .map_err(|error| error.to_string())?;
        let framing = if chunked { "chunked" } else { "known-length" };
        let then = if head == EARLY_OK_HEAD {
            "keeps"
        } else {
            "closes"
        };
        let body = format!("{framing} body, 200 that {then} the connection");
        let whole = drain(&mut got_body);
        if whole != [true] {
            wrong.push(format!(
                "{body}: after an early 200 the server got the whole body {whole:?}"
            ));
        }
        match got {
            Some(Ok((200, answer))) if answer == b"all" => {}
            Some(got) => wrong.push(format!("{body}: an early 200 call gave {got:?}")),
            None => wrong.push(format!(
                "{body}: an early 200 call did not end within {WITHIN_MS} ms"
            )),
        }
    }
    if wrong.is_empty() {
        Ok(())
    } else {
        Err(wrong.join("; "))
    }
}

fn early_ok_close_is_delivered(canary: Option<&str>) -> Result<(), String> {
    let mut wrong = Vec::new();
    for chunked in [false, true] {
        let world = world(0, canary);
        let net = world.net();
        let listener = world.listen(early_address()).expect("a listener");
        net.spawn(Box::pin(answer_early(
            net.clone(),
            listener,
            EARLY_OK_CLOSE,
            true,
        )))
        .expect("a server task");
        let tor = SimTor {
            name: Name::Tor,
            net: net.clone(),
            address: early_address(),
            route: Route::Ok,
            script: None,
            opened: Arc::default(),
            closed: Arc::default(),
        };
        let worker = AnonRpcWorker::for_tests(Arc::new(tor), Some(net.clone()), None);
        let checked = net.clone();
        let got = world
            .block_on(async move {
                let got = within(&checked, WITHIN_MS, early_call(&worker, chunked)).await;
                worker.close();
                got
            })
            .map_err(|error| error.to_string())?;
        let body = if chunked { "chunked" } else { "known-length" };
        match got {
            Some(Ok((200, answer))) if answer == b"all" => {}
            Some(got) => wrong.push(format!(
                "{body} body: a 200 that closed without reading gave {got:?}"
            )),
            None => wrong.push(format!(
                "{body} body: a 200 that closed without reading did not end within {WITHIN_MS} ms"
            )),
        }
    }
    if wrong.is_empty() {
        Ok(())
    } else {
        Err(wrong.join("; "))
    }
}

#[test]
fn an_early_200_that_closes_without_reading_is_delivered() {
    quiet_check(
        "early-200-close",
        early_ok_close_is_delivered,
        &[(
            "client-write-error-drops-answer",
            "a 200 that closed without reading gave Err(NetworkError)",
        )],
    );
}

#[test]
fn a_body_keeps_going_after_an_early_200_that_keeps_reading() {
    quiet_check(
        "early-200",
        early_ok_keeps_sending,
        &[(
            "client-write-stops-on-any-early-answer",
            "after an early 200 the server got the whole body []",
        )],
    );
}

#[test]
fn an_answer_sent_before_the_body_ends_is_delivered() {
    quiet_check(
        "early-answer",
        early_answer_is_delivered,
        &[
            (
                "client-write-ignores-early-answer",
                "server holds: an early answer was not delivered",
            ),
            (
                "client-write-error-drops-answer",
                "server closes: an early answer gave Err(NetworkError)",
            ),
        ],
    );
}

const SHARED_PAIRS_MAX: u64 = 2;
const SHARED_REUSE_PAIRS: u32 = 2;
const SHARED_WORKERS_MAX: u64 = 6;
const SHARED_CALLS_MAX: u64 = 6;
const SHARED_START_MS_MAX: u64 = 400;
const SHARED_BOOT_MS_MAX: u64 = 60;
const SHARED_CORRUPT_MS: u64 = SHARED_START_MS_MAX;
const SHARED_OUTAGE_MS_MAX: u64 = 600;
const SHARED_BOOT_WAIT_MS: u64 = 300;
const SHARED_PAUSE_MS_MAX: u64 = 300;
const SHARED_RECOVERY_MS: u64 = SHARED_BOOT_MS_MAX;
const SHARED_LEAVE_MS: u64 = 100;
const SHARED_CLIENT_WORKERS_MAX: usize = 3;
const SHARED_CALL_LIMIT_MS: u64 = 4_000;
const SHARED_ISOLATIONS_MAX: u32 = 192;
const SHARED_URL: &str = "http://rpc.sim/who/0";

#[derive(Default)]
struct Ledger {
    live: std::collections::BTreeMap<u32, u32>,
    most_live: std::collections::BTreeMap<u32, u32>,
    moves: std::collections::BTreeMap<u32, u32>,
    corrupt: BTreeSet<u32>,
    started: u32,
    starts_ms: Vec<u64>,
    isolations: u32,
    booted_on_closed: u32,
    weather: Weather,
    drivers: Vec<(Arc<AtomicBool>, Arc<AtomicBool>, u32)>,
    starts_tried: u32,
    panic_start: Option<u32>,
    panicked_ms: Option<u64>,
    identities: std::collections::BTreeMap<u32, u64>,
    reuse: Option<u32>,
    reused_ms: Option<u64>,
    isolation_pairs: std::collections::BTreeMap<u32, u32>,
}

#[derive(Clone, Copy, Debug, Default)]
struct Weather {
    outage: Option<(u64, u64)>,
    obsolete_ms: Option<u64>,
    driver_end_ms: Option<u64>,
}

impl Weather {
    fn draw(net: &dyn Net) -> Weather {
        let outage = (draw(net, 2) == 0).then(|| {
            let from_ms = draw(net, SHARED_START_MS_MAX);
            (from_ms, from_ms + 1 + draw(net, SHARED_OUTAGE_MS_MAX))
        });
        let obsolete_ms = (draw(net, 4) == 0).then(|| draw(net, 2 * SHARED_START_MS_MAX));
        let driver_end_ms = (draw(net, 4) == 0).then(|| draw(net, SHARED_START_MS_MAX));
        Weather {
            outage,
            obsolete_ms,
            driver_end_ms,
        }
    }

    fn out(&self, now_ms: u64) -> bool {
        self.outage
            .is_some_and(|(from_ms, until_ms)| (from_ms..until_ms).contains(&now_ms))
    }

    fn overlaps(&self, from_ms: u64, until_ms: u64) -> bool {
        self.outage.is_some_and(|(out_ms, back_ms)| {
            from_ms < back_ms + SHARED_RECOVERY_MS && until_ms >= out_ms
        })
    }

    fn obsolete(&self, now_ms: u64) -> bool {
        self.obsolete_ms.is_some_and(|ms| now_ms >= ms)
    }
}

fn blocked() -> NetworkError {
    NetworkError::new(
        Name::Tor,
        ErrorCode::NetworkError,
        "the directory is blocked",
    )
}

impl Ledger {
    fn isolation(&mut self, pair: u32) -> u32 {
        self.isolations += 1;
        self.isolation_pairs.insert(self.isolations, pair);
        self.isolations
    }

    fn identity(&mut self, pair: u32, now_ms: u64) -> Option<u64> {
        if let Some(moved) = self.reuse
            && pair != moved
            && self.live.get(&moved).is_some_and(|live| *live > 0)
            && self.reused_ms.is_none()
        {
            let fresh = 1 + self.identities.values().max().copied().unwrap_or(0);
            let freed = self.identities.insert(moved, fresh);
            if let Some(freed) = freed {
                self.identities.insert(1 - moved, freed);
            }
            self.reused_ms = Some(now_ms);
        }
        self.identities.get(&pair).copied()
    }

    fn live_total(&self) -> u32 {
        self.live.values().sum()
    }
}

type Shared = Arc<Mutex<Ledger>>;

struct PairTor {
    net: Arc<dyn Net>,
    pair: u32,
    isolation: u32,
    started_ms: u64,
    closed: Arc<AtomicBool>,
    ended: Arc<AtomicBool>,
    ledger: Shared,
}

fn ended_error() -> NetworkError {
    NetworkError::new(
        Name::Tor,
        ErrorCode::Closed,
        "the Tor client's driver ended",
    )
}

impl Network for PairTor {
    fn name(&self) -> Name {
        Name::Tor
    }

    fn isolated(&self) -> Arc<dyn Network> {
        Arc::new(PairTor {
            net: self.net.clone(),
            pair: self.pair,
            isolation: self.ledger.lock().unwrap().isolation(self.pair),
            started_ms: self.started_ms,
            closed: self.closed.clone(),
            ended: self.ended.clone(),
            ledger: self.ledger.clone(),
        })
    }

    fn bootstrap(&self) -> BoxFuture<Result<(), NetworkError>> {
        let (net, closed, ledger) = (self.net.clone(), self.closed.clone(), self.ledger.clone());
        let ended = self.ended.clone();
        let (corrupt, weather) = {
            let ledger = ledger.lock().unwrap();
            (ledger.corrupt.contains(&self.pair), ledger.weather)
        };
        let now_ms = net.now_ms();
        let until_ms = match weather.outage {
            _ if corrupt => self.started_ms + SHARED_CORRUPT_MS,
            Some((_, back_ms)) if weather.out(now_ms) => back_ms.min(now_ms + SHARED_BOOT_WAIT_MS),
            _ => now_ms + draw(&*net, SHARED_BOOT_MS_MAX),
        };
        Box::pin(async move {
            net.sleep_until_ms(until_ms).await.expect("a sleep");
            if ended.load(Ordering::SeqCst) {
                return Err(ended_error());
            }
            if corrupt {
                return Err(NetworkError {
                    kind: Some("PersistentStateCorrupted".into()),
                    ..NetworkError::new(Name::Tor, ErrorCode::PermissionDenied, "corrupt state")
                });
            }
            if closed.load(Ordering::SeqCst) {
                ledger.lock().unwrap().booted_on_closed += 1;
                return Err(NetworkError::new(
                    Name::Tor,
                    ErrorCode::Closed,
                    "the Tor client ended",
                ));
            }
            if weather.obsolete(net.now_ms()) {
                return Err(NetworkError {
                    obsolete: true,
                    ..NetworkError::new(
                        Name::Tor,
                        ErrorCode::Unsupported,
                        "the version is obsolete",
                    )
                });
            }
            if weather.out(net.now_ms()) {
                return Err(blocked());
            }
            Ok(())
        })
    }

    fn boot_waiting(&self) -> BoxFuture<Option<NetworkError>> {
        let out = self.ledger.lock().unwrap().weather.out(self.net.now_ms());
        Box::pin(std::future::ready(out.then(blocked)))
    }

    fn bootstrap_events(&self) -> Events {
        Box::pin(NoEvents)
    }

    fn connect(
        &self,
        host: String,
        _port: u16,
    ) -> BoxFuture<Result<Box<dyn ByteStream>, NetworkError>> {
        let (net, closed) = (self.net.clone(), self.closed.clone());
        let (isolation, ended) = (self.isolation, self.ended.load(Ordering::SeqCst));
        let out = self.ledger.lock().unwrap().weather.out(net.now_ms());
        Box::pin(async move {
            if ended {
                return Err(ended_error());
            }
            if closed.load(Ordering::SeqCst) {
                return Err(NetworkError::new(
                    Name::Tor,
                    ErrorCode::Closed,
                    "the Tor client ended",
                ));
            }
            if out {
                return Err(NetworkError::new(
                    Name::Tor,
                    ErrorCode::NetworkError,
                    "no relay answers",
                ));
            }
            if host == DEAD_HOST {
                return Err(NetworkError {
                    kind: Some("RemoteStreamError".into()),
                    ..NetworkError::new(Name::Tor, ErrorCode::NetworkError, "no route")
                });
            }
            if isolation >= SHARED_ISOLATIONS_MAX {
                return Err(NetworkError::new(
                    Name::Tor,
                    ErrorCode::InternalError,
                    "ran out of isolations",
                ));
            }
            net.connect(address(isolation)).await.map_err(|error| {
                NetworkError::new(Name::Tor, ErrorCode::NetworkError, error.to_string())
            })
        })
    }

    fn close(&self) -> BoxFuture<()> {
        let mut ledger = self.ledger.lock().unwrap();
        end_client(&mut ledger, &self.closed, self.pair);
        Box::pin(async {})
    }

    fn ended(&self) -> bool {
        self.ended.load(Ordering::SeqCst)
    }
}

fn end_client(ledger: &mut Ledger, closed: &AtomicBool, pair: u32) {
    if !closed.swap(true, Ordering::SeqCst)
        && let Some(live) = ledger.live.get_mut(&pair)
    {
        *live -= 1;
    }
}

fn end_drivers(ledger: &Shared) {
    let mut ledger = ledger.lock().unwrap();
    let drivers = std::mem::take(&mut ledger.drivers);
    for (closed, ended, pair) in drivers {
        end_client(&mut ledger, &closed, pair);
        ended.store(true, Ordering::SeqCst);
    }
}

struct PairClients {
    net: Arc<dyn Net>,
    ledger: Shared,
}

impl Clients for PairClients {
    fn start(&self, pair: u32) -> Result<Arc<dyn Network>, NetworkError> {
        let mut ledger = self.ledger.lock().unwrap();
        ledger.starts_tried += 1;
        if ledger.panic_start == Some(ledger.starts_tried) {
            ledger.panicked_ms = Some(self.net.now_ms());
            drop(ledger);
            panic!("a drawn panic in the client factory");
        }
        ledger.started += 1;
        ledger.starts_ms.push(self.net.now_ms());
        let live = *ledger
            .live
            .entry(pair)
            .and_modify(|live| *live += 1)
            .or_insert(1);
        let most = ledger.most_live.entry(pair).or_default();
        *most = (*most).max(live);
        let (closed, ended) = (
            Arc::new(AtomicBool::new(false)),
            Arc::new(AtomicBool::new(false)),
        );
        ledger.drivers.push((closed.clone(), ended.clone(), pair));
        Ok(Arc::new(PairTor {
            net: self.net.clone(),
            pair,
            isolation: ledger.isolation(pair),
            started_ms: self.net.now_ms(),
            closed,
            ended,
            ledger: self.ledger.clone(),
        }))
    }

    fn identity(&self, pair: u32) -> Option<u64> {
        self.ledger
            .lock()
            .unwrap()
            .identity(pair, self.net.now_ms())
    }

    fn move_aside(&self, pair: u32) -> Option<Vec<String>> {
        let mut ledger = self.ledger.lock().unwrap();
        *ledger.moves.entry(pair).or_default() += 1;
        ledger.corrupt.remove(&pair);
        Some(vec![format!("moved the state of pair {pair} aside")])
    }
}

#[derive(Clone, Copy, Debug)]
enum SharedEnd {
    Close,
    Drop,
    CloseAt(u64),
}

struct SharedPlan {
    pair: u32,
    replacing: bool,
    start_ms: u64,
    calls: Vec<(Option<&'static str>, bool, u64)>,
    end: SharedEnd,
}

type SharedReport = (usize, (u64, u64), Result<u32, ErrorCode>);

fn plan_shared(net: &dyn Net, pairs: u32) -> SharedPlan {
    let pair = u32::try_from(draw(net, u64::from(pairs))).expect("few pairs");
    let replacing = draw(net, 3) == 0;
    let start_ms = draw(net, SHARED_START_MS_MAX);
    let calls = (0..=draw(net, SHARED_CALLS_MAX))
        .map(|_| {
            let key = KEYS[usize::try_from(draw(net, 3)).expect("small")];
            (
                key,
                replacing && draw(net, 4) == 0,
                draw(net, SHARED_PAUSE_MS_MAX),
            )
        })
        .collect();
    let end = match draw(net, 4) {
        0 => SharedEnd::Drop,
        1 => SharedEnd::CloseAt(draw(net, SHARED_START_MS_MAX)),
        _ => SharedEnd::Close,
    };
    SharedPlan {
        pair,
        replacing,
        start_ms,
        calls,
        end,
    }
}

fn shared_start(clients: &SharedClients, net: &Arc<dyn Net>, plan: &SharedPlan) -> AnonRpcWorker {
    let pair = plan.pair;
    if !plan.replacing {
        return AnonRpcWorker::shared_for_tests(clients, pair, net);
    }
    let (clients, joined) = (clients.clone(), net.clone());
    let mut options = ReplacingOptions::default();
    options.call_timeout = Some(Duration::from_millis(CALL_TIMEOUT_MS));
    AnonRpcWorker::replacing_for_tests(
        move || AnonRpcWorker::shared_for_tests(&clients, pair, &joined),
        options,
        net.clone(),
    )
}

type EndsMs = Arc<Mutex<Vec<u64>>>;

fn ended_at(ends_ms: &EndsMs, index: usize, now_ms: u64) {
    let mut ends_ms = ends_ms.lock().unwrap();
    ends_ms[index] = ends_ms[index].min(now_ms);
}

async fn shared_worker(
    net: Arc<dyn Net>,
    clients: SharedClients,
    (index, ends_ms): (usize, EndsMs),
    plan: SharedPlan,
    mut reports: mpsc::Sender<SharedReport>,
) {
    sleep(&net, plan.start_ms).await;
    let worker = shared_start(&clients, &net, &plan);
    if let SharedEnd::CloseAt(ms) = plan.end {
        let (closing, at, ends) = (worker.clone(), net.clone(), ends_ms.clone());
        let close = async move {
            sleep(&at, ms).await;
            ended_at(&ends, index, at.now_ms());
            closing.close();
        };
        net.spawn(Box::pin(close)).expect("a closing task");
    }
    for (key, dead, pause_ms) in plan.calls {
        sleep(&net, pause_ms).await;
        let url = if dead {
            format!("http://{DEAD_HOST}/who/0")
        } else {
            SHARED_URL.to_owned()
        };
        let request = match key {
            Some(key) => keyed(Request::get(url), key),
            None => Request::get(url),
        };
        let from_ms = net.now_ms();
        let answer = within(&net, SHARED_CALL_LIMIT_MS, who(&worker, request))
            .await
            .unwrap_or(Err(ErrorCode::Timeout));
        if !dead {
            let span = (from_ms, net.now_ms());
            reports.send((index, span, answer)).await.ok();
        }
    }
    ended_at(&ends_ms, index, net.now_ms());
    match plan.end {
        SharedEnd::Drop => drop(worker),
        SharedEnd::Close | SharedEnd::CloseAt(_) => worker.close(),
    }
}

struct Roster {
    pair: u32,
    replacing: bool,
    start_ms: u64,
    end: SharedEnd,
}

struct SharedCalls<'a> {
    seed: u64,
    roster: &'a [Roster],
    ends_ms: &'a [u64],
    weather: Weather,
    starts_ms: &'a [u64],
    panicked_ms: Option<u64>,
    isolation_pairs: &'a std::collections::BTreeMap<u32, u32>,
}

impl SharedCalls<'_> {
    fn closed_excused(
        &self,
        (index, from_ms): (usize, u64),
        replaced: &mut BTreeSet<usize>,
    ) -> bool {
        let worker = &self.roster[index];
        let lost = [self.weather.driver_end_ms, self.panicked_ms]
            .into_iter()
            .flatten()
            .any(|at_ms| worker.start_ms <= at_ms);
        matches!(worker.end, SharedEnd::CloseAt(_))
            || (lost
                && (!worker.replacing || replaced.insert(index) || self.crowded(index, from_ms)))
    }

    fn crowded(&self, index: usize, from_ms: u64) -> bool {
        let worker = &self.roster[index];
        let at_ms = if worker.replacing {
            from_ms
        } else {
            worker.start_ms
        };
        let others: usize = self
            .roster
            .iter()
            .zip(self.ends_ms)
            .enumerate()
            .filter(|(other, (peer, end_ms))| {
                *other != index
                    && peer.pair == worker.pair
                    && peer.start_ms <= at_ms
                    && **end_ms + SHARED_LEAVE_MS > at_ms
            })
            .map(|(_, (peer, _))| 1 + usize::from(peer.replacing))
            .sum();
        others + usize::from(worker.replacing) >= SHARED_CLIENT_WORKERS_MAX
    }

    fn obsolete_late(&self, until_ms: u64) -> Result<(), String> {
        match self.starts_ms.iter().find(|ms| **ms > until_ms) {
            Some(late) => Err(format!(
                "a client started at {late} ms after a worker learned at {until_ms} ms that the version is obsolete"
            )),
            None => Ok(()),
        }
    }
}

fn judge_shared_calls(calls: &SharedCalls<'_>, reports: &[SharedReport]) -> Result<u32, String> {
    let mut owners = std::collections::BTreeMap::new();
    let mut answered = BTreeSet::new();
    let mut failed_boot = BTreeSet::new();
    let mut replaced = BTreeSet::new();
    let mut count = 0;
    for (index, (from_ms, until_ms), answer) in reports {
        let outage = calls.weather.overlaps(*from_ms, *until_ms);
        let plain = !calls.roster[*index].replacing;
        match answer {
            Ok(isolation) => {
                let pair = calls.roster[*index].pair;
                if let Some(other) = calls.isolation_pairs.get(isolation)
                    && *other != pair
                {
                    return Err(format!(
                        "worker {index} on pair {pair} ran a call on a client of pair {other}"
                    ));
                }
                let owner = *owners.entry(*isolation).or_insert(*index);
                if owner != *index {
                    return Err(format!(
                        "isolation {isolation} carried calls of workers {owner} and {index}"
                    ));
                }
                answered.insert(*index);
                count += 1;
            }
            Err(ErrorCode::Closed) if calls.closed_excused((*index, *from_ms), &mut replaced) => {}
            Err(ErrorCode::Closed) => {
                return Err(format!(
                    "worker {index}, which its plan never closed, had a call fail with Closed"
                ));
            }
            Err(ErrorCode::QueueFull) if calls.crowded(*index, *from_ms) => {}
            Err(ErrorCode::QueueFull) => {
                return Err(format!(
                    "worker {index} failed with QueueFull with fewer than {SHARED_CLIENT_WORKERS_MAX} workers on its pair"
                ));
            }
            Err(ErrorCode::Unsupported) if calls.weather.obsolete_ms.is_some() => {
                calls.obsolete_late(*until_ms)?;
            }
            Err(ErrorCode::NetworkError) if outage && plain && !answered.contains(index) => {
                failed_boot.insert(*index);
            }
            Err(ErrorCode::NetworkError) if outage || failed_boot.contains(index) => {}
            Err(ErrorCode::NetworkError | ErrorCode::Timeout) if faulty(calls.seed) => {}
            Err(code) => return Err(format!("worker {index} had a call fail with {code:?}")),
        }
    }
    Ok(count)
}

fn judge_ledger(ledger: &Ledger) -> Result<(), String> {
    if let Some((pair, most)) = ledger.most_live.iter().find(|(_, most)| **most > 1) {
        return Err(format!("{most} clients were live at once on pair {pair}"));
    }
    if let Some((pair, moves)) = ledger.moves.iter().find(|(_, moves)| **moves > 1) {
        return Err(format!(
            "the state of pair {pair} moved aside {moves} times"
        ));
    }
    if ledger.booted_on_closed > 0 {
        return Err(format!(
            "{} bootstraps ran on a client that closed under them",
            ledger.booted_on_closed
        ));
    }
    let live = ledger.live_total();
    if live > 0 {
        return Err(format!(
            "{live} clients stayed open after every worker closed"
        ));
    }
    Ok(())
}

fn shared_ledger(net: &Arc<dyn Net>, pairs: u32, seed: u64) -> Shared {
    let ledger = Shared::default();
    let corrupt: Vec<u32> = (0..pairs).filter(|_| draw(&**net, 3) == 0).collect();
    let weather = Weather::draw(&**net);
    let panic_start =
        (draw(&**net, 4) == 0).then(|| 1 + u32::try_from(draw(&**net, 3)).expect("small"));
    {
        let mut ledger = ledger.lock().unwrap();
        ledger.corrupt.extend(&corrupt);
        ledger.weather = weather;
        ledger.panic_start = panic_start;
        ledger.identities = (0..pairs).map(|pair| (pair, u64::from(pair) + 1)).collect();
        ledger.reuse =
            (pairs == SHARED_REUSE_PAIRS && seed % 3 != 2).then_some(u32::from(seed % 2 == 1));
    }
    if let Some(end_ms) = weather.driver_end_ms {
        let (at, ending) = (net.clone(), ledger.clone());
        let end = async move {
            sleep(&at, end_ms).await;
            end_drivers(&ending);
        };
        net.spawn(Box::pin(end)).expect("a driver end");
    }
    ledger
}

fn run_shared(seed: u64, canary: Option<&str>) -> Outcome {
    let world = world(seed, canary);
    let net = world.net();
    let (events, _seen) = mpsc::channel(EVENTS_MAX);
    listen(&world, &net, SHARED_ISOLATIONS_MAX, &events);
    let pairs = 1 + u32::try_from(draw(&*net, SHARED_PAIRS_MAX)).expect("few pairs");
    let ledger = shared_ledger(&net, pairs, seed);
    let clients = SharedClients::new(Arc::new(PairClients {
        net: net.clone(),
        ledger: ledger.clone(),
    }));
    let count = 2 + draw(&*net, SHARED_WORKERS_MAX - 1);
    let plans: Vec<SharedPlan> = (0..count).map(|_| plan_shared(&*net, pairs)).collect();
    let roster: Vec<Roster> = plans
        .iter()
        .map(|plan| Roster {
            pair: plan.pair,
            replacing: plan.replacing,
            start_ms: plan.start_ms,
            end: plan.end,
        })
        .collect();
    let ends_ms: EndsMs = Arc::new(Mutex::new(vec![u64::MAX; plans.len()]));
    let (reports, mut received) = mpsc::channel(REPORTS_MAX);
    for (index, plan) in plans.into_iter().enumerate() {
        let worker = (index, ends_ms.clone());
        let task = shared_worker(net.clone(), clients.clone(), worker, plan, reports.clone());
        net.spawn(Box::pin(task)).expect("a worker task");
    }
    drop((reports, clients));
    let settle = net.clone();
    let finished = world.block_on(async move {
        let mut all = Vec::new();
        while let Some(report) = received.recv().await {
            all.push(report);
        }
        sleep(&settle, SETTLE_MS).await;
        all
    });
    let ledger = ledger.lock().unwrap();
    let ends_ms = ends_ms.lock().unwrap();
    let (mut recovered, mut full) = (0, 0);
    let judged = finished
        .map_err(|error| error.to_string())
        .and_then(|reports| {
            recovered = recovered_after_outage(ledger.weather, &roster, &reports);
            full = reports
                .iter()
                .filter(|(_, _, answer)| *answer == Err(ErrorCode::QueueFull))
                .count();
            judge_ledger(&ledger)?;
            let calls = SharedCalls {
                seed,
                roster: &roster,
                ends_ms: &ends_ms,
                weather: ledger.weather,
                starts_ms: &ledger.starts_ms,
                panicked_ms: ledger.panicked_ms,
                isolation_pairs: &ledger.isolation_pairs,
            };
            judge_shared_calls(&calls, &reports)
        });
    let replacing = roster.iter().filter(|worker| worker.replacing).count();
    let summary = format!(
        "{count} workers ({replacing} replacing) on {pairs} pairs, {} clients, corrupt {:?}, {:?}, panic {:?}, reused {:?}, {SHARED_FULL}{full}, {SHARED_RECOVERED}{recovered}",
        ledger.started, ledger.corrupt, ledger.weather, ledger.panicked_ms, ledger.reused_ms
    );
    outcome(&world, seed, judged, summary)
}

#[test]
fn shared_client_seeds_pass_and_replay() {
    replays("shared", run_shared);
    shared_drawn_seeds_hold();
}

const SHARED_FULL: &str = "queue-full calls ";
const SHARED_DRAWN_SEEDS: &[u64] = &[4, 24, 37, 47, 49, 50, 52, 53, 55, 59];

fn shared_drawn_seeds_hold() {
    let first = run_seeds(SHARED_DRAWN_SEEDS, run_shared, None);
    let again = run_seeds(SHARED_DRAWN_SEEDS, run_shared, None);
    assert_eq!(first, again, "shared: a drawn seed replayed differently");
    let mut passed = run_set(run_shared, None);
    passed.extend(first);
    for (seed, outcome) in &passed {
        if let Verdict::Fail(reason) = &outcome.verdict {
            panic!("shared seed {seed}: {reason}");
        }
    }
    let shows = |draw: &dyn Fn(&str) -> bool| {
        passed
            .iter()
            .any(|(_, outcome)| outcome.verdict == Verdict::Pass && draw(&outcome.summary))
    };
    let full = |summary: &str| {
        let count = summary
            .split(SHARED_FULL)
            .nth(1)
            .and_then(|rest| rest.split(',').next());
        count.is_some_and(|count| count != "0")
    };
    assert!(
        shows(&|summary| summary.contains("driver_end_ms: Some(")),
        "no committed shared seed passes with a driver end"
    );
    assert!(
        shows(&|summary| summary.contains("panic Some(")),
        "no committed shared seed passes with a factory panic"
    );
    assert!(
        shows(&full),
        "no committed shared seed passes past the worker bound"
    );
}

const SHARED_RECOVERED: &str = "replacing calls answered after an outage ";

fn recovered_after_outage(weather: Weather, roster: &[Roster], reports: &[SharedReport]) -> u32 {
    let Some((_, back_ms)) = weather.outage else {
        return 0;
    };
    let recovered = reports.iter().filter(|(index, (from_ms, _), answer)| {
        roster[*index].replacing && *from_ms >= back_ms && answer.is_ok()
    });
    u32::try_from(recovered.count()).expect("few calls")
}

#[test]
fn shared_client_replacing_workers_recover_after_an_outage() {
    let recovered = SEEDS.iter().find(|&&seed| {
        let outcome = run_shared(seed, None);
        let count = outcome.summary.rsplit(SHARED_RECOVERED).next();
        matches!(outcome.verdict, Verdict::Pass) && count.is_some_and(|count| count != "0")
    });
    assert!(
        recovered.is_some(),
        "no committed shared seed shows a replacing worker answer after an outage"
    );
}

const SHARED_RETIRE_SEEDS: &[u64] = &[24, 47, 53];
const SHARED_ENDED_DRIVER_SEEDS: &[u64] = &[37, 49, 50, 55];
const SHARED_ENDED_ACTOR_SEEDS: &[u64] = &[59];
const SHARED_BOUND_SEEDS: &[u64] = &[4, 52];

#[test]
fn shared_client_seeds_catch_canaries() {
    let closed = "never closed, had a call fail with Closed";
    for (canary, reason, seeds) in [
        (
            "registry-ignores-a-live-client",
            "clients were live at once",
            SEEDS,
        ),
        (
            "worker-shares-the-client-isolation",
            "carried calls of workers",
            SEEDS,
        ),
        (
            "shelf-shares-across-workers",
            "carried calls of workers",
            SEEDS,
        ),
        (
            "client-outlives-its-workers",
            "stayed open after every worker closed",
            SEEDS,
        ),
        ("client-recovers-every-report", "moved aside", SEEDS),
        ("client-closes-on-every-leave", "closed under them", SEEDS),
        (
            "client-retires-under-live-workers",
            "closed under them",
            SHARED_RETIRE_SEEDS,
        ),
        (
            "registry-forgets-the-obsolete-version",
            "that the version is obsolete",
            SEEDS,
        ),
        (
            "client-keeps-an-ended-driver",
            closed,
            SHARED_ENDED_DRIVER_SEEDS,
        ),
        (
            "registry-hands-out-an-ended-actor",
            closed,
            SHARED_ENDED_ACTOR_SEEDS,
        ),
        ("register-drops-past-the-bound", closed, SHARED_BOUND_SEEDS),
        (
            "registry-trusts-a-stale-alias",
            "ran a call on a client of pair",
            SEEDS,
        ),
    ] {
        catches_in(seeds, "shared", run_shared, canary, reason);
    }
}

const BOOT_HINT_MS: u64 = 500;
type Heard = Arc<Mutex<Vec<(&'static str, usize, String)>>>;

struct HintedNet {
    net: Arc<dyn Net>,
    handle: usize,
    handles: Arc<AtomicUsize>,
    heard: Heard,
}

impl HintedNet {
    fn hear(&self, what: &'static str, host: &str) {
        let mut heard = self.heard.lock().unwrap();
        heard.push((what, self.handle, host.to_owned()));
    }
}

impl Network for HintedNet {
    fn name(&self) -> Name {
        Name::Nym
    }

    fn isolated(&self) -> Arc<dyn Network> {
        Arc::new(HintedNet {
            net: self.net.clone(),
            handle: self.handles.fetch_add(1, Ordering::Relaxed),
            handles: self.handles.clone(),
            heard: self.heard.clone(),
        })
    }

    fn bootstrap(&self) -> BoxFuture<Result<(), NetworkError>> {
        let net = self.net.clone();
        Box::pin(async move {
            sleep(&net, BOOT_HINT_MS).await;
            Ok(())
        })
    }

    fn bootstrap_events(&self) -> Events {
        Box::pin(NoEvents)
    }

    fn connect(
        &self,
        host: String,
        _port: u16,
    ) -> BoxFuture<Result<Box<dyn ByteStream>, NetworkError>> {
        self.hear("connect", &host);
        Box::pin(async { Err(NetworkError::new(Name::Nym, REFUSED_CODE, "refused")) })
    }

    fn expect(&self, host: &str) {
        self.hear("expect", host);
    }
}

fn boot_hints(canary: Option<&str>) -> Result<(), String> {
    for key in KEYS {
        let world = world(0, canary);
        let net = world.net();
        let heard = Heard::default();
        let network = HintedNet {
            net: net.clone(),
            handle: 0,
            handles: Arc::new(AtomicUsize::new(1)),
            heard: heard.clone(),
        };
        let worker = AnonRpcWorker::for_tests(Arc::new(network), Some(net.clone()), None);
        let call = async move {
            let request = Request::get("http://rpc.sim/");
            let request = match key {
                Some(key) => keyed(request, key),
                None => request,
            };
            worker.fetch(request).await.err()
        };
        world.block_on(call).map_err(|error| format!("{error:?}"))?;
        let heard = heard.lock().unwrap().clone();
        let hints: Vec<_> = heard
            .iter()
            .filter(|(what, ..)| *what == "expect")
            .collect();
        let served = heard.iter().find(|(what, ..)| *what == "connect");
        let ([(_, hinted, host)], Some((_, served, _))) = (&hints[..], served) else {
            return Err(format!("{key:?}: one hint before the call, not {heard:?}"));
        };
        if host != "rpc.sim" || hinted != served {
            return Err(format!(
                "{key:?}: the hint went to another handle: {heard:?}"
            ));
        }
    }
    Ok(())
}

#[test]
fn a_booting_network_hears_which_host_the_first_call_waits_for() {
    quiet_check(
        "boot hints",
        boot_hints,
        &[
            ("boot-hides-the-waiting-call", "one hint before the call"),
            (
                "boot-hint-ignores-the-key",
                "the hint went to another handle",
            ),
        ],
    );
}
