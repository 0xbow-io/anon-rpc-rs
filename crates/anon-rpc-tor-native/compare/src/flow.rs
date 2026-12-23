use std::future::{Future, poll_fn};
use std::pin::Pin;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll, Waker};
use std::time::Instant;

use crate::http::{self, Framing};

pub const RPC_HOSTS: &[&str] = &[
    "ethereum-rpc.publicnode.com",
    "eth.drpc.org",
    "eth.llamarpc.com",
];
pub const RPC_PORT: u16 = 443;
const CHAIN_ID_BODY: &str = r#"{"jsonrpc":"2.0","id":1,"method":"eth_chainId","params":[]}"#;
const MAINNET: &str = r#""result":"0x1""#;
pub const BURST_HOST: &str = "one.one.one.one";
const BURST_PATH: &str = "/cdn-cgi/trace";
const TRACE_MARK: &str = "ip=";
const LATER_CALLS: usize = 5;
const LATER_CALLS_MAX: usize = 1_000;
const BURST_CALLS_MAX: usize = 1_000;
const READS_MAX: usize = 1_000_000;
const TOO_MANY_REQUESTS: u16 = 429;

pub type BoxFut<T> = Pin<Box<dyn Future<Output = T> + Send + 'static>>;

pub trait Wire: Send + Unpin {
    fn poll_read(&mut self, cx: &mut Context<'_>, buf: &mut [u8]) -> Poll<Result<usize, String>>;
    fn poll_write(&mut self, cx: &mut Context<'_>, buf: &[u8]) -> Poll<Result<usize, String>>;
    fn poll_flush(&mut self, cx: &mut Context<'_>) -> Poll<Result<(), String>>;
}

pub struct Opened {
    pub wire: Box<dyn Wire>,
    pub connect_ms: u128,
    pub tls_ms: u128,
}

pub type Opener = Arc<dyn Fn(&'static str) -> BoxFut<Result<Opened, String>> + Send + Sync>;
pub type Spawner = Arc<dyn Fn(BoxFut<()>) + Send + Sync>;

pub struct Engine {
    pub name: &'static str,
    pub session: Opener,
    pub keyed: Opener,
    pub spawn: Spawner,
}

pub struct Flow {
    pub first_ms: u128,
    pub later_ms: Vec<u128>,
    pub keyed_ms: u128,
    pub burst_ms: u128,
    pub burst_ok: usize,
    pub burst_failed: usize,
    pub burst_429: usize,
}

static PHASES: Mutex<Vec<String>> = Mutex::new(Vec::new());

pub fn phases() -> Vec<String> {
    std::mem::take(&mut *PHASES.lock().unwrap())
}

pub fn unix_ms() -> u128 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |since| since.as_millis())
}

fn env_count(name: &str, default: usize, max: usize) -> usize {
    std::env::var(name)
        .ok()
        .and_then(|text| text.parse().ok())
        .map_or(default, |count: usize| count.min(max))
}

pub fn later_calls() -> usize {
    env_count("COMPARE_REPEATS", LATER_CALLS, LATER_CALLS_MAX).max(1)
}

pub fn burst_calls() -> usize {
    env_count("COMPARE_BURST", 0, BURST_CALLS_MAX)
}

pub fn burst_concurrency() -> usize {
    env_count("COMPARE_BURST_CONCURRENCY", burst_calls(), BURST_CALLS_MAX).max(1)
}

struct Slot {
    host: &'static str,
    wire: Box<dyn Wire>,
}

struct Record {
    label: String,
    host: &'static str,
    reused: bool,
    connect_ms: u128,
    tls_ms: u128,
    first_byte_ms: u128,
    end_ms: u128,
    start_unix_ms: u128,
    status: u16,
    fallbacks: usize,
    error: Option<String>,
}

fn record(engine: &str, rec: &Record) {
    let line = format!(
        "{{\"engine\":\"{engine}\",\"call\":\"{}\",\"host\":\"{}\",\"reused\":{},\"connect_ms\":{},\"tls_ms\":{},\"first_byte_ms\":{},\"end_ms\":{},\"start_unix_ms\":{},\"status\":{},\"fallbacks\":{},\"error\":{:?}}}",
        rec.label,
        rec.host,
        rec.reused,
        rec.connect_ms,
        rec.tls_ms,
        rec.first_byte_ms,
        rec.end_ms,
        rec.start_unix_ms,
        rec.status,
        rec.fallbacks,
        rec.error.clone().unwrap_or_default()
    );
    PHASES.lock().unwrap().push(line);
}

async fn exchange(
    wire: &mut dyn Wire,
    host: &str,
    started: Instant,
) -> Result<(u16, bool, u128), String> {
    let (bytes, mark) = if host == BURST_HOST {
        (http::get(host, BURST_PATH), TRACE_MARK)
    } else {
        (http::request(host, CHAIN_ID_BODY), MAINNET)
    };
    let bytes = bytes.into_bytes();
    let mut at = 0;
    // Bound: each turn writes at least one byte or returns the error.
    while at < bytes.len() {
        let wrote = poll_fn(|cx| wire.poll_write(cx, &bytes[at..])).await?;
        if wrote == 0 {
            return Err(String::from("write returned zero"));
        }
        at += wrote;
    }
    poll_fn(|cx| wire.poll_flush(cx)).await?;
    let mut answer = Vec::new();
    let mut buf = vec![0_u8; 16 * 1024];
    let mut first_byte_ms = 0;
    for _ in 0..READS_MAX {
        let read = poll_fn(|cx| wire.poll_read(cx, &mut buf)).await?;
        if first_byte_ms == 0 {
            first_byte_ms = started.elapsed().as_millis();
        }
        answer.extend_from_slice(&buf[..read]);
        match http::frame(&answer, read == 0) {
            Framing::Partial => {}
            Framing::Bad(error) => return Err(error),
            Framing::Done(response) => {
                if response.status == 200 && !String::from_utf8_lossy(&response.body).contains(mark)
                {
                    return Err(String::from("answer is not mainnet"));
                }
                return Ok((response.status, response.close, first_byte_ms));
            }
        }
    }
    Err(String::from("too many reads"))
}

async fn on_host(
    engine: &Engine,
    open: &Opener,
    host: &'static str,
    slot: &mut Option<Slot>,
    rec: &mut Record,
    started: Instant,
) -> Result<(), String> {
    let mut wire = match slot.take() {
        Some(kept) if kept.host == host => {
            rec.reused = true;
            kept.wire
        }
        _ => {
            rec.reused = false;
            let opened = open(host).await?;
            rec.connect_ms = opened.connect_ms;
            rec.tls_ms = opened.tls_ms;
            opened.wire
        }
    };
    let (status, close, first_byte_ms) = exchange(wire.as_mut(), host, started).await?;
    rec.status = status;
    rec.first_byte_ms = first_byte_ms;
    if !close {
        *slot = Some(Slot { host, wire });
    }
    if status != 200 {
        return Err(format!("{} status {status}", engine.name));
    }
    Ok(())
}

async fn call(
    engine: &Engine,
    open: &Opener,
    label: String,
    hosts: &[&'static str],
    slot: &mut Option<Slot>,
) -> Record {
    let started = Instant::now();
    let mut rec = Record {
        label,
        host: hosts[0],
        reused: false,
        connect_ms: 0,
        tls_ms: 0,
        first_byte_ms: 0,
        end_ms: 0,
        start_unix_ms: unix_ms(),
        status: 0,
        fallbacks: 0,
        error: None,
    };
    let mut errors = Vec::new();
    let order = slot
        .as_ref()
        .map(|kept| kept.host)
        .into_iter()
        .chain(hosts.iter().copied());
    for host in order.take(hosts.len() + 1) {
        rec.host = host;
        rec.status = 0;
        match on_host(engine, open, host, slot, &mut rec, started).await {
            Ok(()) => {
                rec.fallbacks = errors.len();
                errors.clear();
                break;
            }
            Err(error) => errors.push(format!("{host}: {error}")),
        }
        if rec.status == TOO_MANY_REQUESTS {
            break;
        }
    }
    rec.end_ms = started.elapsed().as_millis();
    if !errors.is_empty() {
        rec.error = Some(errors.join("; "));
    }
    record(engine.name, &rec);
    rec
}

struct Done {
    left: usize,
    ok: usize,
    failed: usize,
    limited: usize,
    last_ms: u128,
    waker: Option<Waker>,
}

fn burst(engine: &Arc<Engine>, started: Instant) -> Arc<Mutex<Done>> {
    let calls = burst_calls();
    let done = Arc::new(Mutex::new(Done {
        left: calls,
        ok: 0,
        failed: 0,
        limited: 0,
        last_ms: 0,
        waker: None,
    }));
    let next = Arc::new(AtomicUsize::new(0));
    for _ in 0..burst_concurrency().min(calls) {
        let spawn = Arc::clone(&engine.spawn);
        let (engine, done, next) = (Arc::clone(engine), Arc::clone(&done), Arc::clone(&next));
        let hosts = [BURST_HOST];
        spawn(Box::pin(async move {
            let mut slot = None;
            for _ in 0..calls {
                let at = next.fetch_add(1, Ordering::Relaxed);
                if at >= calls {
                    return;
                }
                let rec = call(
                    &engine,
                    &engine.session,
                    format!("burst{}", at + 1),
                    &hosts,
                    &mut slot,
                )
                .await;
                let mut done = done.lock().unwrap();
                done.left -= 1;
                if rec.error.is_none() {
                    done.ok += 1;
                } else {
                    done.failed += 1;
                }
                if rec.status == TOO_MANY_REQUESTS {
                    done.limited += 1;
                }
                done.last_ms = started.elapsed().as_millis();
                if done.left == 0
                    && let Some(waker) = done.waker.take()
                {
                    waker.wake();
                }
            }
        }));
    }
    done
}

fn wait_done(done: &Arc<Mutex<Done>>) -> impl Future<Output = ()> + '_ {
    poll_fn(move |cx| {
        let mut done = done.lock().unwrap();
        if done.left == 0 {
            return Poll::Ready(());
        }
        done.waker = Some(cx.waker().clone());
        Poll::Pending
    })
}

pub async fn session(engine: Arc<Engine>) -> Result<Flow, String> {
    let mut slot = None;
    let first = call(
        &engine,
        &engine.session,
        String::from("first"),
        RPC_HOSTS,
        &mut slot,
    )
    .await;
    if let Some(error) = first.error {
        return Err(error);
    }
    crate::mark("first");
    let started = Instant::now();
    let done = burst(&engine, started);
    let mut later_ms = Vec::new();
    for at in 0..later_calls() {
        let rec = call(
            &engine,
            &engine.session,
            format!("later{}", at + 1),
            RPC_HOSTS,
            &mut slot,
        )
        .await;
        if let Some(error) = rec.error {
            return Err(error);
        }
        later_ms.push(rec.end_ms);
    }
    crate::mark("later");
    wait_done(&done).await;
    crate::mark("burst");
    drop(slot);
    let mut keyed_slot = None;
    let keyed = call(
        &engine,
        &engine.keyed,
        String::from("keyed"),
        RPC_HOSTS,
        &mut keyed_slot,
    )
    .await;
    if let Some(error) = keyed.error {
        return Err(error);
    }
    let done = done.lock().unwrap();
    Ok(Flow {
        first_ms: first.end_ms,
        later_ms,
        keyed_ms: keyed.end_ms,
        burst_ms: done.last_ms,
        burst_ok: done.ok,
        burst_failed: done.failed,
        burst_429: done.limited,
    })
}
