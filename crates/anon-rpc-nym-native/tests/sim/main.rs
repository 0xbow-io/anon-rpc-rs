#![expect(
    clippy::disallowed_types,
    reason = "the test reads the host model between the turns of its task"
)]

mod host;

use std::future::poll_fn;
use std::net::{IpAddr, Ipv4Addr, SocketAddr};
use std::path::Path;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::task::Poll;

use anon_rpc_nym::kind::Kind;
use anon_rpc_nym::mix::Cover;
use anon_rpc_nym::rng::Drbg;
use anon_rpc_nym::route::Topology;
use anon_rpc_nym_native::STREAMS_MAX;
use anon_rpc_nym_native::sim::{CANARIES, arm, directory_page, directory_pages};
use anon_rpc_nym_native::{Config, Directory, Dirs, Event, Failure, Fetched, Nym};
use anon_rpc_nym_sim::exit::Manner;
use anon_rpc_nym_sim::mixnet::{EXITS, Faults, GATEWAYS, Mixnet, gateway_host};
use anon_rpc_nym_sim::names::{MISSING, ONLY_V6, SILENT};
use channel::mpsc;
use http1::sim::{GzipShape, gzip_peer};
use poll_loop::sim::{SimListener, World};
use poll_loop::{BoxFuture, ByteStream, Net, NetError};
use tcpip::sim::peer::{content, serve_request};

use crate::host::{Gate, Host, gateway_address};

const SERVER: &str = "1.1.1.1";
const PAGES: SocketAddr = SocketAddr::new(IpAddr::V4(Ipv4Addr::new(10, 9, 0, 1)), 443);
const REFRESH_MS: u64 = 300_000;
const PAGE_SEEDS: u64 = 12;
const NAMED: &str = "rpc.test";
const SEEDS: u64 = 4;
const JITTER_MS: u64 = 20;
const JITTER_MS_HIGH: u64 = 600;
const KEYS_AT_ONCE: u32 = 5;
const CALLS_PER_KEY: u32 = 2;

type Gone = Arc<Mutex<Option<usize>>>;

#[derive(Clone)]
struct Slow {
    net: Arc<dyn Net>,
    takes_ms: Arc<Mutex<Option<u64>>>,
}

struct Known {
    topology: Arc<Topology>,
    gone: Gone,
    slow: Slow,
    asked: bool,
}

impl Directory for Known {
    fn fetch(mut self: Box<Self>) -> BoxFuture<(Box<dyn Directory>, Result<Fetched, Failure>)> {
        let mut topology = Topology::clone(&self.topology);
        if let Some(gone) = *self.gone.lock().expect("the gone gateway") {
            let gone = topology.gateways.remove(gone).identity;
            topology.exits.retain(|exit| exit.recipient.gateway != gone);
        }
        let takes_ms = *self.slow.takes_ms.lock().expect("the delay");
        let fetched = Fetched {
            topology: Arc::new(topology),
            again_ms: REFRESH_MS,
            aged: takes_ms.is_some() && !self.asked,
        };
        self.asked = true;
        Box::pin(async move {
            if let Some(takes_ms) = takes_ms.filter(|_| !fetched.aged) {
                let until = self.slow.net.now_ms() + takes_ms;
                let slept = self.slow.net.sleep_until_ms(until).await;
                slept.expect("the world runs");
            }
            (self as Box<dyn Directory>, Ok(fetched))
        })
    }
}

struct Untrusted;

impl Directory for Untrusted {
    fn fetch(self: Box<Self>) -> BoxFuture<(Box<dyn Directory>, Result<Fetched, Failure>)> {
        let failure = Failure::Nym {
            kind: Kind::DirectoryUntrusted,
            detail: "no two signers agree".to_owned(),
        };
        Box::pin(async move { (self as Box<dyn Directory>, Err(failure)) })
    }
}

#[derive(Clone)]
struct Case {
    net: Arc<dyn Net>,
    nym: Nym,
    start: Arc<dyn Fn() -> Nym + Send + Sync>,
    host: Arc<Mutex<Host>>,
    pages: Arc<SimListener>,
    gone: Gone,
    slow: Slow,
}

struct Scenario {
    name: &'static str,
    exits: [Manner; EXITS],
    down: &'static [usize],
    prepare: fn(&World),
    trusted: bool,
    cover: Cover,
    jitter_ms: u64,
    run: fn(Case) -> BoxFuture<Result<(), String>>,
}

const HONEST: [Manner; EXITS] = [Manner::Honest; EXITS];

fn wrong(what: impl std::fmt::Display) -> String {
    what.to_string()
}

async fn fetch(nym: &Nym, seed: u32, len: u32) -> Result<(), String> {
    fetch_from(nym, SERVER, seed, len).await
}

async fn fetch_from(nym: &Nym, server: &str, seed: u32, len: u32) -> Result<(), String> {
    let mut stream = nym.connect(server, 443).await.map_err(wrong)?;
    exchange(&mut stream, seed, len).await
}

async fn exchange(stream: &mut impl ByteStream, seed: u32, len: u32) -> Result<(), String> {
    let request = serve_request(len, 0, seed, 0);
    let mut rest = &request[..];
    while !rest.is_empty() {
        let wrote = poll_fn(|cx| stream.poll_write(cx, rest)).await;
        rest = &rest[wrote.map_err(wrong)?..];
    }
    let mut got = 0;
    let mut buf = [0u8; 4096];
    while got < len as usize {
        let read = poll_fn(|cx| stream.poll_read(cx, &mut buf)).await;
        let read = read.map_err(wrong)?;
        if read == 0 {
            return Err(format!("the stream ended after {got} bytes"));
        }
        for (index, byte) in buf[..read].iter().enumerate() {
            if *byte != content(seed, got + index) {
                return Err("the app read a byte the server never sent".to_owned());
            }
        }
        got += read;
    }
    Ok(())
}

async fn sleep(net: &Arc<dyn Net>, seconds: u64) {
    let until = net.now_ms() + seconds * 1_000;
    net.sleep_until_ms(until).await.expect("the world runs");
}

fn check(holds: bool, otherwise: impl Into<String>) -> Result<(), String> {
    if holds { Ok(()) } else { Err(otherwise.into()) }
}

fn serves(case: Case) -> BoxFuture<Result<(), String>> {
    Box::pin(async move {
        case.nym.bootstrap().await.map_err(wrong)?;
        fetch(&case.nym, 1, 4_000).await?;
        fetch(&case.nym, 2, 60_000).await?;
        case.nym.close().await;
        sleep(&case.net, 1).await;
        let host = case.host.lock().expect("the host");
        check(
            host.open_sessions() == 0,
            "a closed client keeps its session",
        )
    })
}

fn boots_past_silent_gateways(case: Case) -> BoxFuture<Result<(), String>> {
    Box::pin(async move {
        case.nym.bootstrap().await.map_err(wrong)?;
        let at_ms = case.net.now_ms();
        check(at_ms < 15_000, format!("ready after {at_ms} ms"))?;
        fetch(&case.nym, 1, 4_000).await
    })
}

fn leaves_bad_gateways(case: Case, gate: Gate, within_ms: u64) -> BoxFuture<Result<(), String>> {
    Box::pin(async move {
        case.host.lock().expect("the host").gates = [gate, Gate::Works, gate];
        case.nym.bootstrap().await.map_err(wrong)?;
        let at_ms = case.net.now_ms();
        check(at_ms < within_ms, format!("ready after {at_ms} ms"))?;
        fetch(&case.nym, 1, 4_000).await
    })
}

fn hedges_a_slow_dial(case: Case) -> BoxFuture<Result<(), String>> {
    Box::pin(async move {
        case.nym.bootstrap().await.map_err(wrong)?;
        let at_ms = case.net.now_ms();
        check(at_ms < 4_500, format!("ready after {at_ms} ms"))?;
        fetch(&case.nym, 1, 4_000).await
    })
}

fn links_before_the_directory(case: Case) -> BoxFuture<Result<(), String>> {
    Box::pin(async move {
        case.nym.bootstrap().await.map_err(wrong)?;
        case.nym.close().await;
        *case.slow.takes_ms.lock().expect("the delay") = Some(3_000);
        let started_ms = case.net.now_ms();
        let nym = (case.start)();
        nym.bootstrap().await.map_err(wrong)?;
        let sessions = &case.host.lock().expect("the host").sessions;
        let session = sessions.last().ok_or("no session")?;
        let linked_ms = session.began_ms - started_ms;
        check(linked_ms < 1_000, format!("dialed after {linked_ms} ms"))?;
        let mixed_ms = session.mixed_ms.ok_or("no packet arrived")? - started_ms;
        check(mixed_ms >= 3_000, format!("mixed after {mixed_ms} ms"))?;
        check(sessions.len() == 2, "the link was opened twice")
    })
}

fn boots_past_dead_exits(case: Case, within_ms: u64) -> BoxFuture<Result<(), String>> {
    Box::pin(async move {
        case.nym.bootstrap().await.map_err(wrong)?;
        let at_ms = case.net.now_ms();
        check(at_ms < within_ms, format!("ready after {at_ms} ms"))?;
        fetch(&case.nym, 1, 4_000).await
    })
}

fn retries_avoided_exits(case: Case) -> BoxFuture<Result<(), String>> {
    Box::pin(async move {
        check(case.nym.bootstrap().await.is_err(), "a dead exit answered")?;
        let waiting = case.nym.boot_waiting().await.and_then(|held| held.kind());
        let expected = Some(Kind::ExitUnavailable);
        check(
            waiting == expected,
            format!("the boot waits for {waiting:?}"),
        )?;
        for exit in &mut case.host.lock().expect("the host").mixnet.exits {
            exit.manner = Manner::Honest;
        }
        fetch(&case.nym, 1, 4_000).await
    })
}

fn isolates(case: Case) -> BoxFuture<Result<(), String>> {
    Box::pin(async move {
        let other = case.nym.isolated();
        fetch(&case.nym, 1, 4_000).await?;
        fetch(&other, 2, 4_000).await?;
        let host = case.host.lock().expect("the host");
        let mut clients: Vec<_> = host.sessions.iter().map(|held| held.model.client).collect();
        clients.sort_unstable();
        clients.dedup();
        check(clients.len() == 2, "two keys share one client")?;
        let first = host.sessions.first().map(|held| held.gateway);
        let same = host.sessions.iter().all(|held| Some(held.gateway) == first);
        check(same, "one install uses two gateways")
    })
}

fn keeps_its_choices(case: Case) -> BoxFuture<Result<(), String>> {
    Box::pin(async move {
        fetch(&case.nym, 1, 4_000).await?;
        case.nym.close().await;
        for _ in 0..4 {
            let again = (case.start)();
            again.bootstrap().await.map_err(wrong)?;
            again.close().await;
        }
        let host = case.host.lock().expect("the host");
        let mut used: Vec<_> = host.sessions.iter().map(|held| held.gateway).collect();
        used.dedup();
        check(
            used.len() == 1,
            format!("one install used gateways {used:?}"),
        )?;
        let mut clients: Vec<_> = host.sessions.iter().map(|held| held.model.client).collect();
        clients.sort_unstable();
        clients.dedup();
        check(clients.len() == 5, "a restarted client kept its identity")
    })
}

fn closes_when_idle(case: Case) -> BoxFuture<Result<(), String>> {
    Box::pin(async move {
        fetch(&case.nym, 1, 4_000).await?;
        sleep(&case.net, 60).await;
        let open = case.host.lock().expect("the host").open_sessions();
        check(open == 1, "the client closed before its idle time")?;
        sleep(&case.net, 40).await;
        let open = case.host.lock().expect("the host").open_sessions();
        check(open == 0, "an idle client keeps sending cover")?;
        fetch(&case.nym, 2, 4_000).await
    })
}

fn stays_up_when_busy(case: Case) -> BoxFuture<Result<(), String>> {
    Box::pin(async move {
        let held = case.nym.connect(SERVER, 443).await.map_err(wrong)?;
        for _ in 0..30 {
            sleep(&case.net, 10).await;
            let host = case.host.lock().expect("the host");
            let now = case.net.now_ms() * 1_000_000;
            let exits = host.mixnet.exits.iter();
            let heard = exits.map(|exit| exit.heard_data_at).max().unwrap_or(0);
            let quiet = now.saturating_sub(heard) / 1_000_000_000;
            check(quiet < 60, format!("the exit heard nothing for {quiet} s"))?;
        }
        drop(held);
        fetch(&case.nym, 2, 4_000).await
    })
}

fn limits_clients(case: Case) -> BoxFuture<Result<(), String>> {
    Box::pin(async move {
        let (second, third) = (case.nym.isolated(), case.nym.isolated());
        let first_held = case.nym.connect(SERVER, 443).await.map_err(wrong)?;
        let second_held = second.connect(SERVER, 443).await.map_err(wrong)?;
        let refused = third.connect(SERVER, 443).await.map(|_| ());
        let kind = refused.err().and_then(|failure| failure.kind());
        check(kind == Some(Kind::ClientLimit), format!("got {kind:?}"))?;
        drop(second_held);
        fetch(&third, 3, 4_000).await?;
        check(first_held.end_kind().is_none(), "a busy client was closed")
    })
}

fn shares_two_clients(case: Case) -> BoxFuture<Result<(), String>> {
    Box::pin(async move {
        let (sender, mut results) = mpsc::channel(KEYS_AT_ONCE * CALLS_PER_KEY);
        for key in 0..KEYS_AT_ONCE {
            let nym = case.nym.isolated();
            for call in 0..CALLS_PER_KEY {
                let (nym, mut sender) = (nym.clone(), sender.clone());
                let called = async move {
                    let got = fetch_from(&nym, NAMED, key * 8 + call, 2_000).await;
                    let _ = sender.send(got).await;
                };
                case.net.spawn(Box::pin(called)).map_err(wrong)?;
            }
        }
        for _ in 0..KEYS_AT_ONCE * CALLS_PER_KEY {
            results.recv().await.ok_or("a call vanished")??;
        }
        let dialed = case.host.lock().expect("the host").sessions.len();
        check(
            dialed <= KEYS_AT_ONCE as usize,
            format!("{KEYS_AT_ONCE} keys dialed {dialed} clients"),
        )
    })
}

fn takes_turns(case: Case) -> BoxFuture<Result<(), String>> {
    Box::pin(async move {
        let done = Arc::new(AtomicBool::new(false));
        let (sender, mut results) = mpsc::channel(KEYS_AT_ONCE);
        for key in 0..2 {
            let nym = case.nym.isolated();
            for call in 0..2 {
                let (nym, mut sender) = (nym.clone(), sender.clone());
                let done = Arc::clone(&done);
                let called = async move {
                    let mut got = Ok(());
                    while got.is_ok() && !done.load(Ordering::Relaxed) {
                        got = fetch(&nym, key * 8 + call, 30_000 + 9_000 * call).await;
                    }
                    let _ = sender.send(got).await;
                };
                case.net.spawn(Box::pin(called)).map_err(wrong)?;
            }
        }
        sleep(&case.net, 10).await;
        let late = fetch(&case.nym.isolated(), 40, 2_000).await;
        done.store(true, Ordering::Relaxed);
        for _ in 0..4 {
            results.recv().await.ok_or("a call vanished")??;
        }
        late
    })
}

fn boots_once_for_every_key(case: Case) -> BoxFuture<Result<(), String>> {
    Box::pin(async move {
        fetch(&case.nym, 1, 2_000).await?;
        let began_ms = case.net.now_ms();
        for _ in 0..8 {
            case.nym.isolated().bootstrap().await.map_err(wrong)?;
        }
        let took_ms = case.net.now_ms() - began_ms;
        check(took_ms < 100, format!("eight boots took {took_ms} ms"))?;
        let dialed = case.host.lock().expect("the host").sessions.len();
        check(dialed == 1, format!("the boots dialed {dialed} clients"))
    })
}

fn blocks_only_the_failed_key(case: Case) -> BoxFuture<Result<(), String>> {
    Box::pin(async move {
        fetch(&case.nym, 1, 2_000).await?;
        let held = case.nym.connect(SERVER, 443).await.map_err(wrong)?;
        let mut events = case.nym.events();
        let heard = poll_fn(|cx| Poll::Ready(events.poll_next(cx).is_ready())).await;
        check(!heard, "an event came before the failure")?;
        for exit in &mut case.host.lock().expect("the host").mixnet.exits {
            exit.manner = Manner::AcceptsThenDropsAll;
        }
        let refused = case.nym.isolated().connect(SERVER, 443).await;
        check(refused.is_err(), "a dead exit answered")?;
        let blocked = poll_fn(|cx| {
            // Bound: the event queue holds EVENTS_QUEUE_MAX.
            while let Poll::Ready(Some(event)) = events.poll_next(cx) {
                if let Event::Blocked(failure) = event {
                    return Poll::Ready(Some(failure));
                }
            }
            Poll::Ready(None)
        });
        let blocked = blocked.await.map(wrong);
        drop(held);
        check(
            blocked.is_none(),
            format!("every key is blocked: {blocked:?}"),
        )
    })
}

fn boots_ahead_of_the_next_key(case: Case) -> BoxFuture<Result<(), String>> {
    Box::pin(async move {
        for key in 0..6 {
            let nym = case.nym.isolated();
            let began_ms = case.net.now_ms();
            drop(nym.connect(NAMED, 443).await.map_err(wrong)?);
            let took_ms = case.net.now_ms() - began_ms;
            check(
                key < 2 || took_ms < 400,
                format!("key {key} waited {took_ms} ms"),
            )?;
            sleep(&case.net, 8).await;
            let open = case.host.lock().expect("the host").open_sessions();
            check(open <= 2, format!("{open} clients are open"))?;
        }
        sleep(&case.net, 180).await;
        let host = case.host.lock().expect("the host");
        check(host.open_sessions() == 0, "a spare client outlives its use")
    })
}

fn asks_a_silent_page_again(case: Case) -> BoxFuture<Result<(), String>> {
    Box::pin(async move {
        let began_ms = case.net.now_ms();
        let asked = directory_pages(&case.net, 11, 4).await?;
        let took_ms = case.net.now_ms() - began_ms;
        check(took_ms < 5_000, format!("eleven pages took {took_ms} ms"))?;
        check(asked == 12, format!("eleven pages took {asked} requests"))
    })
}

fn outlives_its_gateway(case: Case) -> BoxFuture<Result<(), String>> {
    Box::pin(async move {
        fetch(&case.nym, 1, 2_000).await?;
        let entry = case.host.lock().expect("the host").sessions[0].gateway;
        *case.gone.lock().expect("the gone gateway") = Some(entry);
        sleep(&case.net, REFRESH_MS / 1_000 - 10).await;
        while case.net.now_ms() < REFRESH_MS + 10_000 {
            let unseen = format!("at-{}.test", case.net.now_ms());
            drop(case.nym.connect(&unseen, 443).await.map_err(wrong)?);
        }
        let host = case.host.lock().expect("the host");
        let last = host.sessions.last().map(|held| held.gateway);
        check(last != Some(entry), "the client kept a gateway that left")
    })
}

async fn rested(nym: &Nym) -> Result<impl ByteStream, String> {
    let mut stream = nym.connect(SERVER, 443).await.map_err(wrong)?;
    check(stream.rest(), "a quiet stream cannot rest")?;
    Ok(stream)
}

fn rests_kept_streams(case: Case) -> BoxFuture<Result<(), String>> {
    Box::pin(async move {
        let mut first = rested(&case.nym).await?;
        let mut second = rested(&case.nym.isolated()).await?;
        let begun = case.net.now_ms();
        exchange(&mut first, 8, 4_000).await?;
        fetch(&case.nym.isolated(), 9, 4_000).await?;
        let waited = (case.net.now_ms() - begun) / 1_000;
        check(
            waited < 25,
            format!("a resting client held its place for {waited} s"),
        )?;
        let ended = poll_fn(|cx| Poll::Ready(first.poll_read(cx, &mut [0; 1]).is_ready())).await;
        check(!ended, "a client that woke was closed")?;
        let wrote = poll_fn(|cx| second.poll_write(cx, b"late")).await;
        check(
            wrote == Err(NetError::Unsent),
            format!("a write to a released stream gave {wrote:?}"),
        )?;
        check(first.rest(), "a stream cannot rest twice")?;
        sleep(&case.net, 100).await;
        let open = case.host.lock().expect("the host").open_sessions();
        check(
            open == 0,
            "a client with only resting streams keeps sending cover",
        )?;
        drop((first, second));
        fetch(&case.nym, 11, 4_000).await
    })
}

fn makes_room_for_streams(case: Case) -> BoxFuture<Result<(), String>> {
    Box::pin(async move {
        let mut kept = Vec::new();
        for _ in 0..STREAMS_MAX {
            kept.push(rested(&case.nym).await?);
        }
        fetch(&case.nym, 12, 4_000).await?;
        let last = kept.last_mut().ok_or("no stream")?;
        exchange(last, 13, 4_000)
            .await
            .map_err(|error| format!("the stream used last was closed: {error}"))
    })
}

fn lookups(case: &Case) -> (u32, u32) {
    let host = case.host.lock().expect("the host");
    let exits = host.mixnet.exits.iter();
    exits.fold((0, 0), |(connects, lookups), exit| {
        (connects + exit.connects, lookups + exit.lookups)
    })
}

fn finds_names(case: Case) -> BoxFuture<Result<(), String>> {
    Box::pin(async move {
        fetch_from(&case.nym, NAMED, 1, 4_000).await?;
        fetch_from(&case.nym, NAMED, 2, 4_000).await?;
        let (_, asked) = lookups(&case);
        check(asked == 1, format!("one name took {asked} lookups"))?;
        fetch_from(&case.nym, ONLY_V6, 3, 4_000).await?;
        let failed = case.nym.connect(MISSING, 443).await.map(|_| ());
        let kind = failed.err().and_then(|failure| failure.kind());
        let expected = Some(Kind::RemoteHostNotFound);
        check(kind == expected, format!("got {kind:?}"))
    })
}

fn boots_for_a_waiting_call(case: Case) -> BoxFuture<Result<(), String>> {
    Box::pin(async move {
        let call = case.nym.isolated();
        call.expect(NAMED);
        case.nym.bootstrap().await.map_err(wrong)?;
        fetch_from(&call, NAMED, 1, 4_000).await?;
        let (connects, asked) = lookups(&case);
        check(asked == 1, format!("the first call took {asked} lookups"))?;
        check(
            connects == 1,
            format!("the first call took {connects} exits"),
        )
    })
}

fn keeps_a_lookup_to_its_key(case: Case) -> BoxFuture<Result<(), String>> {
    Box::pin(async move {
        case.nym.isolated().expect(NAMED);
        case.nym.bootstrap().await.map_err(wrong)?;
        fetch(&case.nym.isolated(), 1, 4_000).await?;
        let (connects, _) = lookups(&case);
        check(connects == 2, "a key got a client that served another key")
    })
}

fn closes_during_a_lookup(case: Case) -> BoxFuture<Result<(), String>> {
    Box::pin(async move {
        case.nym.bootstrap().await.map_err(wrong)?;
        let mut dialing = case.nym.connect(SILENT, 443);
        for _ in 0..3 {
            let done = poll_fn(|cx| Poll::Ready(dialing.as_mut().poll(cx).is_ready())).await;
            check(!done, "a lookup nobody answered finished early")?;
            sleep(&case.net, 1).await;
        }
        case.nym.close().await;
        sleep(&case.net, 1).await;
        let open = case.host.lock().expect("the host").open_sessions();
        check(open == 0, "a closed client keeps its session")?;
        check(dialing.await.is_err(), "a closed client dialed")
    })
}

fn keeps_the_exit(case: Case) -> BoxFuture<Result<(), String>> {
    Box::pin(async move {
        fetch_from(&case.nym, NAMED, 1, 4_000).await?;
        let (connects, _) = lookups(&case);
        check(connects == 1, format!("one name took {connects} exits"))
    })
}

async fn send_page(stream: &mut dyn ByteStream, wire: &[u8]) -> Result<(), String> {
    let mut asked = Vec::new();
    let mut buf = [0u8; 1024];
    while !asked.ends_with(b"\r\n\r\n") {
        let read = poll_fn(|cx| stream.poll_read(cx, &mut buf)).await;
        let read = read.map_err(wrong)?;
        check(read > 0, "the client hung up before its request ended")?;
        asked.extend_from_slice(&buf[..read]);
    }
    let asked = String::from_utf8_lossy(&asked).to_ascii_lowercase();
    check(
        asked.contains("accept-encoding: gzip"),
        "pages travel uncompressed",
    )?;
    let head = format!(
        "HTTP/1.1 200 OK\r\ncontent-encoding: gzip\r\ntransfer-encoding: chunked\r\n\r\n{:x}\r\n",
        wire.len()
    );
    let bytes = [head.as_bytes(), wire, b"\r\n0\r\n\r\n"].concat();
    let mut rest = &bytes[..];
    while !rest.is_empty() {
        let wrote = poll_fn(|cx| stream.poll_write(cx, rest)).await;
        rest = &rest[wrote.map_err(wrong)?..];
    }
    Ok(())
}

fn reads_compressed_pages(case: Case) -> BoxFuture<Result<(), String>> {
    Box::pin(async move {
        let shapes = [
            GzipShape::Whole,
            GzipShape::Members,
            GzipShape::Truncated,
            GzipShape::Corrupt,
            GzipShape::Bomb,
        ];
        for seed in 0..PAGE_SEEDS {
            for shape in shapes {
                let peer = gzip_peer(shape, seed);
                let (pages, wire) = (Arc::clone(&case.pages), peer.wire);
                let serving = async move {
                    let accepted = poll_fn(|cx| pages.poll_accept(cx)).await;
                    if let Ok(mut stream) = accepted {
                        let _ = send_page(&mut *stream, &wire).await;
                        let _ = poll_fn(|cx| stream.poll_read(cx, &mut [0; 1])).await;
                    }
                };
                case.net.spawn(Box::pin(serving)).map_err(wrong)?;
                let stream = case.net.connect(PAGES).await.map_err(wrong)?;
                let page = directory_page(stream).await;
                let good = matches!(shape, GzipShape::Whole | GzipShape::Members);
                let expected = good.then_some(peer.payload);
                check(page == expected, format!("a {shape:?} page was misread"))?;
            }
        }
        Ok(())
    })
}

fn no_gateway(case: Case) -> BoxFuture<Result<(), String>> {
    Box::pin(async move {
        let failed = case.nym.connect(SERVER, 443).await.map(|_| ());
        let kind = failed.err().and_then(|failure| failure.kind());
        let expected = Some(Kind::GatewayUnavailable);
        check(kind == expected, format!("got {kind:?}"))
    })
}

fn untrusted(case: Case) -> BoxFuture<Result<(), String>> {
    Box::pin(async move {
        let failed = case.nym.connect(SERVER, 443).await.map(|_| ());
        let kind = failed.err().and_then(|failure| failure.kind());
        let expected = Some(Kind::DirectoryUntrusted);
        check(kind == expected, format!("got {kind:?}"))?;
        let host = case.host.lock().expect("the host");
        check(host.sessions.is_empty(), "a gateway was dialed anyway")
    })
}

const SCENARIOS: &[Scenario] = &[
    Scenario {
        name: "serves",
        exits: HONEST,
        down: &[],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Full,
        jitter_ms: JITTER_MS,
        run: serves,
    },
    Scenario {
        name: "dead exits",
        exits: [
            Manner::AcceptsThenDropsAll,
            Manner::Honest,
            Manner::AcceptsThenDropsAll,
        ],
        down: &[],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Full,
        jitter_ms: JITTER_MS,
        run: |case| boots_past_dead_exits(case, 5_000),
    },
    Scenario {
        name: "dead exits and late packets",
        exits: [
            Manner::AcceptsThenDropsAll,
            Manner::Honest,
            Manner::AcceptsThenDropsAll,
        ],
        down: &[],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Full,
        jitter_ms: JITTER_MS_HIGH,
        run: |case| boots_past_dead_exits(case, 25_000),
    },
    Scenario {
        name: "slow exits",
        exits: [Manner::LosesTwoLookups; EXITS],
        down: &[],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Full,
        jitter_ms: JITTER_MS,
        run: |case| boots_past_dead_exits(case, 8_000),
    },
    Scenario {
        name: "every exit dead, then back",
        exits: [Manner::AcceptsThenDropsAll; EXITS],
        down: &[],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Full,
        jitter_ms: JITTER_MS,
        run: retries_avoided_exits,
    },
    Scenario {
        name: "isolation",
        exits: HONEST,
        down: &[],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Full,
        jitter_ms: JITTER_MS,
        run: isolates,
    },
    Scenario {
        name: "restarts",
        exits: HONEST,
        down: &[],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Full,
        jitter_ms: JITTER_MS,
        run: keeps_its_choices,
    },
    Scenario {
        name: "expired directory",
        exits: HONEST,
        down: &[],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Full,
        jitter_ms: JITTER_MS,
        run: links_before_the_directory,
    },
    Scenario {
        name: "idle",
        exits: HONEST,
        down: &[],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Reduced,
        jitter_ms: JITTER_MS,
        run: closes_when_idle,
    },
    Scenario {
        name: "busy and quiet",
        exits: HONEST,
        down: &[],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Reduced,
        jitter_ms: JITTER_MS,
        run: stays_up_when_busy,
    },
    Scenario {
        name: "client limit",
        exits: HONEST,
        down: &[],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Reduced,
        jitter_ms: JITTER_MS,
        run: limits_clients,
    },
    Scenario {
        name: "kept streams",
        exits: HONEST,
        down: &[],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Reduced,
        jitter_ms: JITTER_MS,
        run: rests_kept_streams,
    },
    Scenario {
        name: "full of kept streams",
        exits: HONEST,
        down: &[],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Reduced,
        jitter_ms: JITTER_MS,
        run: makes_room_for_streams,
    },
    Scenario {
        name: "names",
        exits: HONEST,
        down: &[],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Full,
        jitter_ms: JITTER_MS,
        run: finds_names,
    },
    Scenario {
        name: "call during boot",
        exits: HONEST,
        down: &[],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Full,
        jitter_ms: JITTER_MS,
        run: boots_for_a_waiting_call,
    },
    Scenario {
        name: "another key after boot",
        exits: HONEST,
        down: &[],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Full,
        jitter_ms: JITTER_MS,
        run: keeps_a_lookup_to_its_key,
    },
    Scenario {
        name: "closed during a lookup",
        exits: HONEST,
        down: &[],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Full,
        jitter_ms: JITTER_MS,
        run: closes_during_a_lookup,
    },
    Scenario {
        name: "first lookup lost",
        exits: [Manner::LosesFirstLookup; EXITS],
        down: &[],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Full,
        jitter_ms: JITTER_MS,
        run: keeps_the_exit,
    },
    Scenario {
        name: "forged answers",
        exits: [Manner::ForgesLookupFirst; EXITS],
        down: &[],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Full,
        jitter_ms: JITTER_MS,
        run: keeps_the_exit,
    },
    Scenario {
        name: "answers from a stranger",
        exits: [Manner::StrangerAnswersFirst; EXITS],
        down: &[],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Full,
        jitter_ms: JITTER_MS,
        run: keeps_the_exit,
    },
    Scenario {
        name: "two gateways down",
        exits: HONEST,
        down: &[0, 2],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Full,
        jitter_ms: JITTER_MS,
        run: serves,
    },
    Scenario {
        name: "two gateways silent",
        exits: HONEST,
        down: &[],
        prepare: |world| {
            for gateway in [0, 2] {
                let silent = world.black_hole(gateway_address(gateway));
                silent.expect("room for an address");
            }
        },
        trusted: true,
        cover: Cover::Full,
        jitter_ms: JITTER_MS,
        run: boots_past_silent_gateways,
    },
    Scenario {
        name: "two gateways lose packets",
        exits: HONEST,
        down: &[],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Full,
        jitter_ms: JITTER_MS,
        run: |case| leaves_bad_gateways(case, Gate::Loses, 20_000),
    },
    Scenario {
        name: "two gateways hang up",
        exits: HONEST,
        down: &[],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Full,
        jitter_ms: JITTER_MS,
        run: |case| leaves_bad_gateways(case, Gate::HangsUp, 8_000),
    },
    Scenario {
        name: "silent first address",
        exits: HONEST,
        down: &[],
        prepare: |world| {
            let silent = SocketAddr::from(([203, 0, 113, 99], 9000));
            world.black_hole(silent).expect("room for an address");
            for gateway in 0..GATEWAYS {
                let answers = gateway_address(gateway).ip();
                let named = world.name(&gateway_host(gateway), &[silent.ip(), answers]);
                named.expect("room for a name");
            }
        },
        trusted: true,
        cover: Cover::Full,
        jitter_ms: JITTER_MS,
        run: hedges_a_slow_dial,
    },
    Scenario {
        name: "every gateway down",
        exits: HONEST,
        down: &[0, 1, 2],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Full,
        jitter_ms: JITTER_MS,
        run: no_gateway,
    },
    Scenario {
        name: "more keys than clients",
        exits: HONEST,
        down: &[],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Full,
        jitter_ms: JITTER_MS,
        run: shares_two_clients,
    },
    Scenario {
        name: "boots of many keys",
        exits: HONEST,
        down: &[],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Full,
        jitter_ms: JITTER_MS,
        run: boots_once_for_every_key,
    },
    Scenario {
        name: "one key after another",
        exits: HONEST,
        down: &[],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Full,
        jitter_ms: JITTER_MS,
        run: boots_ahead_of_the_next_key,
    },
    Scenario {
        name: "silent directory page",
        exits: HONEST,
        down: &[],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Full,
        jitter_ms: JITTER_MS,
        run: asks_a_silent_page_again,
    },
    Scenario {
        name: "one key fails",
        exits: HONEST,
        down: &[],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Full,
        jitter_ms: JITTER_MS,
        run: blocks_only_the_failed_key,
    },
    Scenario {
        name: "busy keys take turns",
        exits: HONEST,
        down: &[],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Full,
        jitter_ms: JITTER_MS,
        run: takes_turns,
    },
    Scenario {
        name: "gateway leaves during a call",
        exits: HONEST,
        down: &[],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Full,
        jitter_ms: JITTER_MS,
        run: outlives_its_gateway,
    },
    Scenario {
        name: "compressed directory pages",
        exits: HONEST,
        down: &[],
        prepare: |_| {},
        trusted: true,
        cover: Cover::Full,
        jitter_ms: JITTER_MS,
        run: reads_compressed_pages,
    },
    Scenario {
        name: "untrusted directory",
        exits: HONEST,
        down: &[],
        prepare: |_| {},
        trusted: false,
        cover: Cover::Full,
        jitter_ms: JITTER_MS,
        run: untrusted,
    },
];

const CAUGHT_BY: &[(&str, &str)] = &[
    ("avoided-exits-lost", "every exit dead, then back"),
    ("boot-ignores-the-waiting-call", "call during boot"),
    ("booting-client-evicted", "more keys than clients"),
    ("busy-key-keeps-its-client", "busy keys take turns"),
    ("routed-call-loses-its-client", "more keys than clients"),
    ("busy-client-evicted", "client limit"),
    ("choices-forgotten", "restarts"),
    ("closed-client-lingers", "closed during a lookup"),
    ("dead-exit-waits-for-boot", "dead exits"),
    ("patience-never-grows", "slow exits"),
    (
        "dead-exit-waits-for-slow-acks",
        "dead exits and late packets",
    ),
    (
        "directory-page-stays-compressed",
        "compressed directory pages",
    ),
    ("dial-unbounded", "two gateways silent"),
    ("silent-gateway-dialed-again", "two gateways silent"),
    ("slow-dial-never-hedged", "silent first address"),
    ("directory-page-unbounded", "compressed directory pages"),
    (
        "ended-client-fails-the-call",
        "gateway leaves during a call",
    ),
    ("each-boot-dials", "boots of many keys"),
    ("new-key-waits-for-a-client", "one key after another"),
    ("slow-page-asked-once", "silent directory page"),
    ("one-failed-client-blocks-all", "one key fails"),
    ("failed-gateway-kept", "two gateways down"),
    ("finished-pings-kept", "busy and quiet"),
    ("idle-client-kept", "idle"),
    ("isolation-merged", "isolation"),
    ("looked-up-client-goes-to-any-key", "another key after boot"),
    ("link-waits-for-the-directory", "expired directory"),
    ("lossy-gateway-kept", "two gateways lose packets"),
    ("redials-forgotten-at-once", "two gateways hang up"),
    ("lookup-any-answer", "forged answers"),
    ("lookup-from-anyone", "answers from a stranger"),
    ("lookup-never-retried", "first lookup lost"),
    ("probe-ignores-host", "names"),
    ("resting-stream-stays-busy", "kept streams"),
    ("released-stream-reads-as-ended", "kept streams"),
];

fn run(scenario: &Scenario, seed: u64, armed: Option<&'static str>) -> (Result<(), String>, u64) {
    arm(armed);
    let world = World::new(seed);
    let direct = SocketAddr::new(SERVER.parse().expect("an address"), 443);
    let trap = world.listen(direct).expect("a free address");
    let pages = Arc::new(world.listen(PAGES).expect("a free address"));
    let mut key = [3u8; 32];
    key[..8].copy_from_slice(&seed.to_le_bytes());
    let mut rng = Drbg::new(&key);
    let faults = Faults {
        jitter_ms: scenario.jitter_ms,
        ..Faults::default()
    };
    let mixnet = Mixnet::new(&mut rng, direct, scenario.exits, faults);
    let topology = Arc::clone(&mixnet.topology);
    let host = Host::start(&world, mixnet, &mut rng, scenario.down);
    (scenario.prepare)(&world);
    let tls = tls_stream::TlsConfig::mozilla().expect("roots");
    let config = Config {
        clients_max: 2,
        cover: scenario.cover,
    };
    let (net, trusted) = (world.net(), scenario.trusted);
    let gone = Gone::default();
    let leaving = Arc::clone(&gone);
    let slow = Slow {
        net: world.net(),
        takes_ms: Arc::default(),
    };
    let slowed = slow.clone();
    let start = move || {
        let (net, tls) = (Arc::clone(&net), Arc::clone(&tls));
        let dirs = Dirs::under(Path::new("data"), Path::new("cache"));
        let nym = if trusted {
            let known = Known {
                topology: Arc::clone(&topology),
                gone: Arc::clone(&leaving),
                slow: slowed.clone(),
                asked: false,
            };
            Nym::start_with(net, tls, config, dirs, known)
        } else {
            Nym::start_with(net, tls, config, dirs, Untrusted)
        };
        nym.expect("a client")
    };
    let case = Case {
        net: world.net(),
        nym: start(),
        start: Arc::new(start),
        host,
        pages,
        gone,
        slow,
    };
    let ran = world.block_on((scenario.run)(case));
    let ran = ran.map_err(wrong).and_then(|ran| ran);
    let leaked = world.block_on(poll_fn(|cx| Poll::Ready(trap.poll_accept(cx).is_ready())));
    arm(None);
    let ran = ran.and(check(!leaked.unwrap_or(true), "a request went direct"));
    (ran, world.digest())
}

fn sweep(scenario: &'static Scenario, armed: Option<&'static str>) -> Vec<String> {
    let seeds = std::thread::scope(|scope| {
        let runs: Vec<_> = (0..SEEDS)
            .map(|seed| scope.spawn(move || (seed, run(scenario, seed, armed).0)))
            .collect();
        let runs = runs
            .into_iter()
            .map(|run| run.join().expect("no run panics"));
        runs.collect::<Vec<_>>()
    });
    let failed = seeds
        .into_iter()
        .filter_map(|(seed, ran)| Some((seed, ran.err()?)));
    failed
        .map(|(seed, reason)| format!("{} seed {seed}: {reason}", scenario.name))
        .collect()
}

#[test]
fn every_scenario_holds() {
    let failures: Vec<_> = SCENARIOS.iter().flat_map(|one| sweep(one, None)).collect();
    assert!(failures.is_empty(), "{failures:#?}");
}

#[test]
fn the_same_seed_gives_the_same_run() {
    let scenario = &SCENARIOS[0];
    assert_eq!(run(scenario, 5, None), run(scenario, 5, None));
}

#[test]
fn every_canary_is_caught() {
    let catch = |canary: &'static str| {
        let (_, by) = CAUGHT_BY.iter().find(|(name, _)| *name == canary)?;
        let scenario = SCENARIOS.iter().find(|one| one.name == *by)?;
        (0..SEEDS).find_map(|seed| run(scenario, seed, Some(canary)).0.err())
    };
    let missed: Vec<_> = std::thread::scope(|scope| {
        let runs: Vec<_> = CANARIES
            .iter()
            .map(|canary| (canary.name, scope.spawn(move || catch(canary.name))))
            .collect();
        let caught = runs
            .into_iter()
            .map(|(name, run)| (name, run.join().expect("no run panics")));
        let missed = caught.filter_map(|(name, caught)| {
            println!("{name}: {caught:?}");
            caught.is_none().then_some(name)
        });
        missed.collect()
    });
    assert!(missed.is_empty(), "no scenario catches {missed:?}");
}
