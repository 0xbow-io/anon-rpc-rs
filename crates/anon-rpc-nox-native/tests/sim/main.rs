#![expect(
    clippy::disallowed_types,
    reason = "the test steps the mixnet model between the turns of its tasks"
)]

use std::collections::BTreeMap;
use std::future::{Future, poll_fn};
use std::net::{IpAddr, Ipv4Addr, SocketAddr};
use std::path::Path;
use std::pin::pin;
use std::sync::{Arc, Mutex};
use std::task::Poll;

use anon_rpc_nox::client::TUNNELS_MAX;
use anon_rpc_nox::client::{Purpose, Request};
use anon_rpc_nox::directory::Directory;
use anon_rpc_nox::kind::{Error, Kind};
use anon_rpc_nox::rng::Drbg;
use anon_rpc_nox::sim::DRIVER_CANARIES;
use anon_rpc_nox::topology::LAYER_EXIT;
use anon_rpc_nox_native::sim::{CANARIES, PlainGateway, arm, polls};
use anon_rpc_nox_native::{
    Config, Delivered, Dirs, Failure, Nox, REFRESH_RETRY_MS, REFRESH_S, REST_MS_MAX, Transport,
};
use anon_rpc_nox_sim::directory::{Case as DirectoryCase, NOW_S, fetch_at};
use anon_rpc_nox_sim::members::{member, members, rekey};
use anon_rpc_nox_sim::server::{client_hello, frame, frame_reply, hello_reply};
use anon_rpc_nox_sim::world::{Faults, Reply, World as Mixnet};
use channel::{mpsc, oneshot};
use poll_loop::sim::{SimListener, World};
use poll_loop::{BoxFuture, ByteStream, Net};

const SEEDS: u64 = 6;
const TARGET: &str = "rpc.example.org";
const TICK_MS: u64 = 5;
const EXCHANGE_MS: u64 = 90_000;
const FAILED_EXITS_KEY: &str = "failed-exits";
const QUIET_MS: u64 = 300_000;
const FILL_MS: u64 = 120_000;
const SLOW_REPLY_LEN: u32 = 3 << 20;
const QUIET_WAKES_MAX: u64 = 100;
const VERIFY_LAG_S: u64 = 20;
const BOOT_WAITERS: usize = 64;
const SLOW_FETCH_MS: u64 = 5_000;
const STUCK_FETCH_MS: u64 = 60_000;
const USABLE_MS: u64 = 3_600_000;
const AWAY_MS: u64 = 4 * 3_600_000;
const NEW_MEMBER_INDEX: usize = 100;
const KICKS_MAX: u32 = 4;
const STEADY_CALLS: u32 = 16;
const CALL_GAP_MS: u64 = 20;
const GATEWAY: SocketAddr = SocketAddr::new(IpAddr::V4(Ipv4Addr::new(10, 9, 0, 1)), 443);
const POSTS: u64 = 40;
const POSTS_TOGETHER_MAX: u64 = 9;
const POST_BYTES: u64 = 40_000;
const POST_MS_MAX: u64 = 20_000;
const ANSWERS_PER_CONNECTION_MAX: u64 = 5;
const REGISTRY_MS: u64 = 100;
const CROWD_MS_MAX: u64 = 1_200;
const BURST_TUNNELS: usize = 8;
const BURST_DIALS_MAX: usize = 3;
const SLOW_TUNNELS: u32 = 10;
const HALF_FRAME: usize = 10;
const PROMPT_MS: u64 = 5_000;
const CLAIMS_STEADY_MAX: usize = 2;
const LINK_TUNNELS: u32 = 4;
const LINK_DOWN_MS: u64 = 6_000;
const LINK_STALL_MS: u64 = 12_000;
const BUSY_ROUNDS: u32 = 4;
const BUSY_REPLY_LEN: u32 = 9_000;
const CROWD_REPLY_LEN: u32 = 200_000;
const CROWD_FLAPS: u32 = 12;
const CROWD_FLAP_GAP_MS: u64 = 400;
const LINK_FLAP_MS: u64 = 50;
const LINK_BACK_MS_MAX: u64 = 3_000;
const DROP_DIALS_MAX: usize = 50;
const FLAP_MS_MAX: u64 = 1_400;
const LINK_GONE_MS_MAX: u64 = 25_000;
const LINK_REFUSAL_MS: u64 = 5;
const LINK_LEAD_MS: u64 = 60;

#[derive(Clone, Copy, Default)]
struct Link {
    down_until_ms: u64,
    stalled_until_ms: u64,
}

#[derive(Clone, Copy)]
struct Limit {
    per_s: u64,
    burst: u64,
}

#[derive(Default)]
struct Spent {
    thousandths: u64,
    at_ms: u64,
}

struct Shared {
    limit: Option<Limit>,
    spent: BTreeMap<String, Spent>,
    refused: usize,
    packets: usize,
    link: Link,
    cuts: Vec<oneshot::Sender<()>>,
    mixnet: Mixnet,
    waiters: Vec<(u64, oneshot::Sender<Reply>)>,
    next: u64,
    stop: bool,
    fetches: u64,
    registry_confirms: bool,
    dials: usize,
    fetch_delay_ms: u64,
    directory_down: bool,
    rng: Drbg,
    kick: mpsc::Sender<()>,
}

#[derive(Clone)]
struct Sim {
    net: Arc<dyn Net>,
    shared: Arc<Mutex<Shared>>,
}

impl Transport for Sim {
    type Conn = ();

    fn directory(
        &mut self,
        early: Option<oneshot::Sender<Directory>>,
    ) -> BoxFuture<Result<Directory, Error>> {
        let (net, shared) = (Arc::clone(&self.net), Arc::clone(&self.shared));
        Box::pin(async move {
            let delay_ms = {
                let mut shared = shared.lock().expect("the model");
                shared.fetches += 1;
                shared.fetch_delay_ms
            };
            if delay_ms > 0 {
                let checked = shared.lock().expect("the model").registry_confirms;
                if let Some(early) = early
                    && checked
                {
                    let members = shared.lock().expect("the model").mixnet.members.clone();
                    let _ = net.sleep_until_ms(net.now_ms() + REGISTRY_MS).await;
                    let now_s = net.unix_time_s().saturating_sub(VERIFY_LAG_S);
                    let release = fetch_at(&members, DirectoryCase::Honest, now_s)?;
                    drop(early.send(release));
                }
                let _ = net.sleep_until_ms(net.now_ms() + delay_ms).await;
            }
            let shared = shared.lock().expect("the model");
            if shared.directory_down {
                return Err(Error::new(
                    Kind::DirectoryUnavailable,
                    "the directory sources are down",
                ));
            }
            let now_s = net.unix_time_s().saturating_sub(VERIFY_LAG_S);
            fetch_at(&shared.mixnet.members, DirectoryCase::Honest, now_s)
        })
    }

    fn send(
        &mut self,
        requests: Vec<Request>,
        conn: Option<()>,
    ) -> BoxFuture<(Option<()>, Vec<Delivered>)> {
        if conn.is_none() {
            self.shared.lock().expect("the model").dials += 1;
        }
        let mut sim = self.clone();
        Box::pin(async move {
            let count = requests.len();
            let mut lost = pin!(sim.clone().link_lost());
            let mut work = pin!(async move {
                let link = sim.link();
                if link.down_until_ms > sim.net.now_ms() {
                    return std::future::pending().await;
                }
                let _ = sim.net.sleep_until_ms(link.stalled_until_ms).await;
                let posted: Vec<_> = requests
                    .into_iter()
                    .map(|request| sim.post(request))
                    .collect();
                let mut answers = Vec::new();
                for answer in posted {
                    answers.push(answer.await);
                }
                answers
            });
            poll_fn(|cx| {
                if lost.as_mut().poll(cx).is_ready() {
                    return Poll::Ready((None, vec![Delivered::Unreachable; count]));
                }
                work.as_mut().poll(cx).map(|answers| (Some(()), answers))
            })
            .await
        })
    }
}

impl Sim {
    fn link(&self) -> Link {
        self.shared.lock().expect("the model").link
    }

    async fn link_lost(self) {
        let cut = {
            let mut shared = self.shared.lock().expect("the model");
            let down = shared.link.down_until_ms > self.net.now_ms();
            (!down).then(|| {
                let (cut, lost) = oneshot::channel::<()>();
                shared.cuts.push(cut);
                lost
            })
        };
        if let Some(cut) = cut {
            let _ = cut.await;
        }
        let refused_ms = self.net.now_ms() + LINK_REFUSAL_MS;
        let _ = self.net.sleep_until_ms(refused_ms).await;
    }
}

impl Shared {
    fn admits(&mut self, host: &str, now_ms: u64) -> bool {
        self.packets += 1;
        let Some(limit) = self.limit else {
            return true;
        };
        let spent = self.spent.entry(host.to_owned()).or_default();
        let drained = (now_ms - spent.at_ms) * limit.per_s;
        let after = spent.thousandths.saturating_sub(drained) + 1_000;
        if after > limit.burst * 1_000 {
            self.refused += 1;
            return false;
        }
        (spent.thousandths, spent.at_ms) = (after, now_ms);
        true
    }
}

impl Sim {
    fn post(&mut self, request: Request) -> BoxFuture<Delivered> {
        let (reply, answer) = oneshot::channel();
        let now = self.net.now_ms();
        if request.purpose == Purpose::Packet
            && !self
                .shared
                .lock()
                .expect("the model")
                .admits(&request.host, now)
        {
            return Box::pin(std::future::ready(Delivered::Busy(request.body)));
        }
        {
            let mut shared = self.shared.lock().expect("the model");
            shared.next += 1;
            let token = shared.next;
            match request.purpose {
                Purpose::Packet => {
                    shared
                        .mixnet
                        .post_packet(0, token, &request.host, request.body, now);
                }
                Purpose::Claim => {
                    shared
                        .mixnet
                        .post_claim(0, token, &request.host, &request.body, now);
                }
            }
            shared.waiters.push((token, reply));
            let _ = shared.kick.try_send(&mut Some(()));
        }
        Box::pin(async move {
            match answer.await {
                Ok(Reply::Accepted) => Delivered::Accepted,
                Ok(Reply::Batch(body)) => Delivered::Batch(body),
                Ok(Reply::Empty) => Delivered::Empty,
                Ok(Reply::Refused) => Delivered::Refused,
                Ok(Reply::Unreachable) | Err(_) => Delivered::Unreachable,
            }
        })
    }
}

async fn pump(net: Arc<dyn Net>, shared: Arc<Mutex<Shared>>, mut kicks: mpsc::Receiver<()>) {
    // Bound: the run ends by setting `stop`, and the simulator's step budget ends a stuck run.
    loop {
        let now = net.now_ms();
        let wake_at = {
            let mut shared = shared.lock().expect("the model");
            if shared.stop {
                return;
            }
            for (_, token, reply) in shared.mixnet.step(now) {
                if let Some(at) = shared
                    .waiters
                    .iter()
                    .position(|(waiting, _)| *waiting == token)
                {
                    let (_, waiter) = shared.waiters.swap_remove(at);
                    let _ = waiter.send(reply);
                }
            }
            let busy = !shared.waiters.is_empty();
            shared
                .mixnet
                .next_at()
                .map(|at| at.clamp(now + 1, now + TICK_MS))
                .or(busy.then_some(now + TICK_MS))
        };
        let mut timer = wake_at.map(|at| net.sleep_until_ms(at));
        poll_fn(|cx| {
            if kicks.poll_recv(cx).is_ready() {
                return Poll::Ready(());
            }
            timer
                .as_mut()
                .map_or(Poll::Pending, |timer| timer.as_mut().poll(cx).map(drop))
        })
        .await;
    }
}

async fn within<T>(net: &Arc<dyn Net>, ms: u64, work: impl Future<Output = T>) -> Option<T> {
    let mut work = pin!(work);
    let mut timer = net.sleep_until_ms(net.now_ms() + ms);
    poll_fn(|cx| {
        if let Poll::Ready(value) = work.as_mut().poll(cx) {
            return Poll::Ready(Some(value));
        }
        timer.as_mut().poll(cx).map(|_| None)
    })
    .await
}

async fn write_all(stream: &mut dyn ByteStream, mut bytes: &[u8]) -> Result<(), String> {
    // Bound: each turn writes at least one byte or returns the error.
    while !bytes.is_empty() {
        let written = poll_fn(|cx| stream.poll_write(cx, bytes))
            .await
            .map_err(|error| format!("write: {error:?}"))?;
        bytes = &bytes[written..];
    }
    Ok(())
}

async fn read_exact(stream: &mut dyn ByteStream, expected: &[u8]) -> Result<(), String> {
    let mut received = Vec::new();
    let mut buf = vec![0_u8; 16 * 1024];
    // Bound: each turn reads at least one byte, and the expected reply is finite.
    while received.len() < expected.len() {
        let read = poll_fn(|cx| stream.poll_read(cx, &mut buf))
            .await
            .map_err(|error| format!("read: {error:?}"))?;
        if read == 0 {
            return Err(format!(
                "the stream ended after {} of {} bytes",
                received.len(),
                expected.len()
            ));
        }
        received.extend_from_slice(&buf[..read]);
    }
    if received != expected {
        return Err("the reply bytes differ".to_owned());
    }
    Ok(())
}

async fn frames(stream: &mut dyn ByteStream, label: &[u8], count: u32) -> Result<(), String> {
    for at in 0..count {
        let request = frame(20_000 + at * 7_000, &[label, &at.to_be_bytes()].concat());
        write_all(stream, &request).await?;
        read_exact(stream, &frame_reply(&request)).await?;
    }
    Ok(())
}

async fn open(nox: &Nox, label: &[u8]) -> Result<Box<dyn ByteStream>, String> {
    let mut stream = nox
        .connect(TARGET, 443)
        .await
        .map_err(|failure| format!("connect: {failure}"))?;
    let hello = client_hello(TARGET, label);
    write_all(&mut stream, &hello).await?;
    read_exact(&mut stream, &hello_reply(&hello)).await?;
    Ok(Box::new(stream))
}

async fn exchange(case: &Case, nox: &Nox, label: &[u8]) -> Result<Box<dyn ByteStream>, String> {
    let work = async {
        let mut stream = open(nox, label).await?;
        frames(&mut *stream, label, 2).await?;
        Ok(stream)
    };
    within(&case.net, EXCHANGE_MS, work)
        .await
        .unwrap_or(Err("the exchange timed out".to_owned()))
}

struct Case {
    net: Arc<dyn Net>,
    shared: Arc<Mutex<Shared>>,
    exits: Vec<[u8; 20]>,
    entries: Vec<usize>,
    start: Box<dyn Fn(Config) -> Nox + Send + Sync>,
    gateway: Option<SimListener>,
}

impl Case {
    fn sessions(&self) -> usize {
        self.shared
            .lock()
            .expect("the model")
            .mixnet
            .exit_sessions()
    }

    fn with<T>(&self, change: impl FnOnce(&mut Shared) -> T) -> T {
        change(&mut self.shared.lock().expect("the model"))
    }

    fn set_link(&self, link: Link) {
        self.with(|shared| {
            shared.link = link;
            if link.down_until_ms > 0 {
                shared.cuts.clear();
            }
        });
    }

    fn fetches(&self) -> u64 {
        self.with(|shared| shared.fetches)
    }

    async fn sleep(&self, ms: u64) {
        let _ = self.net.sleep_until_ms(self.net.now_ms() + ms).await;
    }

    fn kill(&self, node: usize) {
        if let Some(dead) = self
            .shared
            .lock()
            .expect("the model")
            .mixnet
            .dead
            .get_mut(node)
        {
            *dead = true;
        }
    }
}

fn check(holds: bool, sentence: &str) -> Result<(), String> {
    if holds {
        Ok(())
    } else {
        Err(sentence.to_owned())
    }
}

async fn serves_then_closes(case: Case) -> Result<(), String> {
    let nox = (case.start)(Config::default());
    let stream = exchange(&case, &nox, b"close").await?;
    check(
        case.sessions() == 1,
        "the exit holds one tunnel while the stream is open",
    )?;
    within(&case.net, 10_000, nox.close())
        .await
        .ok_or("close hangs")?;
    let _ = case.net.sleep_until_ms(case.net.now_ms() + 5_000).await;
    drop(stream);
    check(
        case.sessions() == 0,
        "a closed client leaves its tunnel open at the exit",
    )
}

async fn one_entry_down(case: Case) -> Result<(), String> {
    let first = case.entries.first().copied().unwrap_or(0);
    case.kill(first);
    let nox = (case.start)(Config::default());
    exchange(&case, &nox, b"one down").await.map(drop)
}

async fn entries_down(case: Case) -> Result<(), String> {
    for entry in &case.entries {
        case.kill(*entry);
    }
    let nox = (case.start)(Config::default());
    match exchange(&case, &nox, b"all down").await {
        Ok(_) => Err("a stream worked with every entry down".to_owned()),
        Err(error) if error.contains("timed out") => {
            Err("every entry down ends no faster than the exchange bound".to_owned())
        }
        Err(error) if error.contains("ClientLimit") => Err(format!(
            "every entry down reads as the client limit: {error}"
        )),
        Err(error) => check(
            error.contains("GatewayUnavailable"),
            &format!("every entry down ends with {error}"),
        ),
    }
}

async fn avoided_exits(case: Case) -> Result<(), String> {
    let bytes: Vec<u8> = case.exits.iter().flatten().copied().collect();
    let dirs = dirs();
    case.net
        .store(&dirs.state_dir, FAILED_EXITS_KEY, bytes)
        .await
        .map_err(|error| format!("{error:?}"))?;
    let nox = (case.start)(Config::default());
    exchange(&case, &nox, b"avoided").await.map(drop)
}

async fn client_limit(case: Case) -> Result<(), String> {
    let config = Config {
        clients_max: 1,
        client_wait_ms: 3_000,
        ..Config::default()
    };
    let first = (case.start)(config);
    let mut kept = exchange(&case, &first, b"first").await?;
    let second = first.isolated();
    match within(&case.net, 10_000, second.connect(TARGET, 443)).await {
        Some(Err(failure)) if failure.nox_kind() == Some("ClientLimit") => {}
        Some(Err(failure)) => return Err(format!("the second key failed with {failure}")),
        Some(Ok(_)) => return Err("a second key opened past the client limit".to_owned()),
        None => return Err("the second key waits past its deadline".to_owned()),
    }
    let more = within(
        &case.net,
        EXCHANGE_MS,
        frames(&mut *kept, b"first again", 1),
    )
    .await;
    more.unwrap_or(Err("the busy client stalls".to_owned()))
        .map_err(|error| format!("the busy client broke: {error}"))?;
    drop(kept);
    let _ = case.net.sleep_until_ms(case.net.now_ms() + 2_000).await;
    exchange(&case, &second, b"second").await.map(drop)
}

async fn waits_for_a_tunnel(case: Case) -> Result<(), String> {
    let nox = (case.start)(Config::default());
    let mut open = Vec::new();
    for at in 0..TUNNELS_MAX {
        let stream = exchange(&case, &nox, &at.to_be_bytes()).await;
        open.push(stream.map_err(|error| format!("tunnel {at}: {error}"))?);
    }
    let waiting = spawned(&case.net, nox.connect(TARGET, 443));
    case.sleep(2_000).await;
    open.pop();
    match within(&case.net, EXCHANGE_MS, waiting).await {
        Some(Ok(stream)) => greet(&case, stream).await?,
        Some(Err(_)) | None => return Err("an open past the tunnel limit hangs".to_owned()),
    }
    let kept = open.first_mut().ok_or("no stream")?;
    check(kept.rest(), "a quiet stream cannot rest")?;
    open.push(exchange(&case, &nox, b"one more").await?);
    open.push(exchange(&case, &nox, b"another").await?);
    let busy = open.get_mut(1).ok_or("no stream")?;
    within(&case.net, EXCHANGE_MS, frames(&mut **busy, b"busy", 1))
        .await
        .unwrap_or(Err("a busy stream stalls".to_owned()))
        .map_err(|error| format!("a busy stream broke: {error}"))
}

async fn rests_kept_streams(case: Case) -> Result<(), String> {
    let config = Config {
        clients_max: 1,
        client_wait_ms: 3_000,
        ..Config::default()
    };
    let nox = (case.start)(config);
    let mut kept = exchange(&case, &nox, b"kept").await?;
    check(kept.rest(), "a quiet stream cannot rest")?;
    case.sleep(1_000).await;
    within(&case.net, EXCHANGE_MS, frames(&mut *kept, b"woken", 1))
        .await
        .unwrap_or(Err("a woken stream stalls".to_owned()))?;
    check(kept.rest(), "a stream cannot rest twice")?;
    let mut other = exchange(&case, &nox.isolated(), b"other key").await?;
    case.sleep(5_000).await;
    check(
        case.sessions() == 1,
        "a client closed for another key leaves its tunnel open at the exit",
    )?;
    released(&mut *kept).await?;
    check(other.rest(), "a quiet stream cannot rest")?;
    case.sleep(REST_MS_MAX + 5_000).await;
    check(
        case.sessions() == 0,
        "a stream nobody took back keeps its tunnel open",
    )?;
    released(&mut *other).await
}

async fn released(stream: &mut dyn ByteStream) -> Result<(), String> {
    let got = poll_fn(|cx| stream.poll_read(cx, &mut [0; 1])).await;
    let unsent = got == Err(poll_loop::NetError::Unsent);
    check(unsent, "a released stream does not say so")
}

async fn steady_calls(case: Case) -> Result<(), String> {
    let nox = (case.start)(Config::default());
    let mut kept = exchange(&case, &nox, b"steady").await?;
    for call in 0..STEADY_CALLS {
        check(kept.rest(), "a quiet stream cannot rest")?;
        case.sleep(CALL_GAP_MS).await;
        within(&case.net, EXCHANGE_MS, frames(&mut *kept, b"call", 1))
            .await
            .unwrap_or(Err("a call stalls".to_owned()))?;
        let claims = case.with(|shared| shared.waiters.len());
        if claims > CLAIMS_STEADY_MAX {
            return Err(format!("{claims} claims wait after call {call}"));
        }
    }
    Ok(())
}

async fn answer_posts(mut stream: Box<dyn ByteStream>, answers: u64, polite: bool) {
    let mut held = Vec::new();
    let mut buf = vec![0_u8; 16 * 1024];
    for at in 1..=answers {
        // Bound: each turn reads at least one byte, and a request is at most its head and `POST_BYTES`.
        let body = loop {
            let split = held.windows(4).position(|end| end == b"\r\n\r\n");
            let text = String::from_utf8_lossy(&held[..split.unwrap_or(0)]).into_owned();
            let length = text
                .lines()
                .find_map(|line| line.strip_prefix("Content-Length: "))
                .and_then(|length| length.parse::<usize>().ok());
            if let (Some(split), Some(length)) = (split, length)
                && held.len() >= split + 4 + length
            {
                break held
                    .drain(..split + 4 + length)
                    .skip(split + 4)
                    .collect::<Vec<_>>();
            }
            match poll_fn(|cx| stream.poll_read(cx, &mut buf)).await {
                Ok(read) if read > 0 => held.extend_from_slice(&buf[..read]),
                _ => return,
            }
        };
        let last = if at == answers && polite {
            "close"
        } else {
            "keep-alive"
        };
        let answer =
            format!("HTTP/1.1 202 Accepted\r\nConnection: {last}\r\nContent-Length: 8\r\n\r\n");
        let reply = [answer.as_bytes(), &body[..8]].concat();
        if write_all(&mut *stream, &reply).await.is_err() {
            return;
        }
    }
    let _ = poll_fn(|cx| stream.poll_close(cx)).await;
}

async fn gateway_closes(mut case: Case) -> Result<(), String> {
    let listener = case.gateway.take().ok_or("no listener")?;
    let mut rng = Drbg::new(&[case.net.now_ms().to_le_bytes()[0] ^ 3; 64]);
    let server = Arc::clone(&case.net);
    let accepting = async move {
        // Bound: the run ends with the scenario, which drops this task.
        while let Ok(stream) = poll_fn(|cx| listener.poll_accept(cx)).await {
            let answers = 1 + rng.below(ANSWERS_PER_CONNECTION_MAX);
            let polite = rng.below(2) == 0;
            let _ = server.spawn(Box::pin(answer_posts(stream, answers, polite)));
        }
    };
    case.net
        .spawn(Box::pin(accepting))
        .map_err(|error| format!("{error}"))?;
    let mut gateway = PlainGateway::new(Arc::clone(&case.net), GATEWAY);
    let mut next = 0;
    while next < POSTS {
        let together = 1 + next % POSTS_TOGETHER_MAX;
        let bodies: Vec<Vec<u8>> = (next..next + together)
            .map(|id| {
                let mut body = vec![0; usize::try_from(POST_BYTES).unwrap_or(0)];
                body[..8].copy_from_slice(&id.to_be_bytes());
                body
            })
            .collect();
        let answers = gateway.post(&bodies, POST_MS_MAX).await;
        let ids: Vec<Vec<u8>> = bodies.iter().map(|body| body[..8].to_vec()).collect();
        if answers != ids {
            return Err(format!(
                "{} of {together} packets got an answer",
                answers.len()
            ));
        }
        next += together;
        case.sleep(CALL_GAP_MS).await;
    }
    Ok(())
}

async fn crowded_claims(case: Case) -> Result<(), String> {
    let nox = (case.start)(Config::default());
    let mut open = Vec::new();
    for at in 0..TUNNELS_MAX {
        open.push(exchange(&case, &nox, &at.to_be_bytes()).await?);
    }
    let started = case.net.now_ms();
    for stream in &mut open {
        write_all(&mut **stream, &frame(1_000, b"crowd")).await?;
    }
    for stream in &mut open {
        let reply = frame_reply(&frame(1_000, b"crowd"));
        within(&case.net, EXCHANGE_MS, read_exact(&mut **stream, &reply))
            .await
            .unwrap_or(Err("a call never got its answer".to_owned()))?;
    }
    let took = case.net.now_ms() - started;
    if took > CROWD_MS_MAX {
        return Err(format!("{TUNNELS_MAX} calls at once took {took} ms"));
    }
    Ok(())
}

async fn bursts_share_lanes(case: Case) -> Result<(), String> {
    let nox = (case.start)(Config::default());
    let _kept = exchange(&case, &nox, b"before").await?;
    let before = case.with(|shared| shared.dials);
    let opens: Vec<_> = (0..BURST_TUNNELS)
        .map(|_| spawned(&case.net, nox.connect(TARGET, 443)))
        .collect();
    let mut open = Vec::new();
    for connect in opens {
        let opened = connect.await.map_err(|_| "an open was dropped")?;
        open.push(opened.map_err(|failure| format!("{failure}"))?);
    }
    for (at, stream) in open.iter_mut().enumerate() {
        write_all(stream, &client_hello(TARGET, &[at.to_le_bytes()[0]])).await?;
    }
    case.sleep(EXCHANGE_MS / 10).await;
    let dials = case.with(|shared| shared.dials) - before;
    if dials > BURST_DIALS_MAX {
        return Err(format!(
            "{BURST_TUNNELS} tunnels dialed {dials} connections"
        ));
    }
    Ok(())
}

async fn prompt_beside_slow_calls(case: Case) -> Result<(), String> {
    let nox = (case.start)(Config::default());
    let mut quick = exchange(&case, &nox, b"quick").await?;
    let mut slow = Vec::new();
    for at in 0..SLOW_TUNNELS {
        slow.push(exchange(&case, &nox, &at.to_be_bytes()).await?);
    }
    for stream in &mut slow {
        write_all(&mut **stream, &frame(1_000, b"half")[..HALF_FRAME]).await?;
        case.sleep(CALL_GAP_MS).await;
    }
    let started = case.net.now_ms();
    within(&case.net, EXCHANGE_MS, frames(&mut *quick, b"quick", 1))
        .await
        .unwrap_or(Err("the quick call stalls".to_owned()))?;
    let took = case.net.now_ms() - started;
    if took > PROMPT_MS {
        return Err(format!(
            "a call took {took} ms beside {SLOW_TUNNELS} slow ones"
        ));
    }
    Ok(())
}

async fn starts_from_release(case: Case) -> Result<(), String> {
    case.with(|shared| {
        shared.fetch_delay_ms = SLOW_FETCH_MS;
        shared.registry_confirms = true;
    });
    let nox = (case.start)(Config::default());
    match within(
        &case.net,
        SLOW_FETCH_MS / 2,
        exchange(&case, &nox, b"first"),
    )
    .await
    {
        Some(stream) => drop(stream?),
        None => return Err("the first start waits for the seed list".to_owned()),
    }
    case.with(|shared| shared.directory_down = true);
    case.sleep(SLOW_FETCH_MS).await;
    exchange(&case, &nox, b"after a failed seed")
        .await
        .map(drop)?;
    check(case.fetches() >= 1, "the seed list was never fetched")
}

async fn restarts_from_stored(case: Case) -> Result<(), String> {
    let nox = (case.start)(Config::default());
    exchange(&case, &nox, b"first run").await.map(drop)?;
    nox.close().await;
    case.sleep((REFRESH_S + 60) * 1_000).await;
    let fetches = case.with(|shared| {
        shared.fetch_delay_ms = SLOW_FETCH_MS;
        shared.fetches
    });
    let nox = (case.start)(Config::default());
    match within(&case.net, SLOW_FETCH_MS / 2, nox.connect(TARGET, 443)).await {
        Some(Ok(stream)) => drop(stream),
        Some(Err(failure)) => return Err(format!("the restart failed: {failure}")),
        None => return Err("the restart waits for the directory".to_owned()),
    }
    case.sleep(SLOW_FETCH_MS).await;
    check(
        case.with(|shared| shared.fetches) == fetches + 1,
        "a directory past its refresh age is not fetched again",
    )
}

async fn finish(stream: &mut dyn ByteStream) -> Result<(), String> {
    poll_fn(|cx| stream.poll_close(cx))
        .await
        .map_err(|error| format!("close: {error:?}"))?;
    let mut buf = vec![0_u8; 16 * 1024];
    // Bound: the exchange bound ends the wait, and the exit sends end of stream after a close.
    loop {
        let read = poll_fn(|cx| stream.poll_read(cx, &mut buf))
            .await
            .map_err(|error| format!("read: {error:?}"))?;
        if read == 0 {
            return Ok(());
        }
    }
}

async fn quiet_tunnels(case: Case) -> Result<(), String> {
    let nox = (case.start)(Config::default());
    let idle = exchange(&case, &nox, b"idle").await?;
    let mut done = exchange(&case, &nox, b"done").await?;
    within(&case.net, EXCHANGE_MS, finish(&mut *done))
        .await
        .unwrap_or(Err("the finished stream never ended".to_owned()))?;
    let mut slow = within(&case.net, EXCHANGE_MS, open(&nox, b"slow"))
        .await
        .unwrap_or(Err("the slow stream never opened".to_owned()))?;
    write_all(&mut *slow, &frame(SLOW_REPLY_LEN, b"slow")).await?;
    let _ = case.net.sleep_until_ms(case.net.now_ms() + FILL_MS).await;
    let before = polls();
    let _ = case.net.sleep_until_ms(case.net.now_ms() + QUIET_MS).await;
    let woke = polls() - before;
    check(
        woke <= QUIET_WAKES_MAX,
        &format!("quiet tunnels woke the driver {woke} times in {QUIET_MS} ms"),
    )?;
    let mut idle = idle;
    within(&case.net, EXCHANGE_MS, frames(&mut *idle, b"idle again", 1))
        .await
        .unwrap_or(Err("the quiet stream never answered again".to_owned()))
        .map_err(|error| format!("the quiet stream broke: {error}"))?;
    let reply = frame_reply(&frame(SLOW_REPLY_LEN, b"slow"));
    within(&case.net, EXCHANGE_MS, read_exact(&mut *slow, &reply))
        .await
        .unwrap_or(Err("the slow reader never got the rest".to_owned()))
        .map_err(|error| format!("the slow reader broke: {error}"))?;
    drop(done);
    Ok(())
}

fn spawned<T: Send + 'static>(net: &Arc<dyn Net>, work: BoxFuture<T>) -> oneshot::Receiver<T> {
    let (reply, answer) = oneshot::channel();
    net.spawn(Box::pin(async move {
        let _ = reply.send(work.await);
    }))
    .expect("a task starts");
    answer
}

async fn greet(case: &Case, stream: Result<impl ByteStream, Failure>) -> Result<(), String> {
    let mut stream = stream.map_err(|failure| format!("connect: {failure}"))?;
    let hello = client_hello(TARGET, b"greet");
    let work = async {
        write_all(&mut stream, &hello).await?;
        read_exact(&mut stream, &hello_reply(&hello)).await
    };
    within(&case.net, EXCHANGE_MS, work)
        .await
        .unwrap_or(Err("the greeting timed out".to_owned()))
}

async fn recover_during_boot(case: Case) -> Result<(), String> {
    case.with(|shared| shared.fetch_delay_ms = SLOW_FETCH_MS);
    let nox = (case.start)(Config::default());
    let booting = spawned(&case.net, nox.bootstrap());
    let opening = spawned(&case.net, nox.connect(TARGET, 443));
    case.sleep(SLOW_FETCH_MS / 5).await;
    within(&case.net, 1_000, nox.recover())
        .await
        .ok_or("recover hangs")?;
    case.with(|shared| shared.fetch_delay_ms = 0);
    match within(&case.net, EXCHANGE_MS, booting).await {
        Some(Ok(Ok(()))) => {}
        Some(Ok(Err(failure))) => return Err(format!("the bootstrap failed with {failure}")),
        Some(Err(_)) | None => return Err("a bootstrap waiting through recover hangs".to_owned()),
    }
    match within(&case.net, EXCHANGE_MS, opening).await {
        Some(Ok(stream)) => greet(&case, stream).await,
        Some(Err(_)) | None => Err("an open waiting through recover hangs".to_owned()),
    }
}

async fn stuck_directory(case: Case) -> Result<(), String> {
    case.with(|shared| shared.fetch_delay_ms = STUCK_FETCH_MS);
    let config = Config {
        client_wait_ms: 3_000,
        ..Config::default()
    };
    let nox = (case.start)(config);
    match within(&case.net, 10_000, nox.connect(TARGET, 443)).await {
        Some(Err(failure)) => check(
            failure.nox_kind() == Some("DirectoryUnavailable"),
            &format!("an open past its deadline failed with {failure}"),
        ),
        Some(Ok(_)) => Err("an open worked without a directory".to_owned()),
        None => Err("an open waits past its deadline for the directory".to_owned()),
    }
}

async fn full_boot_waiters(case: Case) -> Result<(), String> {
    case.with(|shared| shared.fetch_delay_ms = SLOW_FETCH_MS);
    let nox = (case.start)(Config::default());
    let waiters: Vec<_> = (0..=BOOT_WAITERS)
        .map(|_| spawned(&case.net, nox.bootstrap()))
        .collect();
    let (mut ready, mut full) = (0, 0);
    for waiter in waiters {
        match within(&case.net, EXCHANGE_MS, waiter).await {
            Some(Ok(Ok(()))) => ready += 1,
            Some(Ok(Err(Failure::Full(_)))) => full += 1,
            Some(Ok(Err(failure))) => {
                return Err(format!("a bootstrap past the limit failed with {failure}"));
            }
            Some(Err(_)) | None => return Err("a bootstrap hangs".to_owned()),
        }
    }
    check(
        ready == BOOT_WAITERS && full == 1,
        &format!("{ready} bootstraps finished and {full} were refused as full"),
    )
}

fn rekey_exits(case: &Case) {
    case.with(|shared| {
        let Shared { mixnet, rng, .. } = shared;
        for at in 0..mixnet.members.len() {
            if mixnet.members[at].layer == LAYER_EXIT {
                rekey(&mut mixnet.members[at], rng);
            }
        }
    });
}

fn replace_exits(case: &Case) {
    case.with(|shared| {
        for at in 0..shared.mixnet.members.len() {
            if shared.mixnet.members[at].layer == LAYER_EXIT {
                let fresh = member(&mut shared.rng, NEW_MEMBER_INDEX + at, LAYER_EXIT);
                shared.mixnet.replace(at, fresh);
            }
        }
    });
}

async fn refreshes(case: Case, change: fn(&Case)) -> Result<(), String> {
    let nox = (case.start)(Config::default());
    let busy = exchange(&case, &nox, b"before").await?;
    change(&case);
    case.sleep((REFRESH_S + 5) * 1_000).await;
    let fetched = case.fetches();
    let _ = within(&case.net, EXCHANGE_MS, nox.isolated().connect(TARGET, 443)).await;
    case.sleep(2_000).await;
    check(
        case.fetches() == fetched + 1,
        "an open past the refresh age fetched no new directory",
    )?;
    exchange(&case, &nox.isolated(), b"new client")
        .await
        .map_err(|error| format!("a new client after the refresh: {error}"))?;
    drop(busy);
    case.sleep(2_000).await;
    exchange(&case, &nox, b"replaced client")
        .await
        .map(drop)
        .map_err(|error| format!("an idle client after the refresh: {error}"))
}

async fn keys_change(case: Case) -> Result<(), String> {
    refreshes(case, rekey_exits).await
}

async fn exits_replaced(case: Case) -> Result<(), String> {
    refreshes(case, replace_exits).await
}

async fn directory_down(case: Case) -> Result<(), String> {
    let nox = (case.start)(Config::default());
    exchange(&case, &nox, b"before").await.map(drop)?;
    case.with(|shared| shared.directory_down = true);
    case.sleep((REFRESH_S + 5) * 1_000).await;
    let fetched = case.fetches();
    for label in [b"down one", b"down two"] {
        exchange(&case, &nox.isolated(), label)
            .await
            .map(drop)
            .map_err(|error| format!("an open while the directory is down: {error}"))?;
    }
    check(
        case.fetches() == fetched + 1,
        &format!(
            "{} refreshes ran inside the retry spacing",
            case.fetches() - fetched
        ),
    )?;
    case.sleep(USABLE_MS).await;
    match within(&case.net, EXCHANGE_MS, nox.isolated().connect(TARGET, 443)).await {
        Some(Err(failure)) if failure.nox_kind() == Some("DirectoryUnavailable") => {}
        Some(Err(failure)) => return Err(format!("an expired directory failed with {failure}")),
        Some(Ok(_)) => return Err("an open used an expired directory".to_owned()),
        None => return Err("an open waits on an expired directory".to_owned()),
    }
    case.with(|shared| shared.directory_down = false);
    case.sleep(REFRESH_RETRY_MS).await;
    exchange(&case, &nox, b"back up")
        .await
        .map(drop)
        .map_err(|error| format!("an open once the directory is back: {error}"))
}

async fn back_after_hours(case: Case) -> Result<(), String> {
    let nox = (case.start)(Config::default());
    exchange(&case, &nox, b"before").await.map(drop)?;
    case.sleep(AWAY_MS).await;
    replace_exits(&case);
    exchange(&case, &nox, b"after hours")
        .await
        .map(drop)
        .map_err(|error| format!("an open after hours away: {error}"))
}

async fn calls_through(case: &Case, nox: &Nox, trouble: fn(u64) -> Link) -> Result<u64, String> {
    let mut open = Vec::new();
    for at in 0..LINK_TUNNELS {
        open.push(exchange(case, nox, &at.to_be_bytes()).await?);
    }
    let requests: Vec<_> = (0..LINK_TUNNELS)
        .map(|at| frame(3_000, &at.to_be_bytes()))
        .collect();
    for (stream, request) in open.iter_mut().zip(&requests) {
        write_all(&mut **stream, request).await?;
    }
    case.sleep(LINK_LEAD_MS).await;
    let started = case.net.now_ms();
    case.set_link(trouble(started));
    let fresh = spawned(&case.net, nox.connect(TARGET, 443));
    let fresh = fresh.await.map_err(|_| "an open was dropped")?;
    greet(case, fresh).await?;
    for (stream, request) in open.iter_mut().zip(&requests) {
        within(
            &case.net,
            EXCHANGE_MS,
            read_exact(&mut **stream, &frame_reply(request)),
        )
        .await
        .unwrap_or(Err("a call never got its answer".to_owned()))?;
    }
    Ok(case.net.now_ms() - started)
}

fn down(now: u64) -> Link {
    Link {
        down_until_ms: now + LINK_DOWN_MS,
        ..Link::default()
    }
}

fn flap(now: u64) -> Link {
    Link {
        down_until_ms: now + LINK_FLAP_MS,
        ..Link::default()
    }
}

fn stall(now: u64) -> Link {
    Link {
        stalled_until_ms: now + LINK_STALL_MS,
        ..Link::default()
    }
}

async fn link_drops(case: Case) -> Result<(), String> {
    let nox = (case.start)(Config::default());
    let took = calls_through(&case, &nox, down).await?;
    let dials = case.with(|shared| shared.dials);
    check(
        dials <= DROP_DIALS_MAX,
        &format!("the client dialed {dials} times over one lost link"),
    )?;
    check(
        took <= LINK_DOWN_MS + LINK_BACK_MS_MAX,
        &format!("calls took {took} ms over a link that was down for {LINK_DOWN_MS}"),
    )
}

async fn link_flaps(case: Case) -> Result<(), String> {
    let nox = (case.start)(Config::default());
    let took = calls_through(&case, &nox, flap).await?;
    check(
        took <= FLAP_MS_MAX,
        &format!("calls took {took} ms after every connection closed once"),
    )
}

async fn crowded_flaps(case: Case) -> Result<(), String> {
    let nox = (case.start)(Config::default());
    let mut open = Vec::new();
    for at in 0..TUNNELS_MAX {
        open.push(exchange(&case, &nox, &at.to_be_bytes()).await?);
    }
    let request = frame(CROWD_REPLY_LEN, b"crowd");
    for stream in &mut open {
        write_all(&mut **stream, &request).await?;
    }
    for _ in 0..CROWD_FLAPS {
        case.set_link(flap(case.net.now_ms()));
        case.sleep(CROWD_FLAP_GAP_MS).await;
    }
    for stream in &mut open {
        let reply = frame_reply(&request);
        within(&case.net, EXCHANGE_MS, read_exact(&mut **stream, &reply))
            .await
            .unwrap_or(Err("a call never got its answer".to_owned()))?;
    }
    Ok(())
}

async fn entries_limit_packets(case: Case) -> Result<(), String> {
    let nox = (case.start)(Config::default());
    let mut open = Vec::new();
    for at in 0..TUNNELS_MAX {
        open.push(exchange(&case, &nox, &at.to_be_bytes()).await?);
    }
    case.with(|shared| {
        shared.limit = Some(Limit {
            per_s: 20,
            burst: 30,
        });
        (shared.packets, shared.refused) = (0, 0);
    });
    let began_ms = case.net.now_ms();
    for round in 0..BUSY_ROUNDS {
        let request = frame(BUSY_REPLY_LEN, &round.to_be_bytes());
        for stream in &mut open {
            write_all(&mut **stream, &request).await?;
        }
        for stream in &mut open {
            let reply = frame_reply(&request);
            within(&case.net, EXCHANGE_MS, read_exact(&mut **stream, &reply))
                .await
                .unwrap_or(Err("a call never got its answer".to_owned()))?;
        }
    }
    let took = case.net.now_ms() - began_ms;
    let (sent, refused) = case.with(|shared| (shared.packets, shared.refused));
    println!("limit: {took} ms, {sent} packets, {refused} refused");
    check(
        refused * 4 <= sent,
        &format!("the gateways refused {refused} of {sent} packets"),
    )
}

async fn link_stalls(case: Case) -> Result<(), String> {
    let nox = (case.start)(Config::default());
    let took = calls_through(&case, &nox, stall).await?;
    check(
        took <= LINK_STALL_MS + LINK_BACK_MS_MAX,
        &format!("calls took {took} ms over a link that stalled for {LINK_STALL_MS}"),
    )
}

async fn link_stays_down(case: Case) -> Result<(), String> {
    let nox = (case.start)(Config::default());
    exchange(&case, &nox, b"before").await.map(drop)?;
    let down_until_ms = case.net.now_ms() + EXCHANGE_MS;
    case.set_link(Link {
        down_until_ms,
        ..Link::default()
    });
    let started = case.net.now_ms();
    let Err(error) = exchange(&case, &nox, b"offline").await else {
        return Err("a call worked without a link".to_owned());
    };
    let took = case.net.now_ms() - started;
    check(
        error.contains("GatewayUnavailable"),
        &format!("a call without a link failed with {error}"),
    )?;
    check(
        took <= LINK_GONE_MS_MAX,
        &format!("a call without a link failed after {took} ms"),
    )?;
    case.sleep(EXCHANGE_MS).await;
    let started = case.net.now_ms();
    exchange(&case, &nox, b"back").await.map(drop)?;
    let took = case.net.now_ms() - started;
    check(
        took <= LINK_BACK_MS_MAX,
        &format!("the first call once the link was back took {took} ms"),
    )
}

struct Scenario {
    name: &'static str,
    run: fn(Case) -> BoxFuture<Result<(), String>>,
}

macro_rules! scenario {
    ($name:literal, $run:ident) => {
        Scenario {
            name: $name,
            run: |case| Box::pin($run(case)),
        }
    };
}

const SCENARIOS: &[Scenario] = &[
    scenario!("serves then closes", serves_then_closes),
    scenario!("one entry down", one_entry_down),
    scenario!("entries down", entries_down),
    scenario!("avoided exits", avoided_exits),
    scenario!("client limit", client_limit),
    scenario!("tunnel limit", waits_for_a_tunnel),
    scenario!("kept streams", rests_kept_streams),
    scenario!("steady calls", steady_calls),
    scenario!("gateway closes", gateway_closes),
    scenario!("crowded claims", crowded_claims),
    scenario!("bursts", bursts_share_lanes),
    scenario!("beside slow calls", prompt_beside_slow_calls),
    scenario!("first start", starts_from_release),
    scenario!("restart", restarts_from_stored),
    scenario!("quiet tunnels", quiet_tunnels),
    scenario!("recover during boot", recover_during_boot),
    scenario!("stuck directory", stuck_directory),
    scenario!("full boot waiters", full_boot_waiters),
    scenario!("keys change", keys_change),
    scenario!("exits replaced", exits_replaced),
    scenario!("directory down", directory_down),
    scenario!("back after hours", back_after_hours),
    scenario!("link drops", link_drops),
    scenario!("link flaps", link_flaps),
    scenario!("link stalls", link_stalls),
    scenario!("crowded flaps", crowded_flaps),
    scenario!("entries limit packets", entries_limit_packets),
    scenario!("link stays down", link_stays_down),
];

const CAUGHT_BY: &[(&str, &str)] = &[
    ("closed-client-lingers", "serves then closes"),
    ("avoided-exits-lost", "avoided exits"),
    ("busy-client-evicted", "client limit"),
    ("every-claim-waits-long", "beside slow calls"),
    ("full-client-refuses-opens", "tunnel limit"),
    ("resting-stream-stays-busy", "kept streams"),
    ("resting-stream-lives-on", "kept streams"),
    ("released-stream-reads-as-ended", "kept streams"),
    ("claims-leave-out-the-newest", "crowded claims"),
    ("claims-pile-up", "steady calls"),
    ("each-packet-dials-the-gateway", "bursts"),
    (
        "closed-gateway-connection-fails-the-packets",
        "gateway closes",
    ),
    ("restart-waits-for-the-directory", "restart"),
    ("first-start-waits-for-the-seed", "first start"),
    ("stored-directory-never-refreshes", "restart"),
    ("unreachable-reads-as-limit", "entries down"),
    ("tunnel-wakes-when-quiet", "quiet tunnels"),
    ("tunnel-counts-asks-as-losses", "quiet tunnels"),
    ("recover-strands-waiters", "recover during boot"),
    ("waiting-open-outlives-deadline", "stuck directory"),
    ("full-boot-waiters-read-closed", "full boot waiters"),
    ("directory-used-past-usable", "back after hours"),
    ("refresh-retries-at-once", "directory down"),
    ("refresh-keeps-stale-client", "exits replaced"),
    ("lost-exchange-waits-for-its-copy", "link flaps"),
    ("exit-blamed-for-a-stalled-link", "link stalls"),
    ("redials-never-pause", "link drops"),
    ("busy-gateway-counts-as-lost", "entries limit packets"),
    ("full-client-keeps-old-reply-blocks", "crowded flaps"),
];

fn dirs() -> Dirs {
    Dirs::under(Path::new("data"), Path::new("cache"))
}

fn run(scenario: &Scenario, seed: u64, armed: Option<&'static str>) -> (Result<(), String>, u64) {
    arm(armed);
    let world = World::new(seed);
    let mut key = [5_u8; 64];
    key[..8].copy_from_slice(&seed.to_le_bytes());
    let mut rng = Drbg::new(&key);
    let members = members(&mut rng);
    let exits = members
        .iter()
        .filter(|member| member.layer == LAYER_EXIT)
        .map(|member| member.address)
        .collect();
    let entries = (0..members.len())
        .filter(|at| members[*at].layer == 0)
        .collect();
    let faults = Faults {
        jitter_ms: 20,
        ..Faults::default()
    };
    let mixnet = Mixnet::new(members, faults, &key, &[]);
    let (kick, kicks) = mpsc::channel(KICKS_MAX);
    let shared = Arc::new(Mutex::new(Shared {
        limit: None,
        spent: BTreeMap::new(),
        refused: 0,
        packets: 0,
        link: Link::default(),
        cuts: Vec::new(),
        mixnet,
        waiters: Vec::new(),
        next: 0,
        stop: false,
        fetches: 0,
        registry_confirms: false,
        dials: 0,
        fetch_delay_ms: 0,
        directory_down: false,
        rng,
        kick,
    }));
    world.set_unix_time_s(NOW_S + VERIFY_LAG_S);
    let net = world.net();
    let sim = Sim {
        net: Arc::clone(&net),
        shared: Arc::clone(&shared),
    };
    net.spawn(Box::pin(pump(Arc::clone(&net), Arc::clone(&shared), kicks)))
        .expect("the pump starts");
    let start_net = Arc::clone(&net);
    let case = Case {
        net: Arc::clone(&net),
        gateway: world.listen(GATEWAY).ok(),
        shared: Arc::clone(&shared),
        exits,
        entries,
        start: Box::new(move |config| {
            Nox::start_with(Arc::clone(&start_net), config, dirs(), sim.clone()).expect("a client")
        }),
    };
    let ran = world.block_on((scenario.run)(case));
    shared.lock().expect("the model").stop = true;
    arm(None);
    let ran = ran
        .map_err(|error| format!("the simulation: {error}"))
        .and_then(|ran| ran);
    (ran, world.digest())
}

fn sweep(scenario: &'static Scenario, armed: Option<&'static str>) -> Vec<String> {
    let runs = std::thread::scope(|scope| {
        let runs: Vec<_> = (0..SEEDS)
            .map(|seed| scope.spawn(move || (seed, run(scenario, seed, armed).0)))
            .collect();
        runs.into_iter()
            .map(|run| run.join().expect("no run panics"))
            .collect::<Vec<_>>()
    });
    runs.into_iter()
        .filter_map(|(seed, ran)| Some(format!("{} seed {seed}: {}", scenario.name, ran.err()?)))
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
    let missed: Vec<_> = CANARIES
        .iter()
        .chain(DRIVER_CANARIES)
        .filter(|canary| {
            let caught = catch(canary.name);
            println!("{}: {caught:?}", canary.name);
            caught.is_none()
        })
        .map(|canary| canary.name)
        .collect();
    assert!(missed.is_empty(), "no scenario catches {missed:?}");
}
