mod support;

use std::future::{Future, pending, poll_fn};
use std::net::{IpAddr, Ipv4Addr, SocketAddr};
use std::pin::pin;
use std::sync::Arc;
use std::task::{Context, Poll, Waker};

use channel::mpsc;
use poll_loop::sim::{
    CANARIES, Faults, Injected, SimDriver, SimError, SimListener, TURN_EDGES_MAX, World,
};
use poll_loop::{
    ADDRESSES_MAX, Bound, ByteStream, CONNECT_TIMEOUT_MS, Net, NetError, SOCKETS_MAX, TASKS_MAX,
    TIMERS_MAX,
};
use support::{exchange, write_all};

const SEEDS: &[u64] = &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
const CLIENTS: u32 = 6;
const PINNED_MAX: u32 = 96;
const PINNED_START_MS_MAX: u64 = 40;
const TIMERS: u32 = 8;
const ATTEMPTS: u32 = 3;
const PAYLOAD_BYTES_MAX: u32 = 150_000;
const TIMER_MS_MAX: u64 = 1_000;
const HOST: &str = "echo.sim";
const TIMEOUTS_PER_MILLE: u16 = 150;
const HEAVY_DEFERRALS_PER_MILLE: u16 = 300;
const HEAVY_STEPS: u32 = 3;

#[derive(Clone, Debug, PartialEq, Eq)]
enum Report {
    Echoed { equal: bool },
    Failed(NetError),
    TimedOutEarly { waited_ms: u64 },
    Woke { deadline_ms: u64, now_ms: u64 },
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Verdict {
    Pass,
    Fail(String),
    Inconclusive(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Outcome {
    verdict: Verdict,
    pending_most: usize,
    digest: u64,
    injected: Injected,
    heavy_deferrals: u32,
    reports: Vec<Report>,
}

fn faults(seed: u64) -> Faults {
    match seed % 3 {
        0 => Faults::default(),
        1 => Faults {
            connect_refused_per_mille: 300,
            reset_per_mille: 50,
            delay_ms_max: 0,
        },
        _ => Faults {
            delay_ms_max: 40,
            ..Faults::default()
        },
    }
}

fn connect_timeouts(seed: u64) -> u16 {
    if seed % 3 == 1 { TIMEOUTS_PER_MILLE } else { 0 }
}

fn heavy_deferrals(seed: u64) -> u16 {
    if seed.is_multiple_of(2) {
        HEAVY_DEFERRALS_PER_MILLE
    } else {
        0
    }
}

async fn heavy_steps(net: &dyn Net) {
    for _ in 0..HEAVY_STEPS {
        poll_fn(|context| net.poll_heavy(context)).await;
    }
}

fn draw(net: &dyn Net, bound: u64) -> u64 {
    let mut bytes = [0_u8; 8];
    net.fill_entropy(&mut bytes).expect("the world's entropy");
    u64::from_le_bytes(bytes) % bound
}

async fn echo(mut stream: Box<dyn ByteStream>) {
    let mut buffer = vec![0_u8; 16 * 1024];
    while let Ok(read @ 1..) = poll_fn(|context| stream.poll_read(context, &mut buffer)).await {
        if write_all(&mut *stream, &buffer[..read]).await.is_err() {
            return;
        }
    }
}

async fn serve(net: Arc<dyn Net>, listener: SimListener) {
    for _ in 0..(CLIENTS + PINNED_MAX) * ATTEMPTS {
        let Ok(stream) = listener.accept().await else {
            return;
        };
        net.spawn(Box::pin(echo(stream))).expect("an echo task");
    }
}

const PAUSE_MS_MAX: u64 = 30;
const CLOSE_MS_MAX: u64 = 200;

async fn roam<F: Future>(net: &dyn Net, drivers: &[SimDriver; 2], future: F) -> F::Output {
    let mut future = pin!(future);
    poll_fn(|context| match draw(net, 3) {
        0 => future.as_mut().poll(context),
        pick => drivers[usize::from(pick == 2)].poll_in(future.as_mut(), context),
    })
    .await
}

async fn turner(net: Arc<dyn Net>, driver: SimDriver, close_ms: Option<u64>) {
    let mut close = pin!(net.sleep_until_ms(close_ms.unwrap_or(u64::MAX)));
    while !driver.is_closed() {
        let mut turned = pin!(driver.turned());
        let closing = poll_fn(|context| {
            if close_ms.is_some() && close.as_mut().poll(context).is_ready() {
                return Poll::Ready(true);
            }
            turned.as_mut().poll(context).map(|_| false)
        })
        .await;
        if closing {
            driver.close();
            return;
        }
        if draw(&*net, 4) == 0 {
            let pause_ms = 1 + draw(&*net, PAUSE_MS_MAX);
            net.sleep_until_ms(net.now_ms() + pause_ms).await.ok();
        }
    }
}

async fn client(net: Arc<dyn Net>, drivers: [SimDriver; 2], mut reports: mpsc::Sender<Report>) {
    let roaming = Arc::clone(&net);
    let report = roam(&*roaming, &drivers, exchanges(net));
    let report = report.await.unwrap_or_else(Report::Failed);
    reports.send(report).await.ok();
}

async fn pinned(net: Arc<dyn Net>, driver: SimDriver, mut reports: mpsc::Sender<Report>) {
    let start_ms = net.now_ms() + draw(&*net, PINNED_START_MS_MAX);
    net.sleep_until_ms(start_ms).await.ok();
    let report = driver.enter(exchanges(net)).await;
    reports
        .send(report.unwrap_or_else(Report::Failed))
        .await
        .ok();
}

async fn exchanges(net: Arc<dyn Net>) -> Result<Report, NetError> {
    let addresses = net.resolve(HOST, 443).await?;
    let address = *addresses.first().ok_or(NetError::Resolve)?;
    let length = 1 + draw(&*net, u64::from(PAYLOAD_BYTES_MAX));
    let mut payload = vec![0_u8; usize::try_from(length).expect("small")];
    net.fill_entropy(&mut payload)?;
    let mut refused = NetError::Refused;
    for _ in 0..ATTEMPTS {
        let started_ms = net.now_ms();
        match net.connect(address).await {
            Ok(mut stream) => {
                heavy_steps(&*net).await;
                let received = exchange(&mut *stream, &payload).await?;
                return Ok(Report::Echoed {
                    equal: received == payload,
                });
            }
            Err(NetError::Timeout) if net.now_ms() - started_ms < CONNECT_TIMEOUT_MS => {
                let waited_ms = net.now_ms() - started_ms;
                return Ok(Report::TimedOutEarly { waited_ms });
            }
            Err(error) => refused = error,
        }
    }
    Err(refused)
}

async fn timer(net: Arc<dyn Net>, mut reports: mpsc::Sender<Report>) {
    let deadline_ms = net.now_ms() + 1 + draw(&*net, TIMER_MS_MAX);
    let report = match net.sleep_until_ms(deadline_ms).await {
        Ok(()) => Report::Woke {
            deadline_ms,
            now_ms: net.now_ms(),
        },
        Err(error) => Report::Failed(error),
    };
    reports.send(report).await.ok();
}

const PANIC_AT_MS_MAX: u64 = 400;
const PLANTED_PANIC: &str = "a planted panic on the loop";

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

async fn panicker(net: Arc<dyn Net>) {
    let at_ms = net.now_ms() + draw(&*net, PANIC_AT_MS_MAX);
    let slept = net.sleep_until_ms(at_ms).await;
    assert!(slept.is_err(), "{PLANTED_PANIC}");
}

async fn storage(net: &dyn Net) -> Result<(), String> {
    let dir = std::path::Path::new("state");
    let bytes = vec![7_u8; 3];
    net.store(dir, "guards", bytes.clone())
        .await
        .map_err(|error| error.to_string())?;
    if net.load(dir, "guards").await != Ok(Some(bytes)) || net.load(dir, "absent").await != Ok(None)
    {
        return Err(String::from("storage lost a value"));
    }
    if net.load(dir, "../guards").await != Err(NetError::Storage(std::io::ErrorKind::InvalidInput))
    {
        return Err(String::from("storage took a path"));
    }
    Ok(())
}

fn run(seed: u64, canary: Option<&str>) -> Outcome {
    quiet_planted_panics();
    let world = World::new(seed);
    assert!(world.arm(canary), "a known canary");
    world.set_faults(faults(seed));
    world.set_connect_timeouts(connect_timeouts(seed));
    world.set_heavy_deferrals(heavy_deferrals(seed));
    let server = SocketAddr::new(IpAddr::V4(Ipv4Addr::new(10, 0, 0, 1)), 443);
    world.name(HOST, &[server.ip()]).expect("a name");
    let listener = world.listen(server).expect("a listener");
    let net = world.net();
    net.spawn(Box::pin(serve(Arc::clone(&net), listener)))
        .expect("the server");
    let (sender, mut receiver) = mpsc::channel(64);
    let pinned_count = u32::try_from(draw(&*net, u64::from(PINNED_MAX) + 1)).expect("small");
    let drivers = [0, 1].map(|_| world.driver().expect("a driver"));
    let close_ms = draw(&*net, CLOSE_MS_MAX);
    for (driver, close_ms) in drivers.iter().zip([Some(close_ms), None]) {
        let turning = turner(Arc::clone(&net), driver.clone(), close_ms);
        net.spawn(Box::pin(turning)).expect("a turner");
    }
    for _ in 0..CLIENTS {
        let roaming = client(Arc::clone(&net), drivers.clone(), sender.clone());
        net.spawn(Box::pin(roaming)).expect("a client");
    }
    for _ in 0..pinned_count {
        let task = pinned(Arc::clone(&net), drivers[1].clone(), sender.clone());
        net.spawn(Box::pin(task)).expect("a pinned client");
    }
    for _ in 0..TIMERS {
        net.spawn(Box::pin(timer(Arc::clone(&net), sender.clone())))
            .expect("a timer");
    }
    net.spawn(Box::pin(panicker(Arc::clone(&net))))
        .expect("a panicking task");
    drop(sender);
    let finished = world.block_on(async {
        let stored = storage(&*net).await;
        let mut reports = Vec::new();
        while let Some(report) = receiver.recv().await {
            reports.push(report);
        }
        (stored, reports)
    });
    let injected = world.injected();
    let (verdict, reports) = match finished {
        Ok((stored, reports)) => {
            let expected = CLIENTS + TIMERS + pinned_count;
            (judge(seed, stored, &reports, expected, injected), reports)
        }
        Err(error) => (Verdict::Fail(error.to_string()), Vec::new()),
    };
    Outcome {
        verdict,
        pending_most: drivers[1].pending_most(),
        digest: world.digest(),
        injected,
        heavy_deferrals: world.heavy_deferrals(),
        reports,
    }
}

fn judge(
    seed: u64,
    stored: Result<(), String>,
    reports: &[Report],
    expected: u32,
    injected: Injected,
) -> Verdict {
    if let Err(reason) = stored {
        return Verdict::Fail(reason);
    }
    let faulty = faults(seed) != Faults::default();
    let mut last_wake_ms = 0;
    let mut echoed = 0;
    for report in reports {
        match *report {
            Report::Echoed { equal: false } => {
                return Verdict::Fail(String::from("an echo differs"));
            }
            Report::Echoed { equal: true } => echoed += 1,
            Report::TimedOutEarly { waited_ms } => {
                return Verdict::Fail(format!("a connect timed out after {waited_ms} ms"));
            }
            Report::Woke {
                deadline_ms,
                now_ms,
            } if now_ms != deadline_ms => {
                return Verdict::Fail(format!("a timer for {deadline_ms} ms woke at {now_ms} ms"));
            }
            Report::Woke { now_ms, .. } if now_ms < last_wake_ms => {
                return Verdict::Fail(String::from("timers woke out of deadline order"));
            }
            Report::Woke { now_ms, .. } => last_wake_ms = now_ms,
            Report::Failed(NetError::Refused | NetError::Reset | NetError::Timeout) if faulty => {}
            Report::Failed(ref error) => return Verdict::Fail(format!("a task failed: {error}")),
        }
    }
    if reports.len() != usize::try_from(expected).expect("small") {
        return Verdict::Fail(String::from("a task never reported"));
    }
    if !faulty && injected != Injected::default() {
        return Verdict::Fail(String::from("a fault came up that nobody asked for"));
    }
    if echoed == 0 {
        return Verdict::Inconclusive(String::from("faults refused or reset every client"));
    }
    Verdict::Pass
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
        total.timeouts += outcome.injected.timeouts;
    }
    if outcomes
        .iter()
        .all(|(_, outcome)| outcome.pending_most <= TURN_EDGES_MAX)
    {
        return Err(format!(
            "no driver ever held more than {TURN_EDGES_MAX} edges at once"
        ));
    }
    if outcomes
        .iter()
        .all(|(_, outcome)| outcome.heavy_deferrals == 0)
    {
        return Err(String::from("no seed put a heavy step off to a later turn"));
    }
    if total.refused == 0 || total.resets == 0 || total.delayed == 0 || total.timeouts == 0 {
        return Err(format!(
            "the seeds asked for faults that never came up: {total:?}"
        ));
    }
    Ok(())
}

fn run_set(canary: Option<&str>) -> Vec<(u64, Outcome)> {
    SEEDS
        .iter()
        .map(|&seed| (seed, run(seed, canary)))
        .collect()
}

#[test]
fn committed_seeds_pass_and_replay() {
    let first = run_set(None);
    let again = run_set(None);
    assert_eq!(first, again, "a seed replayed differently");
    judge_set(&first).unwrap_or_else(|reason| panic!("{reason}"));
    let digests: std::collections::BTreeSet<u64> =
        first.iter().map(|(_, outcome)| outcome.digest).collect();
    assert_eq!(
        digests.len(),
        SEEDS.len(),
        "the digest tells every seed apart"
    );
}

#[test]
fn committed_seeds_catch_every_canary() {
    let mut uncaught = Vec::new();
    for canary in CANARIES {
        match judge_set(&run_set(Some(canary.name))) {
            Err(reason) => println!("canary {}: caught, {reason}", canary.name),
            Ok(()) => uncaught.push(canary.name),
        }
    }
    assert!(
        uncaught.is_empty(),
        "no committed seed catches {uncaught:?}"
    );
}

#[test]
fn the_comparator_sees_a_changed_run() {
    let first = run(1, None);
    let mut changed = first.clone();
    changed.digest ^= 1;
    assert_ne!(first, changed);
    assert_ne!(run(1, None).digest, run(2, None).digest);
}

#[test]
#[ignore = "a hunt: SIM_FROM and SIM_COUNT pick the seeds, SIM_TRACE prints each event"]
fn hunt() {
    let from: u64 = std::env::var("SIM_FROM").map_or(0, |value| value.parse().expect("SIM_FROM"));
    let count: u64 =
        std::env::var("SIM_COUNT").map_or(512, |value| value.parse().expect("SIM_COUNT"));
    let (mut passed, mut inconclusive, mut failed) = (0, 0, Vec::new());
    for seed in from..from + count {
        match run(seed, None).verdict {
            Verdict::Pass => passed += 1,
            Verdict::Inconclusive(_) => inconclusive += 1,
            Verdict::Fail(reason) => failed.push(format!("seed {seed}: {reason}")),
        }
    }
    println!(
        "{count} seeds: {passed} passed, {} failed, {inconclusive} inconclusive",
        failed.len()
    );
    assert!(failed.is_empty(), "{failed:#?}");
}

#[test]
fn the_world_keeps_its_bounds() {
    let world = World::new(9);
    let net = world.net();
    let many =
        vec![IpAddr::V4(Ipv4Addr::LOCALHOST); usize::try_from(ADDRESSES_MAX).expect("small") + 1];
    assert_eq!(
        world.name("many", &many),
        Err(NetError::Full(Bound::Addresses))
    );
    for _ in 0..TASKS_MAX {
        net.spawn(Box::pin(pending())).expect("under the bound");
    }
    assert_eq!(
        net.spawn(Box::pin(async {})),
        Err(NetError::Full(Bound::Tasks))
    );
    let mut context = Context::from_waker(Waker::noop());
    let mut sleeps: Vec<_> = (0..TIMERS_MAX).map(|_| net.sleep_until_ms(10)).collect();
    for sleep in &mut sleeps {
        assert!(sleep.as_mut().poll(&mut context).is_pending());
    }
    let mut past = net.sleep_until_ms(10);
    assert_eq!(
        past.as_mut().poll(&mut context),
        Poll::Ready(Err(NetError::Full(Bound::Timers)))
    );
    let server = SocketAddr::new(IpAddr::V4(Ipv4Addr::new(10, 0, 0, 2)), 80);
    let listener = world.listen(server).expect("a listener");
    assert_eq!(
        world.listen(server).err(),
        Some(NetError::Io(std::io::ErrorKind::AddrInUse))
    );
    let mut streams = Vec::new();
    for _ in 0..SOCKETS_MAX {
        let mut connect = net.connect(server);
        let Poll::Ready(Ok(stream)) = connect.as_mut().poll(&mut context) else {
            panic!("a connect under the bound succeeds at once");
        };
        streams.push(stream);
        if streams.len() % 32 == 0 {
            for _ in 0..32 {
                assert!(listener.poll_accept(&mut context).is_ready());
            }
        }
    }
    let mut over = net.connect(server);
    assert!(matches!(
        over.as_mut().poll(&mut context),
        Poll::Ready(Err(NetError::Full(Bound::Sockets)))
    ));
    let unknown = net.connect(SocketAddr::new(IpAddr::V4(Ipv4Addr::new(10, 0, 0, 3)), 80));
    drop(unknown);
    assert_eq!(
        world.block_on(net.resolve("nowhere", 1)),
        Ok(Err(NetError::Resolve))
    );
}

#[test]
fn a_stalled_world_says_so() {
    let world = World::new(3);
    let net = world.net();
    let stalled = world.block_on(async move {
        let mut stream = net
            .connect(SocketAddr::new(IpAddr::V4(Ipv4Addr::new(10, 0, 0, 4)), 1))
            .await;
        assert_eq!(stream.as_ref().err(), Some(&NetError::Refused));
        if let Ok(stream) = stream.as_mut() {
            drop(poll_fn(|context| stream.poll_read(context, &mut [0_u8; 1])).await);
        }
        pending::<()>().await;
    });
    assert_eq!(stalled, Err(SimError::Stalled { now_ms: 0 }));
}

#[test]
fn a_black_holed_connect_times_out_as_the_runtime_does() {
    let world = World::new(4);
    let net = world.net();
    let dropped = SocketAddr::new(IpAddr::V4(Ipv4Addr::new(10, 0, 0, 5)), 443);
    let _listener = world.listen(dropped).expect("a listener");
    world.black_hole(dropped).expect("under the bound");
    let connected = world
        .block_on(net.connect(dropped))
        .expect("the world runs");
    assert_eq!(connected.err(), Some(NetError::Timeout));
    assert_eq!(world.now_ms(), CONNECT_TIMEOUT_MS);
    for octet in 0..ADDRESSES_MAX - 1 {
        let address = SocketAddr::new(
            IpAddr::V4(Ipv4Addr::new(10, 1, 0, 0)),
            1 + u16::try_from(octet).expect("small"),
        );
        world.black_hole(address).expect("under the bound");
    }
    let over = SocketAddr::new(IpAddr::V4(Ipv4Addr::new(10, 2, 0, 0)), 1);
    assert_eq!(
        world.black_hole(over),
        Err(NetError::Full(Bound::Addresses))
    );
}

struct ReadsTimeOnDrop(Arc<dyn Net>);

impl Drop for ReadsTimeOnDrop {
    fn drop(&mut self) {
        let _ = self.0.now_ms();
    }
}

struct SpawnsOnDrop(Arc<dyn Net>);

impl Drop for SpawnsOnDrop {
    fn drop(&mut self) {
        let reads = ReadsTimeOnDrop(Arc::clone(&self.0));
        let spawned = self.0.spawn(Box::pin(async move {
            let _reads = reads;
            pending::<()>().await;
        }));
        assert!(
            matches!(spawned, Ok(()) | Err(NetError::Shutdown)),
            "a task spawned while the world ends is taken or refused: {spawned:?}"
        );
    }
}

#[test]
fn a_task_dropped_with_the_world_may_spawn() {
    let world = World::new(5);
    let net = world.net();
    net.spawn(Box::pin(async {})).expect("under the bound");
    let guard = SpawnsOnDrop(Arc::clone(&net));
    net.spawn(Box::pin(async move {
        let _guard = guard;
        pending::<()>().await;
    }))
    .expect("under the bound");
    let later = net.sleep_until_ms(1);
    assert_eq!(world.block_on(later), Ok(Ok(())));
    drop(world);
}
