use std::collections::BTreeMap;
use std::future::{Future, poll_fn};
use std::net::{IpAddr, Ipv4Addr, SocketAddr};
use std::path::PathBuf;
use std::pin::Pin;
use std::sync::Arc;
use std::task::Poll;

use anon_rpc_tor::client::{Key, Transport};
use anon_rpc_tor::conn::TlsFailure;
use anon_rpc_tor::rng::Drbg;
use anon_rpc_tor_native::{
    Area, Config, Dirs, Event, Events, Failure, FileDisk, SpanRecord, Storage, Tor, TorStream,
};
use anon_rpc_tor_sim::Draw as _;
use anon_rpc_tor_sim::client::{self, RELAYS};
use anon_rpc_tor_sim::dirauth::{CONSENSUS_LIFETIME_S, OR_PORT};
use anon_rpc_tor_sim::relay::Event as RelayEvent;
use anon_rpc_tor_sim::tls::SimTls;
use anon_rpc_tor_sim::world::NOW_S;
use poll_loop::sim::{Faults, Injected, SimError, World};
use poll_loop::{BoxFuture, ByteStream, Net, NetError};
use sha2_hmac::Sha256;

use crate::disk::{DiskFault, Files, SimDisk};
use crate::plan::{Fault, OpenPlan, OpensAt, Plan, Refresh, network_plan, seeded};
use crate::relays::{MutedLink, Relays};
use crate::upgrade::{self, Planted};

pub const ECHO_PORT: u16 = 443;
pub const ONION_PORT: u16 = 443;
pub const SKEW_S: u64 = 4 * 24 * 3_600;
pub const ONION_PAYLOAD_LEN: usize = 3_000;
pub const ONION_OPEN: u64 = 1_000;
pub const IDLE_MS: u64 = CONSENSUS_LIFETIME_S * 1_000;
pub const WAIT_READ_MS: u64 = 30_000;
pub const REFRESH_SERVED_S: u64 = client::VALID_AFTER_S + 3_600;
pub const REFRESH_WAIT_MS: u64 = (client::REFRESH_WALL_S - NOW_S) * 1_000;
const NO_NETWORK: Faults = Faults {
    connect_refused_per_mille: 1_000,
    reset_per_mille: 0,
    delay_ms_max: 0,
};
const CORRUPT_GUARDS: &[u8] = b"not a guard state file\n";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Opened {
    Echoed {
        matches: bool,
        len: usize,
    },
    Refused(Failure),
    Broke {
        read: usize,
        kind: Option<String>,
        connected: bool,
    },
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Observed {
    pub boot: Option<Result<(), Failure>>,
    pub boot_waiting: Option<Failure>,
    pub moves: Vec<String>,
    pub reboot: Option<Result<(), Failure>>,
    pub opens: BTreeMap<u64, Opened>,
    pub progress: Vec<String>,
    pub spans: Vec<SpanRecord>,
    pub group_spans: Vec<Vec<SpanRecord>>,
    pub ready: u32,
    pub blocked: Vec<Failure>,
    pub stalled: Option<String>,
    pub relay_events: Vec<RelayEvent>,
    pub injected: Option<Injected>,
    pub files: Files,
    pub warm: Option<Result<(), Failure>>,
    pub warm_stalled: Option<String>,
    pub world_digest: u64,
    pub boot_ms: u64,
    pub done_ms: u64,
    pub muted_links: Vec<MutedLink>,
    pub end_ms: u64,
    pub planted: Vec<Planted>,
    pub warm_old_reads: Option<u32>,
    pub refresh: Option<RefreshSeen>,
    pub local: Vec<(Option<Failure>, u64)>,
    pub padding: anon_rpc_tor_sim::relay::PaddingLog,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RefreshSeen {
    pub appends: u32,
    pub mirror_mismatches: u32,
    pub unstored: usize,
    pub restart: Option<Result<(), Failure>>,
    pub restart_stalled: Option<String>,
    pub restart_echoed: bool,
    pub refetched_whole: usize,
    pub restart_unstored: usize,
}

pub struct Outcome {
    pub seed: u64,
    pub plan: Plan,
    pub digest: [u8; 32],
    pub observed: Observed,
}

struct SimTransport {
    digests: BTreeMap<SocketAddr, [u8; 32]>,
}

impl Transport for SimTransport {
    type Tls = SimTls;

    fn start(
        &mut self,
        address: SocketAddr,
        rng: &mut Drbg,
        _wall_s: u64,
    ) -> Result<SimTls, TlsFailure> {
        let digest = self.digests.get(&address).copied();
        Ok(SimTls::new(digest.unwrap_or_else(|| rng.array())))
    }
}

fn socket(index: usize) -> SocketAddr {
    let [a, b, c, d] = client::address(index);
    SocketAddr::new(IpAddr::V4(Ipv4Addr::new(a, b, c, d)), OR_PORT)
}

fn disk_fault(plan: &Plan) -> DiskFault {
    if let Some(refresh) = plan.refresh {
        return match refresh {
            Refresh::Clean => DiskFault::None,
            Refresh::AppendFull => DiskFault::AppendFull,
            Refresh::AppendRefused => DiskFault::AppendRefused,
            Refresh::PowerLossCut => DiskFault::PowerLossCut,
            Refresh::PowerLossPartial => DiskFault::PowerLossPartial,
            Refresh::CacheDeleted => DiskFault::CacheDeleted,
        };
    }
    match plan.fault {
        Fault::FullDisk => DiskFault::Full,
        Fault::PermissionDenied => DiskFault::PermissionDenied,
        Fault::TearGuards => DiskFault::TearGuards,
        Fault::RenameFails => DiskFault::RenameFails,
        Fault::RemoveFails => DiskFault::RemoveFails,
        Fault::LockFails => DiskFault::LockFails,
        _ => DiskFault::None,
    }
}

fn first_files(fault: Fault) -> Files {
    let mut files = Files::default();
    if fault == Fault::CorruptState {
        files
            .map
            .insert((Area::State, "guards".to_owned()), CORRUPT_GUARDS.to_vec());
    }
    files
}

#[expect(
    clippy::disallowed_types,
    reason = "the scenario arms an entropy failure for one call from outside the world's tasks"
)]
pub struct Starved {
    inner: Arc<dyn Net>,
    starved: Arc<std::sync::atomic::AtomicBool>,
}

impl Starved {
    fn starve(&self, on: bool) {
        self.starved.store(on, std::sync::atomic::Ordering::SeqCst);
    }
}

impl Net for Starved {
    fn now_ms(&self) -> u64 {
        self.inner.now_ms()
    }

    fn unix_time_s(&self) -> u64 {
        self.inner.unix_time_s()
    }

    fn fill_entropy(&self, out: &mut [u8]) -> Result<(), NetError> {
        if self.starved.load(std::sync::atomic::Ordering::SeqCst) {
            return Err(NetError::Failed("the entropy source failed"));
        }
        self.inner.fill_entropy(out)
    }

    fn sleep_until_ms(&self, deadline_ms: u64) -> BoxFuture<Result<(), NetError>> {
        self.inner.sleep_until_ms(deadline_ms)
    }

    fn spawn(&self, task: BoxFuture<()>) -> Result<(), NetError> {
        self.inner.spawn(task)
    }

    fn spawn_host(&self, task: BoxFuture<()>) -> Result<(), NetError> {
        self.inner.spawn_host(task)
    }

    fn resolve(&self, host: &str, port: u16) -> BoxFuture<Result<Vec<SocketAddr>, NetError>> {
        self.inner.resolve(host, port)
    }

    fn connect(&self, address: SocketAddr) -> BoxFuture<Result<Box<dyn ByteStream>, NetError>> {
        self.inner.connect(address)
    }

    fn load(&self, key: &str) -> BoxFuture<Result<Option<Vec<u8>>, NetError>> {
        self.inner.load(key)
    }

    fn store(&self, key: &str, bytes: Vec<u8>) -> BoxFuture<Result<(), NetError>> {
        self.inner.store(key, bytes)
    }
}

pub struct Started {
    pub world: World,
    pub relays: Relays,
    pub tor: Tor,
    pub net: Arc<dyn Net>,
    starved: Arc<Starved>,
    pub disk: SimDisk,
    onion: Option<String>,
    config: Config,
    digests: BTreeMap<SocketAddr, [u8; 32]>,
}

pub const FIRST_HOLDER: u64 = 1;

impl Started {
    pub fn launch(&self, seed: u64, holder: u64) -> Tor {
        let mut storage = Storage::inline(self.disk.holder(holder), seed);
        storage.arm(self.config.armed);
        let transport = SimTransport {
            digests: self.digests.clone(),
        };
        Tor::start_with(
            Arc::clone(&self.net),
            self.config.clone(),
            storage,
            transport,
        )
        .expect("the driver starts")
    }
}

pub fn start(seed: u64, plan: &Plan, files: Files, armed: Option<&'static str>) -> Started {
    start_serving(seed, plan, files, armed, REFRESH_SERVED_S)
}

pub fn start_holding(
    seed: u64,
    plan: &Plan,
    armed: Option<&'static str>,
    backlog_bytes_max: usize,
) -> Started {
    let mut started = start(seed, plan, Files::default(), armed);
    started.config.backlog_bytes_max = backlog_bytes_max;
    started.tor = started.launch(seed, FIRST_HOLDER + 1);
    started
}

fn sim_disk(seed: u64, plan: &Plan, files: Files, refreshed_at_s: u64) -> SimDisk {
    let disk = SimDisk::new(files, disk_fault(plan));
    if matches!(plan.refresh, Some(Refresh::Clean | Refresh::CacheDeleted)) {
        disk.mirror_to(FileDisk::new(mirror_dirs(seed, refreshed_at_s)));
    }
    disk
}

fn mirror_root(seed: u64, refreshed_at_s: u64) -> PathBuf {
    std::env::temp_dir().join(format!(
        "anon-rpc-tor-native-sim-{}-{seed}-{refreshed_at_s}",
        std::process::id()
    ))
}

fn mirror_dirs(seed: u64, refreshed_at_s: u64) -> Dirs {
    let root = mirror_root(seed, refreshed_at_s);
    Dirs::under(&root.join("data"), &root.join("cache"))
}

fn sim_world(seed: u64, plan: &Plan) -> World {
    let world = World::new(seed);
    let skew = if plan.fault == Fault::ClockSkew {
        SKEW_S
    } else {
        0
    };
    world.set_unix_time_s(NOW_S + skew);
    if plan.fault == Fault::NoNetwork {
        world.set_faults(NO_NETWORK);
    }
    if plan.fault == Fault::LoopFaults {
        world.set_faults(Faults {
            connect_refused_per_mille: 150,
            reset_per_mille: 2,
            delay_ms_max: 400,
        });
    }
    world
}

fn start_serving(
    seed: u64,
    plan: &Plan,
    files: Files,
    armed: Option<&'static str>,
    refreshed_at_s: u64,
) -> Started {
    let world = sim_world(seed, plan);
    let sim = client::world(seed, &network_plan(plan));
    let refreshed = plan
        .refresh
        .map(|_| client::refresh_docs(&network_plan(plan), &sim));
    let refused = match plan.fault {
        Fault::RefusedConnect { relay } => Some(relay),
        _ => None,
    };
    let listeners = (0..RELAYS)
        .filter(|index| Some(*index) != refused)
        .map(|index| (index, world.listen(socket(index)).expect("a free address")))
        .collect();
    if let Fault::BlackHole { relay } = plan.fault {
        world.black_hole(socket(relay)).expect("one address");
    }
    let muted = match plan.fault {
        Fault::MuteRelay { relay } => Some(relay),
        _ => None,
    };
    let digests: BTreeMap<SocketAddr, [u8; 32]> = (0..RELAYS)
        .map(|index| (socket(index), sim.net.relays[index].identity.tls_digest))
        .collect();
    let mut config = Config::with_network(client::config(&sim));
    config.armed = armed;
    let disk = sim_disk(seed, plan, files, refreshed_at_s);
    let starved = Arc::new(Starved {
        inner: world.net(),
        starved: Arc::default(),
    });
    let net: Arc<dyn Net> = starved.clone();
    let tor = Tor::start_with(
        Arc::clone(&net),
        config.clone(),
        {
            let mut storage = Storage::inline(disk.holder(FIRST_HOLDER), seed);
            storage.arm(armed);
            storage
        },
        SimTransport {
            digests: digests.clone(),
        },
    )
    .expect("the driver starts");
    let onion = sim.net.onion.as_ref().map(|service| service.name.clone());
    let mut relays = Relays::new(sim.net, listeners, Arc::clone(&net), muted);
    if let Some(docs) = refreshed {
        relays.refresh_at(refreshed_at_s, docs);
    }
    Started {
        world,
        relays,
        tor,
        net,
        starved,
        disk,
        onion,
        config,
        digests,
    }
}

pub fn payload(seed: u64, request: u64, len: usize) -> Vec<u8> {
    let mut rng = seeded(seed ^ request.rotate_left(17), b"payload");
    (0..len)
        .map(|_| u8::try_from(rng.draw(256)).expect("a byte"))
        .collect()
}

async fn write_all(stream: &mut TorStream, bytes: &[u8]) -> Result<(), NetError> {
    let mut at = 0;
    // Bound: each turn writes at least one byte or returns the error.
    while at < bytes.len() {
        at += poll_fn(|cx| stream.poll_write(cx, &bytes[at..])).await?;
    }
    Ok(())
}

async fn echo(
    net: Arc<dyn Net>,
    tor: Tor,
    host: String,
    port: u16,
    sent: Vec<u8>,
    read_delay_ms: u64,
) -> Opened {
    let mut stream = match tor.connect(&host, port).await {
        Ok(stream) => stream,
        Err(failure) => return Opened::Refused(failure),
    };
    let mut echoed = Vec::new();
    if let Err(error) = write_all(&mut stream, &sent).await {
        return broke(&stream, &echoed, &error);
    }
    if read_delay_ms > 0 {
        let _ = net.sleep_until_ms(net.now_ms() + read_delay_ms).await;
    }
    let mut buf = vec![0_u8; 4096];
    // Bound: each turn reads at least one byte or returns.
    while echoed.len() < sent.len() {
        match poll_fn(|cx| stream.poll_read(cx, &mut buf)).await {
            Ok(0) => {
                return broke(
                    &stream,
                    &echoed,
                    &NetError::Io(std::io::ErrorKind::UnexpectedEof),
                );
            }
            Err(error) => return broke(&stream, &echoed, &error),
            Ok(read) => echoed.extend_from_slice(&buf[..read]),
        }
    }
    Opened::Echoed {
        matches: echoed == sent,
        len: echoed.len(),
    }
}

fn broke(stream: &TorStream, echoed: &[u8], error: &NetError) -> Opened {
    match stream.end_kind() {
        Some(kind) if stream.is_connected() => assert_eq!(
            *error,
            NetError::Reset,
            "a connected stream that ended with {kind:?} read {error}"
        ),
        Some(kind) => assert_eq!(
            *error,
            NetError::Failed(kind.name()),
            "a stream refused before CONNECTED with {kind:?} read {error}"
        ),
        None => {}
    }
    Opened::Broke {
        read: echoed.len(),
        kind: stream.end_kind().map(|kind| kind.name().to_owned()),
        connected: stream.is_connected(),
    }
}

async fn join_all<T>(mut futures: Vec<BoxFuture<T>>) -> Vec<T> {
    let mut done: Vec<Option<T>> = futures.iter().map(|_| None).collect();
    poll_fn(|cx| {
        for (future, slot) in futures.iter_mut().zip(done.iter_mut()) {
            if slot.is_none()
                && let Poll::Ready(value) = future.as_mut().poll(cx)
            {
                *slot = Some(value);
            }
        }
        if done.iter().all(Option::is_some) {
            Poll::Ready(())
        } else {
            Poll::Pending
        }
    })
    .await;
    done.into_iter()
        .map(|slot| slot.expect("every future finished"))
        .collect()
}

async fn boot_without_network(tor: &Tor, net: &Arc<dyn Net>, observed: &mut Observed) -> bool {
    let mut boot = std::pin::pin!(tor.bootstrap());
    let mut deadline = net.sleep_until_ms(net.now_ms() + WAIT_READ_MS);
    let early = poll_fn(|cx| {
        if let Poll::Ready(ended) = boot.as_mut().poll(cx) {
            return Poll::Ready(Some(ended));
        }
        deadline.as_mut().poll(cx).map(|_| None)
    })
    .await;
    observed.boot_waiting = tor.boot_waiting().await;
    let booted = match early {
        Some(ended) => ended,
        None => boot.await,
    };
    observed.boot = Some(booted.clone());
    booted.is_ok()
}

async fn boot(tor: &Tor, plan: &Plan, observed: &mut Observed) -> bool {
    let booted = tor.bootstrap().await;
    let corrupted = booted
        .as_ref()
        .err()
        .is_some_and(Failure::is_corrupted_state);
    observed.boot = Some(booted.clone());
    if corrupted && plan.fault == Fault::CorruptState {
        observed.moves = tor.recover().await.unwrap_or_default();
        let again = tor.bootstrap().await;
        observed.reboot = Some(again.clone());
        return again.is_ok();
    }
    booted.is_ok()
}

#[derive(Clone)]
struct Ctx {
    tor: Tor,
    net: Arc<dyn Net>,
    starved: Arc<Starved>,
    onion: Option<String>,
}

fn opens(seed: u64, plan: &Plan, started: &Ctx, groups: &[Tor]) -> Vec<(u64, BoxFuture<Opened>)> {
    let mut futures: Vec<(u64, BoxFuture<Opened>)> = Vec::new();
    for (index, open) in plan.opens.iter().enumerate() {
        let OpenPlan {
            group,
            payload_len,
            read_delay_ms,
        } = *open;
        let request = u64::try_from(index).expect("few opens");
        let tor = groups[usize::try_from(group).expect("few groups")].clone();
        let host = format!("iso{group}-req{request}.sim");
        let sent = payload(seed, request, payload_len);
        let future = echo(
            Arc::clone(&started.net),
            tor,
            host,
            ECHO_PORT,
            sent,
            read_delay_ms,
        );
        futures.push((request, Box::pin(future)));
    }
    if let Some(onion) = &started.onion {
        let sent = payload(seed, ONION_OPEN, ONION_PAYLOAD_LEN);
        let future = echo(
            Arc::clone(&started.net),
            groups[0].clone(),
            onion.clone(),
            ONION_PORT,
            sent,
            0,
        );
        futures.push((ONION_OPEN, Box::pin(future)));
    }
    futures
}

struct Groups {
    handles: Vec<Tor>,
    watches: Vec<Events>,
    spans: Vec<Vec<SpanRecord>>,
}

impl Groups {
    fn new(started: &Ctx) -> Groups {
        let handles: Vec<Tor> = (0..crate::plan::GROUPS)
            .map(|_| started.tor.isolated())
            .collect();
        started.starved.starve(true);
        let nobody = started.tor.isolated();
        started.starved.starve(false);
        let mut watches: Vec<Events> = handles.iter().map(Tor::events).collect();
        watches.push(nobody.events());
        let spans = vec![Vec::new(); watches.len()];
        Groups {
            handles,
            watches,
            spans,
        }
    }

    async fn watch(&mut self) {
        poll_fn(|cx| {
            for (watch, seen) in self.watches.iter_mut().zip(&mut self.spans) {
                // Bound: the event queue holds at most EVENTS_QUEUE_MAX events.
                while let Poll::Ready(Some(event)) = watch.poll_next(cx) {
                    if let Event::Span(span) = event {
                        seen.push(span);
                    }
                }
            }
            Poll::Ready(())
        })
        .await;
    }

    async fn open(&mut self, seed: u64, plan: &Plan, started: &Ctx) -> BTreeMap<u64, Opened> {
        self.watch().await;
        let (requests, futures): (Vec<u64>, Vec<BoxFuture<Opened>>) =
            opens(seed, plan, started, &self.handles)
                .into_iter()
                .unzip();
        let results = join_all(futures).await;
        self.watch().await;
        requests.into_iter().zip(results).collect()
    }
}

async fn scenario(seed: u64, plan: Plan, started: Ctx) -> Observed {
    let mut observed = Observed::default();
    let started_ms = started.net.now_ms();
    let mut groups = Groups::new(&started);
    for open in &plan.local {
        let asked_ms = started.net.now_ms();
        let failure = started.tor.connect(&open.host, open.port).await.err();
        observed
            .local
            .push((failure, started.net.now_ms() - asked_ms));
    }
    if plan.opens_at == OpensAt::BeforeBoot {
        observed.opens = groups.open(seed, &plan, &started).await;
    }
    let booted = if plan.fault == Fault::NoNetwork {
        boot_without_network(&started.tor, &started.net, &mut observed).await
    } else {
        boot(&started.tor, &plan, &mut observed).await
    };
    observed.boot_ms = started.net.now_ms() - started_ms;
    if booted && plan.refresh.is_some() {
        let net = &started.net;
        let _ = net.sleep_until_ms(net.now_ms() + REFRESH_WAIT_MS).await;
    }
    if booted && plan.opens_at == OpensAt::AfterBoot {
        observed.opens = groups.open(seed, &plan, &started).await;
        if plan.idle {
            let net = &started.net;
            let _ = net.sleep_until_ms(net.now_ms() + IDLE_MS).await;
        }
    }
    observed.done_ms = started.net.now_ms() - started_ms;
    groups.watch().await;
    observed.group_spans = groups.spans;
    started.tor.close().await;
    observed
}

fn collect(event: Event, observed: &mut Vec<Event>) {
    observed.push(event);
}

pub fn drive<F: Future<Output = Observed>>(
    started: &mut Started,
    scenario: F,
) -> (Result<Observed, SimError>, Vec<Event>) {
    let mut events = started.tor.events();
    let mut seen = Vec::new();
    let relays = &mut started.relays;
    let mut scenario = Box::pin(scenario);
    let result = started.world.block_on(poll_fn(|cx| {
        relays.poll(cx);
        // Bound: the event queue holds at most EVENTS_QUEUE_MAX events.
        while let Poll::Ready(Some(event)) = events.poll_next(cx) {
            collect(event, &mut seen);
        }
        Pin::as_mut(&mut scenario).poll(cx)
    }));
    (result, seen)
}

fn absorb(observed: &mut Observed, events: Vec<Event>) {
    for event in events {
        match event {
            Event::Progress(text) => observed.progress.push(text),
            Event::Span(span) => observed.spans.push(span),
            Event::Ready => observed.ready += 1,
            Event::Blocked(failure) => observed.blocked.push(failure),
        }
    }
}

struct Warm {
    boot: Option<Result<(), Failure>>,
    stalled: Option<String>,
    old_reads: u32,
}

fn warm_run(seed: u64, plan: &Plan, files: Files, armed: Option<&'static str>) -> Warm {
    let mut files = files;
    files.crashed = false;
    files.old_reads = 0;
    let warm_plan = Plan {
        fault: Fault::None,
        opens: Vec::new(),
        onion: None,
        upgrade: None,
        ..plan.clone()
    };
    let mut started = start(seed ^ 1, &warm_plan, files, armed);
    let tor = started.tor.clone();
    let (result, _) = drive(&mut started, async move {
        let booted = tor.bootstrap().await;
        tor.close().await;
        Observed {
            boot: Some(booted),
            ..Observed::default()
        }
    });
    let old_reads = started.disk.files().old_reads;
    match result {
        Ok(observed) => Warm {
            boot: observed.boot,
            stalled: None,
            old_reads,
        },
        Err(error) => Warm {
            boot: None,
            stalled: Some(error.to_string()),
            old_reads,
        },
    }
}

fn md_files(files: &Files) -> BTreeMap<Key, Vec<u8>> {
    let name = (Area::Cache, Key::Microdescs.file_name().to_owned());
    files
        .map
        .get(&name)
        .map(|bytes| (Key::Microdescs, bytes.clone()))
        .into_iter()
        .collect()
}

fn refresh_seen(seed: u64, plan: &Plan, files: &Files, armed: Option<&'static str>) -> RefreshSeen {
    let network = network_plan(plan);
    let docs = client::refresh_docs(&network, &client::world(seed, &network));
    let stored = md_files(files);
    let whole = client::stored_md_digests(&stored, &docs);
    let mut refreshed = RefreshSeen {
        appends: files.appends,
        mirror_mismatches: files.mirror_mismatches,
        unstored: client::md_file_check(&stored, &docs, false).unstored,
        ..RefreshSeen::default()
    };
    let mut kept = files.clone();
    kept.crashed = false;
    let restart_plan = Plan {
        refresh: Some(Refresh::Clean),
        ..plan.clone()
    };
    let mut started = start_serving(seed, &restart_plan, kept, armed, 0);
    let tor = started.tor.clone();
    let net = Arc::clone(&started.net);
    let sent = payload(seed, 0, crate::plan::REFRESH_PAYLOAD_LEN);
    let (result, _) = drive(&mut started, async move {
        let booted = tor.bootstrap().await;
        let mut observed = Observed {
            boot: Some(booted.clone()),
            ..Observed::default()
        };
        if booted.is_ok() {
            let opened = echo(
                net,
                tor.clone(),
                String::from("iso0-req0.sim"),
                ECHO_PORT,
                sent,
                0,
            )
            .await;
            observed.opens.insert(0, opened);
        }
        tor.close().await;
        observed
    });
    match result {
        Ok(observed) => {
            refreshed.restart = observed.boot;
            refreshed.restart_echoed = matches!(
                observed.opens.get(&0),
                Some(Opened::Echoed { matches: true, .. })
            );
        }
        Err(error) => refreshed.restart_stalled = Some(error.to_string()),
    }
    refreshed.refetched_whole = client::md_requests(&started.relays.net.events)
        .filter(|digest| whole.contains(digest))
        .count();
    let restarted = md_files(&started.disk.files());
    refreshed.restart_unstored = client::md_file_check(&restarted, &docs, false).unstored;
    refreshed.mirror_mismatches += started.disk.files().mirror_mismatches;
    refreshed
}

fn remove_mirrors(seed: u64) {
    for refreshed_at_s in [REFRESH_SERVED_S, 0] {
        let _ = std::fs::remove_dir_all(mirror_root(seed, refreshed_at_s));
    }
}

pub fn run(seed: u64, plan: Plan, armed: Option<&'static str>) -> Outcome {
    let (files, planted) = match plan.upgrade {
        Some(kind) => upgrade::files(seed, &plan, kind),
        None => (first_files(plan.fault), Vec::new()),
    };
    let mut started = start(seed, &plan, files, armed);
    let ctx = Ctx {
        tor: started.tor.clone(),
        net: Arc::clone(&started.net),
        starved: Arc::clone(&started.starved),
        onion: started.onion.clone(),
    };
    let (result, events) = drive(&mut started, scenario(seed, plan.clone(), ctx));
    let mut observed = match result {
        Ok(observed) => observed,
        Err(error) => Observed {
            stalled: Some(error.to_string()),
            ..Observed::default()
        },
    };
    absorb(&mut observed, events);
    observed.relay_events = std::mem::take(&mut started.relays.net.events);
    observed.muted_links = std::mem::take(&mut started.relays.muted_links);
    started.relays.judge_silence();
    observed.padding = std::mem::take(&mut started.relays.net.padding);
    observed.end_ms = started.world.now_ms();
    observed.injected = Some(started.world.injected());
    observed.world_digest = started.world.digest();
    observed.files = started.disk.files();
    observed.planted = planted;
    if plan.warm && observed.stalled.is_none() {
        let warm = warm_run(seed, &plan, observed.files.clone(), armed);
        observed.warm = warm.boot;
        observed.warm_stalled = warm.stalled;
        observed.warm_old_reads = Some(warm.old_reads);
    }
    if plan.refresh.is_some() && observed.stalled.is_none() {
        observed.refresh = Some(refresh_seen(seed, &plan, &observed.files, armed));
    }
    if plan.refresh.is_some() {
        remove_mirrors(seed);
    }
    let mut digest = Sha256::new();
    digest.update(format!("{seed} {plan:?} {observed:?}").as_bytes());
    Outcome {
        seed,
        plan,
        digest: digest.finalize(),
        observed,
    }
}
