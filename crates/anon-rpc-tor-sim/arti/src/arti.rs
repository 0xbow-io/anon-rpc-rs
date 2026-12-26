use std::cell::RefCell;
use std::collections::VecDeque;
use std::io;
use std::net::{IpAddr, Ipv4Addr, SocketAddr};
use std::pin::Pin;
use std::rc::Rc;
use std::sync::{Arc, Mutex, MutexGuard};
use std::task::{Context, Poll, Waker};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use anon_rpc_tor::cell::{self, CIRC_ID_LEN, CIRC_ID_LEN_VERSIONS, Command, RawCell};
use anon_rpc_tor::circuit::Ntor3Request;
use anon_rpc_tor::crypt::Body;
use anon_rpc_tor::relay::RelayCommand;
use anon_rpc_tor::rng::Drbg;
use futures::io::{AsyncRead, AsyncReadExt, AsyncWrite, AsyncWriteExt};
use futures::task::SpawnExt as _;
use safelog::MaybeSensitive;
use sha2_hmac::Sha256;
use tor_error::HasKind;
use tor_linkspec::{ChannelMethod, OwnedChanTarget, OwnedCircTarget};
use tor_llcrypto::pk::curve25519::PublicKey as NtorPublic;
use tor_llcrypto::pk::ed25519::Ed25519Identity;
use tor_llcrypto::pk::rsa::RsaIdentity;
use tor_proto::ClientTunnel;
use tor_proto::channel::Channel;
use tor_proto::circuit::CircParameters;
use tor_proto::client::circuit::{PendingClientTunnel, TimeoutEstimator};
use tor_proto::memquota::{ChannelAccount, SpecificAccount};
use tor_proto::peer::PeerAddr;
use tor_rtcompat::{Runtime, StreamOps, ToplevelBlockOn};
use tor_rtmock::MockRuntime;
use tor_rtmock::simple_time::SimpleMockTimeProvider;

use anon_rpc_tor_sim::Draw;
use anon_rpc_tor_sim::relay::{CELLS_PER_STEP_MAX, Link, Network};
#[cfg(feature = "bench")]
use anon_rpc_tor_sim::world::Timing;
use anon_rpc_tor_sim::world::{
    self, Failure, Fault, Kind as HopKind, NOW_S, Observer, Plan, STEP_MS, STEPS_MAX, seeded,
};

const RELAY_PORT: u16 = 9001;
const ECHO_HOST: &str = "echo.sim";
const ECHO_PORT: u16 = 443;
const BUILD_TIMEOUT_S: u64 = 60;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sent {
    Link(u8),
    Relay {
        early: bool,
        hop: Option<usize>,
        command: Option<u8>,
    },
}

struct Tap {
    network: Network,
    link: Link,
    sent: Vec<Sent>,
    data: Vec<Vec<u8>>,
    diverged: Option<usize>,
}

impl Tap {
    fn new(network: Network) -> Self {
        Self {
            network,
            link: Link::new(0),
            sent: Vec::new(),
            data: Vec::new(),
            diverged: None,
        }
    }

    fn observe(&mut self, sent: &[u8], replied: &[u8]) {
        self.link.from_client.extend_from_slice(sent);
        self.tap_serve();
        if self.diverged.is_none() && replied != self.link.to_client.as_slice() {
            self.diverged = Some(self.sent.len());
        }
        self.link.to_client.clear();
    }

    fn tap_serve(&mut self) {
        for _ in 0..CELLS_PER_STEP_MAX {
            let circ_id_len = if self.link.open {
                CIRC_ID_LEN
            } else {
                CIRC_ID_LEN_VERSIONS
            };
            let decoded = cell::decode(&self.link.from_client, circ_id_len)
                .expect("the client sends cells the codec reads");
            let Some((raw, used)) = decoded else { return };
            let (circ_id, command, body) = (raw.circ_id, raw.command, raw.body.to_owned());
            self.link.from_client.drain(..used);
            let raw = RawCell {
                circ_id,
                command,
                body: &body,
            };
            let sent = if matches!(command, Command::Relay | Command::RelayEarly) {
                let (hop, relay_command) = self.tap_relay(&raw);
                Sent::Relay {
                    early: command == Command::RelayEarly,
                    hop,
                    command: relay_command,
                }
            } else {
                self.network.on_cell(&mut self.link, &raw);
                Sent::Link(command as u8)
            };
            self.sent.push(sent);
        }
        panic!("more than {CELLS_PER_STEP_MAX} cells in one step");
    }

    fn tap_relay(&mut self, raw: &RawCell<'_>) -> (Option<usize>, Option<u8>) {
        let Some(&first) = self.link.circuits.get(&raw.circ_id) else {
            return (None, None);
        };
        let mut body: Body = raw.body.try_into().expect("a fixed cell body");
        let mut at = first;
        for depth in 0..self.network.hops.len() {
            let layer = &mut self.network.hop(at).layer;
            if let Some(tag) = layer.decrypt_forward(raw.command as u8, &mut body) {
                let format = layer.format();
                let cell = format.decode(&body).ok();
                let command = cell.as_ref().map(|cell| cell.command);
                let stream = cell.map_or(0, |cell| cell.stream_id);
                self.network.handle(&mut self.link, at, &body);
                if command == Some(RelayCommand::Data as u8) && self.network.hops[at].is_some() {
                    self.network.count_data(&mut self.link, at, &tag);
                    self.network.count_stream_data(&mut self.link, at, stream);
                }
                return (Some(depth), command);
            }
            let Some(next) = self.network.hop(at).next else {
                self.network.destroy_from_first(&mut self.link, first);
                return (None, None);
            };
            at = next;
        }
        panic!("a hop chain longer than every hop");
    }
}

struct Shared(Rc<RefCell<Tap>>);

impl Observer for Shared {
    fn served(&mut self, sent: &[u8], replied: &[u8]) {
        self.0.borrow_mut().observe(sent, replied);
    }

    fn data(&mut self, data: &[u8]) {
        self.0.borrow_mut().data.push(data.to_vec());
    }
}

struct Wire {
    real: Network,
    link: Link,
    tap: Tap,
}

impl Wire {
    fn serve(&mut self, bytes: &[u8]) {
        let before = self.link.to_client.len();
        self.link.from_client.extend_from_slice(bytes);
        self.real.serve(&mut self.link);
        let replied = self.link.to_client.get(before..).unwrap_or_default();
        self.tap.observe(bytes, replied);
    }

    fn deliver(&mut self, rng: &mut Drbg) -> Vec<u8> {
        let available = self.link.to_client.len();
        let take = if available == 0 {
            0
        } else {
            1 + usize::try_from(rng.draw(available as u64)).expect("fits")
        };
        self.link.to_client.drain(..take).collect()
    }
}

pub struct Observed {
    pub plan: Plan,
    pub digest: [u8; 32],
    pub sent: Vec<Sent>,
    pub data: Vec<Vec<u8>>,
    pub diverged: Option<usize>,
    pub result: Result<Vec<u8>, Failure>,
}

pub fn ours(seed: u64) -> Observed {
    ours_plan(seed, world::plan(seed))
}

fn ours_plan(seed: u64, plan: Plan) -> Observed {
    let tap = Rc::new(RefCell::new(Tap::new(world::world(seed, &plan))));
    let (outcome, _) =
        world::run_plan_observed(seed, plan.clone(), Box::new(Shared(Rc::clone(&tap))));
    let tap = Rc::into_inner(tap)
        .expect("the driver drops its observer when the run ends")
        .into_inner();
    Observed {
        plan,
        digest: outcome.digest,
        sent: tap.sent,
        data: tap.data,
        diverged: tap.diverged,
        result: outcome.result,
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ArtiFailure {
    Error { kind: String, detail: String },
    Stalled,
    Violated(&'static str),
}

impl ArtiFailure {
    pub fn kind(&self) -> Option<&str> {
        match self {
            Self::Error { kind, .. } => Some(kind),
            Self::Stalled | Self::Violated(_) => None,
        }
    }

    fn of(error: &tor_proto::Error) -> Self {
        Self::Error {
            kind: format!("{:?}", error.kind()),
            detail: error.to_string(),
        }
    }

    fn of_io(error: &io::Error) -> Self {
        let inner = error
            .get_ref()
            .and_then(|inner| inner.downcast_ref::<tor_proto::Error>());
        match inner {
            Some(inner) => Self::of(inner),
            None => Self::Error {
                kind: format!("io {:?}", error.kind()),
                detail: error.to_string(),
            },
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Exit {
    pub reactor: &'static str,
    pub failure: Option<ArtiFailure>,
}

pub struct ArtiOutcome {
    pub plan: Plan,
    pub sent: Vec<Sent>,
    pub diverged: Option<usize>,
    pub exits: Vec<Exit>,
    pub result: Result<Vec<u8>, ArtiFailure>,
}

impl ArtiOutcome {
    pub fn cause(&self) -> Option<&ArtiFailure> {
        let failure = self.result.as_ref().err()?;
        let reactor = self.exits.iter().find_map(|exit| exit.failure.as_ref());
        Some(reactor.unwrap_or(failure))
    }
}

#[derive(Default)]
pub(crate) struct PipeState {
    pub(crate) to_relay: Vec<u8>,
    pub(crate) to_client: VecDeque<u8>,
    pub(crate) reader: Option<Waker>,
}

#[derive(Clone, Default)]
pub(crate) struct Pipe(Arc<Mutex<PipeState>>);

impl Pipe {
    pub(crate) fn state(&self) -> MutexGuard<'_, PipeState> {
        self.0.lock().expect("the pipe lock is never poisoned")
    }
}

impl AsyncRead for Pipe {
    fn poll_read(
        self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: &mut [u8],
    ) -> Poll<io::Result<usize>> {
        let mut state = self.state();
        if state.to_client.is_empty() {
            state.reader = Some(cx.waker().clone());
            return Poll::Pending;
        }
        let len = std::io::Read::read(&mut state.to_client, buf)?;
        Poll::Ready(Ok(len))
    }
}

impl AsyncWrite for Pipe {
    fn poll_write(
        self: Pin<&mut Self>,
        _cx: &mut Context<'_>,
        buf: &[u8],
    ) -> Poll<io::Result<usize>> {
        self.state().to_relay.extend_from_slice(buf);
        Poll::Ready(Ok(buf.len()))
    }

    fn poll_flush(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        Poll::Ready(Ok(()))
    }

    fn poll_close(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        Poll::Ready(Ok(()))
    }
}

impl StreamOps for Pipe {}

pub(crate) struct Timeouts;

impl TimeoutEstimator for Timeouts {
    fn circuit_build_timeout(&self, _length: usize) -> Duration {
        Duration::from_secs(BUILD_TIMEOUT_S)
    }
}

pub(crate) struct Script {
    pub(crate) guard: OwnedChanTarget,
    pub(crate) address: SocketAddr,
    pub(crate) tls_cert: Vec<u8>,
    pub(crate) hops: Vec<(HopKind, OwnedCircTarget)>,
    pub(crate) params: CircParameters,
    streams: usize,
    data: Vec<Vec<u8>>,
    pub(crate) now: SystemTime,
}

pub(crate) type Reactors = Arc<Mutex<Vec<Exit>>>;

struct Done {
    result: Result<Vec<u8>, ArtiFailure>,
    channel: Option<Arc<Channel>>,
    tunnel: Option<Arc<ClientTunnel>>,
}

impl Done {
    fn release(self) -> Result<Vec<u8>, ArtiFailure> {
        drop((self.channel, self.tunnel));
        self.result
    }
}

pub(crate) fn socket(address: [u8; 4]) -> SocketAddr {
    SocketAddr::new(IpAddr::V4(Ipv4Addr::from(address)), RELAY_PORT)
}

pub(crate) fn arti_world(seed: u64, plan: &Plan) -> (Network, Vec<u8>) {
    let mut network = world::world(seed, plan);
    let guard_cert = network.relays[0].identity.tls_digest.to_vec();
    for relay in &mut network.relays {
        let mut digest = Sha256::new();
        digest.update(&relay.identity.tls_digest);
        relay.identity.tls_digest = digest.finalize();
    }
    (network, guard_cert)
}

fn circ_target(network: &Network, relay: usize, cgo: bool) -> OwnedCircTarget {
    let protocols = if cgo {
        "FlowCtrl=1-2 Relay=2-6"
            .parse()
            .expect("a protocol list Arti reads")
    } else {
        tor_protover::Protocols::new()
    };
    let relay = &network.relays[relay];
    let mut builder = OwnedCircTarget::builder();
    builder
        .chan_target()
        .addrs(vec![socket(relay.address)])
        .ed_identity(Ed25519Identity::new(relay.identity.ed_id()))
        .rsa_identity(RsaIdentity::from(relay.identity.rsa_id()));
    builder
        .ntor_onion_key(NtorPublic::from(relay.identity.ntor_public))
        .protocols(protocols)
        .build()
        .expect("a complete circuit target")
}

pub(crate) fn script(
    network: &Network,
    guard_cert: Vec<u8>,
    plan: &Plan,
    data: Vec<Vec<u8>>,
    rng: &mut Drbg,
) -> Script {
    let guard_relay = &network.relays[0];
    let address = socket(guard_relay.address);
    let mut guard_ed = guard_relay.identity.ed_id();
    let mut tls_cert = guard_cert;
    match plan.fault {
        Fault::MitmTls => tls_cert = rng.array::<32>().to_vec(),
        Fault::WrongIdentity => guard_ed = rng.array(),
        _ => {}
    }
    let guard = OwnedChanTarget::builder()
        .addrs(vec![address])
        .ed_identity(Ed25519Identity::new(guard_ed))
        .rsa_identity(RsaIdentity::from(guard_relay.identity.rsa_id()))
        .build()
        .expect("a complete channel target");
    let hops = plan
        .kinds
        .iter()
        .enumerate()
        .map(|(index, &kind)| {
            let cgo = plan.requests.get(index) == Some(&Ntor3Request::Cgo);
            (kind, circ_target(network, index, cgo))
        })
        .collect();
    let params = tor_circmgr::build::exit_circparams_from_netparams(
        &tor_netdir::params::NetParameters::default(),
    )
    .expect("Arti's default network parameters make circuit parameters");
    Script {
        guard,
        address,
        tls_cert,
        hops,
        params,
        streams: plan.streams,
        data,
        now: UNIX_EPOCH + Duration::from_secs(NOW_S),
    }
}

pub fn run(seed: u64) -> ArtiOutcome {
    let (plan, mut wire, mut rng, script) = setup(seed, world::plan(seed));
    let wallclock = UNIX_EPOCH + Duration::from_secs(NOW_S);
    let rt = MockRuntime::builder()
        .sleep_provider(SimpleMockTimeProvider::from_wallclock(wallclock))
        .build();
    let reactors = Reactors::default();
    let mut relay_ns = 0;
    let mock = rt.clone();
    let step = move || {
        let mock = mock.clone();
        async move {
            mock.advance_by(Duration::from_millis(STEP_MS)).await;
        }
    };
    let driven = drive(
        rt.clone(),
        &mut wire,
        &mut rng,
        script,
        &reactors,
        &mut relay_ns,
        step,
    );
    let (result, exits) = rt.block_on(driven);
    finish(plan, wire, result, exits)
}

#[cfg(feature = "bench")]
pub fn run_timed(seed: u64, plan: Plan) -> (ArtiOutcome, Timing) {
    let (plan, mut wire, mut rng, script) = setup(seed, plan);
    let runtime = tokio::runtime::Builder::new_current_thread()
        .enable_time()
        .build()
        .expect("a current-thread runtime builds");
    let reactors = Reactors::default();
    let mut relay_ns = 0;
    let started = std::time::Instant::now();
    let (result, exits) = runtime.block_on(async {
        let rt = tor_rtcompat::tokio::TokioNativeTlsRuntime::current()
            .expect("the runtime is current inside block_on");
        let step = || async {
            for _ in 0..YIELDS_PER_STEP {
                tokio::task::yield_now().await;
            }
        };
        drive(
            rt,
            &mut wire,
            &mut rng,
            script,
            &reactors,
            &mut relay_ns,
            step,
        )
        .await
    });
    let timing = Timing {
        total_ns: started.elapsed().as_nanos(),
        relay_ns,
    };
    (finish(plan, wire, result, exits), timing)
}

#[cfg(feature = "bench")]
const YIELDS_PER_STEP: u32 = 8;

fn setup(seed: u64, plan: Plan) -> (Plan, Wire, Drbg, Script) {
    let observed = ours_plan(seed, plan);
    let plan = observed.plan;
    let (real, guard_cert) = arti_world(seed, &plan);
    let wire = Wire {
        real,
        link: Link::new(0),
        tap: Tap::new(arti_world(seed, &plan).0),
    };
    let mut rng = seeded(seed, b"arti");
    let script = script(&wire.real, guard_cert, &plan, observed.data, &mut rng);
    (plan, wire, rng, script)
}

fn finish(
    plan: Plan,
    wire: Wire,
    result: Result<Vec<u8>, ArtiFailure>,
    exits: Vec<Exit>,
) -> ArtiOutcome {
    ArtiOutcome {
        plan,
        sent: wire.tap.sent,
        diverged: wire.tap.diverged,
        exits,
        result,
    }
}

async fn drive<R: Runtime, F: Future<Output = ()>>(
    rt: R,
    wire: &mut Wire,
    rng: &mut Drbg,
    script: Script,
    reactors: &Reactors,
    relay_ns: &mut u128,
    step: impl Fn() -> F,
) -> (Result<Vec<u8>, ArtiFailure>, Vec<Exit>) {
    let pipe = Pipe::default();
    let done: Arc<Mutex<Option<Done>>> = Arc::default();
    let slot = Arc::clone(&done);
    let task = scenario(rt.clone(), pipe.clone(), script, Arc::clone(reactors));
    let spawned = rt.spawn(async move {
        let finished = task.await;
        *slot.lock().expect("never poisoned") = Some(finished);
    });
    if spawned.is_err() {
        return (
            Err(ArtiFailure::Violated("the runtime refused a task")),
            Vec::new(),
        );
    }
    for _ in 0..STEPS_MAX {
        step().await;
        let finished = done.lock().expect("never poisoned").is_some();
        let served = std::time::Instant::now();
        let moved = exchange(wire, &pipe, rng);
        *relay_ns += served.elapsed().as_nanos();
        if finished && !moved {
            break;
        }
    }
    let exits = reactors.lock().expect("never poisoned").clone();
    let settled = exits.iter().find_map(|exit| exit.failure.clone());
    let finished = done.lock().expect("never poisoned").take();
    let result = match finished.map(Done::release) {
        None => Err(ArtiFailure::Stalled),
        Some(Ok(echoed)) => settled.map_or(Ok(echoed), Err),
        Some(Err(failure)) => Err(failure),
    };
    (result, exits)
}

fn exchange(wire: &mut Wire, pipe: &Pipe, rng: &mut Drbg) -> bool {
    let out = core::mem::take(&mut pipe.state().to_relay);
    wire.serve(&out);
    let chunk = wire.deliver(rng);
    let moved = !out.is_empty() || !chunk.is_empty();
    let mut state = pipe.state();
    state.to_client.extend(chunk);
    if !state.to_client.is_empty()
        && let Some(reader) = state.reader.take()
    {
        reader.wake();
    }
    moved
}

async fn scenario<R: Runtime>(rt: R, pipe: Pipe, script: Script, reactors: Reactors) -> Done {
    let mut done = Done {
        result: Ok(Vec::new()),
        channel: None,
        tunnel: None,
    };
    let channel = match open_channel(&rt, pipe, &script, &reactors).await {
        Ok(channel) => channel,
        Err(error) => {
            done.result = Err(error);
            return done;
        }
    };
    done.channel = Some(Arc::clone(&channel));
    let tunnel = match build(&rt, &channel, &script, &reactors).await {
        Ok(tunnel) => Arc::new(tunnel),
        Err(error) => {
            done.result = Err(error);
            return done;
        }
    };
    done.tunnel = Some(Arc::clone(&tunnel));
    done.result = echo(&tunnel, &script).await;
    done
}

fn note_exit(reactors: &Reactors, reactor: &'static str, result: tor_proto::Result<()>) {
    let exit = Exit {
        reactor,
        failure: result.err().map(|error| ArtiFailure::of(&error)),
    };
    reactors.lock().expect("never poisoned").push(exit);
}

pub(crate) async fn open_channel<R: Runtime>(
    rt: &R,
    pipe: Pipe,
    script: &Script,
    reactors: &Reactors,
) -> Result<Arc<Channel>, ArtiFailure> {
    let mut builder = tor_proto::ClientChannelBuilder::new();
    builder.set_declared_method(ChannelMethod::Direct(vec![script.address]));
    let now = script.now;
    let unverified = builder
        .launch(pipe, rt.clone(), ChannelAccount::new_noop())
        .connect(move || now)
        .await
        .map_err(|error| ArtiFailure::of(&error))?;
    let (channel, reactor) = unverified
        .verify(&script.guard, &script.tls_cert, Some(script.now))
        .map_err(|error| ArtiFailure::of(&error))?
        .finish(MaybeSensitive::not_sensitive(PeerAddr::from(
            script.address,
        )))
        .await
        .map_err(|error| ArtiFailure::of(&error))?;
    let reactors = Arc::clone(reactors);
    rt.spawn(async move {
        note_exit(&reactors, "channel", reactor.run().await);
    })
    .map_err(|_| ArtiFailure::Violated("the runtime refused a task"))?;
    Ok(channel)
}

pub(crate) async fn build<R: Runtime>(
    rt: &R,
    channel: &Arc<Channel>,
    script: &Script,
    reactors: &Reactors,
) -> Result<ClientTunnel, ArtiFailure> {
    let (pending, reactor) = channel
        .new_tunnel(Arc::new(Timeouts))
        .await
        .map_err(|error| ArtiFailure::of(&error))?;
    let reactors = Arc::clone(reactors);
    rt.spawn(async move {
        note_exit(&reactors, "circuit", Box::pin(reactor.run()).await);
    })
    .map_err(|_| ArtiFailure::Violated("the runtime refused a task"))?;
    let (first_kind, first) = &script.hops[0];
    let tunnel = first_hop(pending, *first_kind, first, script.params.clone())
        .await
        .map_err(|error| ArtiFailure::of(&error))?;
    for (kind, target) in &script.hops[1..] {
        extend(&tunnel, *kind, target, script.params.clone())
            .await
            .map_err(|error| ArtiFailure::of(&error))?;
    }
    Ok(tunnel)
}

#[expect(
    deprecated,
    reason = "the plan names the handshake per hop, which only the deprecated calls take"
)]
pub(crate) async fn first_hop(
    pending: PendingClientTunnel,
    kind: HopKind,
    target: &OwnedCircTarget,
    params: CircParameters,
) -> tor_proto::Result<ClientTunnel> {
    match kind {
        HopKind::Fast => pending.create_firsthop_fast(params).await,
        HopKind::Ntor => pending.create_firsthop_ntor(target, params).await,
        HopKind::Ntor3 => pending.create_firsthop_ntor_v3(target, params).await,
    }
}

#[expect(
    deprecated,
    reason = "the plan names the handshake per hop, which only the deprecated calls take"
)]
pub(crate) async fn extend(
    tunnel: &ClientTunnel,
    kind: HopKind,
    target: &OwnedCircTarget,
    params: CircParameters,
) -> tor_proto::Result<()> {
    let circ = tunnel.as_single_circ()?;
    match kind {
        HopKind::Fast | HopKind::Ntor => circ.extend_ntor(target, params).await,
        HopKind::Ntor3 => circ.extend_ntor_v3(target, params).await,
    }
}

async fn echo(tunnel: &Arc<ClientTunnel>, script: &Script) -> Result<Vec<u8>, ArtiFailure> {
    let opens = (0..script.streams).map(|_| tunnel.begin_stream(ECHO_HOST, ECHO_PORT, None));
    let mut streams = futures::future::try_join_all(opens)
        .await
        .map_err(|error| ArtiFailure::of(&error))?;
    let mut sent = vec![Vec::new(); streams.len()];
    for (index, data) in script.data.iter().enumerate() {
        let which = index % streams.len();
        let stream = &mut streams[which];
        stream
            .write_all(data)
            .await
            .map_err(|error| ArtiFailure::of_io(&error))?;
        stream
            .flush()
            .await
            .map_err(|error| ArtiFailure::of_io(&error))?;
        sent[which].extend_from_slice(data);
    }
    let mut echoed = Vec::new();
    for (stream, sent) in streams.iter_mut().zip(&sent) {
        let mut received = vec![0; sent.len()];
        stream
            .read_exact(&mut received)
            .await
            .map_err(|error| ArtiFailure::of_io(&error))?;
        if &received != sent {
            return Err(ArtiFailure::Violated("the echo differs from what was sent"));
        }
        echoed.extend_from_slice(&received);
    }
    drop(streams);
    Ok(echoed)
}
