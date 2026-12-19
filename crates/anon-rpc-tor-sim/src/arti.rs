use std::collections::VecDeque;
use std::io;
use std::net::{IpAddr, Ipv4Addr, SocketAddr};
use std::pin::Pin;
use std::sync::{Arc, Mutex, MutexGuard};
use std::task::{Context, Poll, Waker};
use std::time::{Duration, UNIX_EPOCH};

use anon_rpc_tor::cell::{self, CIRC_ID_LEN, CIRC_ID_LEN_VERSIONS, Command, RawCell};
use anon_rpc_tor::channel::{Clock, Handshake, Progress, Target};
use anon_rpc_tor::crypt::Body;
use anon_rpc_tor::link::NetAddress;
use anon_rpc_tor::mux::{Mux, Note, Tunnel};
use anon_rpc_tor::relay::{END_REASON_DONE, RELAY_DATA_MAX, RelayCell, RelayCommand};
use anon_rpc_tor::rng::Drbg;
use anon_rpc_tor::stream::Kind as StreamKind;
use futures::io::{AsyncRead, AsyncReadExt, AsyncWrite, AsyncWriteExt};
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
use tor_rtcompat::{SleepProvider, StreamOps, ToplevelBlockOn};
use tor_rtmock::MockRuntime;
use tor_rtmock::simple_time::SimpleMockTimeProvider;

use crate::relay::{CELLS_PER_STEP_MAX, Link, Network};
use crate::world::{
    self, Failure, Fault, Kind as HopKind, NOW_S, Plan, STEP_MS, STEPS_MAX, closed, hop_key,
    seeded, specifiers,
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

pub(crate) struct Wire {
    real: Network,
    real_link: Link,
    tap: Network,
    tap_link: Link,
    sent: Vec<Sent>,
    diverged: Option<usize>,
}

impl Wire {
    fn new(real: Network, tap: Network) -> Self {
        Self {
            real,
            real_link: Link::new(0),
            tap,
            tap_link: Link::new(0),
            sent: Vec::new(),
            diverged: None,
        }
    }

    fn serve(&mut self, bytes: &[u8]) {
        let before = self.real_link.to_client.len();
        self.real_link.from_client.extend_from_slice(bytes);
        self.real.serve(&mut self.real_link);
        self.tap_link.from_client.extend_from_slice(bytes);
        self.tap_serve();
        let fresh = self.real_link.to_client.get(before..).unwrap_or_default();
        if self.diverged.is_none() && fresh != self.tap_link.to_client.as_slice() {
            self.diverged = Some(self.sent.len());
        }
        self.tap_link.to_client.clear();
    }

    fn deliver(&mut self, rng: &mut Drbg) -> Vec<u8> {
        let available = self.real_link.to_client.len();
        let take = if available == 0 {
            0
        } else {
            1 + usize::try_from(rng.below(available as u64)).expect("fits")
        };
        self.real_link.to_client.drain(..take).collect()
    }

    fn tap_serve(&mut self) {
        for _ in 0..CELLS_PER_STEP_MAX {
            let circ_id_len = if self.tap_link.open {
                CIRC_ID_LEN
            } else {
                CIRC_ID_LEN_VERSIONS
            };
            let decoded = cell::decode(&self.tap_link.from_client, circ_id_len)
                .expect("the client sends cells the codec reads");
            let Some((raw, used)) = decoded else { return };
            let (circ_id, command, body) = (raw.circ_id, raw.command, raw.body.to_owned());
            self.tap_link.from_client.drain(..used);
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
                self.tap.on_cell(&mut self.tap_link, &raw);
                Sent::Link(command as u8)
            };
            self.sent.push(sent);
        }
        panic!("more than {CELLS_PER_STEP_MAX} cells in one step");
    }

    fn tap_relay(&mut self, raw: &RawCell<'_>) -> (Option<usize>, Option<u8>) {
        let Some(&first) = self.tap_link.circuits.get(&raw.circ_id) else {
            return (None, None);
        };
        let mut body: Body = raw.body.try_into().expect("a fixed cell body");
        let mut at = first;
        for depth in 0..self.tap.hops.len() {
            if self.tap.hop(at).layer.decrypt_forward(&mut body).is_some() {
                let command = RelayCell::decode(&body).ok().map(|cell| cell.command);
                self.tap.handle(&mut self.tap_link, at, &body);
                return (Some(depth), command);
            }
            let Some(next) = self.tap.hop(at).next else {
                self.tap.destroy_from_first(&mut self.tap_link, first);
                return (None, None);
            };
            at = next;
        }
        panic!("a hop chain longer than every hop");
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

struct Ours {
    wire: Wire,
    mux: Mux,
    input: Vec<u8>,
    out: Vec<u8>,
    rng: Drbg,
    transcript: Sha256,
    step: u32,
    data: Vec<Vec<u8>>,
}

impl Ours {
    fn clock(&self) -> Clock {
        let elapsed_ms = u64::from(self.step) * STEP_MS;
        Clock {
            monotonic_ms: elapsed_ms,
            wall_ms: NOW_S * 1_000 + elapsed_ms,
        }
    }

    fn exchange(&mut self) -> bool {
        self.step += 1;
        if self.step > STEPS_MAX {
            return false;
        }
        self.transcript.update(&[0]);
        self.transcript.update(&self.out);
        let out = core::mem::take(&mut self.out);
        self.wire.serve(&out);
        let chunk = self.wire.deliver(&mut self.rng);
        self.transcript.update(&[1]);
        self.transcript.update(&chunk);
        self.input.extend_from_slice(&chunk);
        true
    }

    fn tunnel(&mut self, circ_id: u32) -> Result<&mut Tunnel, Failure> {
        self.mux
            .tunnel(circ_id)
            .ok_or(Failure::Violated("the circuit left the mux without a note"))
    }

    fn feed(&mut self) -> Result<(), Failure> {
        let input = core::mem::take(&mut self.input);
        self.mux.receive(&input).map_err(Failure::Mux)
    }

    fn pump(&mut self) -> Result<Note, Failure> {
        // Bound: `exchange` stops after `STEPS_MAX` steps.
        loop {
            self.feed()?;
            if let Some(note) = self.mux.next(&mut self.out).map_err(Failure::Mux)? {
                return match note {
                    Note::Closed { hops, cause, .. } => Err(closed(hops, cause)),
                    note => Ok(note),
                };
            }
            if !self.exchange() {
                return Err(Failure::Stalled);
            }
        }
    }

    fn send(
        &mut self,
        circ_id: u32,
        hop: usize,
        command: RelayCommand,
        stream_id: u16,
        data: &[u8],
    ) -> Result<(), Failure> {
        let tunnel = self
            .mux
            .tunnel(circ_id)
            .ok_or(Failure::Violated("the circuit left the mux without a note"))?;
        tunnel
            .circuit
            .send(hop, command, stream_id, data, &mut self.rng, &mut self.out)
            .map(|_| ())
            .map_err(|error| Failure::Circuit {
                hops: hop + 1,
                error,
            })
    }
}

pub fn ours(seed: u64) -> Observed {
    let plan = world::plan(seed);
    let mut driver = Ours {
        wire: Wire::new(world::world(seed, &plan), world::world(seed, &plan)),
        mux: Mux::new(),
        input: Vec::new(),
        out: Vec::new(),
        rng: seeded(seed, b"client"),
        transcript: Sha256::new(),
        step: 0,
        data: Vec::new(),
    };
    let result = ours_drive(&mut driver, &plan);
    Observed {
        plan,
        digest: driver.transcript.finalize(),
        sent: driver.wire.sent,
        data: driver.data,
        diverged: driver.wire.diverged,
        result,
    }
}

fn ours_drive(driver: &mut Ours, plan: &Plan) -> Result<Vec<u8>, Failure> {
    ours_channel(driver, plan)?;
    let circ_id = ours_build(driver, plan)?;
    ours_echo(driver, circ_id, plan)
}

fn ours_channel(driver: &mut Ours, plan: &Plan) -> Result<(), Failure> {
    let guard = &driver.wire.real.relays[0];
    let mut target = Target {
        ed_id: Some(guard.identity.ed_id()),
        rsa_id: Some(guard.identity.rsa_id()),
        address: NetAddress::V4(guard.address),
    };
    let mut tls_digest = guard.identity.tls_digest;
    match plan.fault {
        Fault::MitmTls => tls_digest = driver.rng.array(),
        Fault::WrongIdentity => target.ed_id = Some(driver.rng.array()),
        _ => {}
    }
    let mut handshake = Handshake::start(target, driver.clock(), &mut driver.out);
    while driver.exchange() {
        let now = driver.clock();
        match handshake.consume(&mut driver.input, &tls_digest, now, &mut driver.out) {
            Ok(Progress::Pending(next)) => handshake = next,
            Ok(Progress::Open(_)) => return Ok(()),
            Err(error) => return Err(Failure::Channel(error)),
        }
    }
    Err(Failure::Stalled)
}

fn ours_build(driver: &mut Ours, plan: &Plan) -> Result<u32, Failure> {
    let key = hop_key(&driver.wire.real.relays[0].identity, plan.kinds[0]);
    let circ_id = driver
        .mux
        .create(key, &[], &mut driver.rng, &mut driver.out)
        .map_err(Failure::Mux)?
        .map_err(|error| Failure::Circuit { hops: 0, error })?;
    // Bound: `exchange` stops after `STEPS_MAX` steps.
    while driver.tunnel(circ_id)?.circuit.hops() < plan.kinds.len() {
        let Note::Extended { hop, .. } = driver.pump()? else {
            return Err(Failure::Violated(
                "a relay message before the circuit was built",
            ));
        };
        let Some(&kind) = plan.kinds.get(hop + 1) else {
            continue;
        };
        let relay = &driver.wire.real.relays[hop + 1];
        let specs = specifiers(&relay.identity, relay.address);
        let key = hop_key(&relay.identity, kind);
        let tunnel = driver
            .mux
            .tunnel(circ_id)
            .ok_or(Failure::Violated("the circuit left the mux without a note"))?;
        tunnel
            .circuit
            .extend(&specs, key, &[], &mut driver.rng, &mut driver.out)
            .map_err(|error| Failure::Circuit {
                hops: hop + 1,
                error,
            })?;
    }
    Ok(circ_id)
}

fn ours_deliver(driver: &mut Ours) -> Result<(), Failure> {
    match driver.pump()? {
        Note::Connected { .. } | Note::Data { .. } | Note::Ended { .. } => Ok(()),
        Note::Extended { .. } => Err(Failure::Violated("an extension after the build")),
        Note::Resolved { .. } | Note::Relay { .. } | Note::Closed { .. } => {
            Err(Failure::Violated("a relay message the exit never sends"))
        }
    }
}

fn ours_echo(driver: &mut Ours, circ_id: u32, plan: &Plan) -> Result<Vec<u8>, Failure> {
    let exit = plan.kinds.len() - 1;
    let mut ids = Vec::new();
    for _ in 0..plan.streams {
        let id = driver
            .tunnel(circ_id)?
            .streams
            .open(StreamKind::Data, exit)
            .map_err(Failure::Stream)?;
        let begin = anon_rpc_tor::relay::begin(ECHO_HOST.as_bytes(), ECHO_PORT, 0);
        driver.send(circ_id, exit, RelayCommand::Begin, id, &begin)?;
        ids.push(id);
    }
    // Bound: each turn handles one cell and `exchange` stops after `STEPS_MAX` steps.
    while !ours_connected(driver, circ_id, &ids)? {
        ours_deliver(driver)?;
    }
    let mut sent = vec![Vec::new(); ids.len()];
    for (index, &len) in plan.echo_lens.iter().enumerate() {
        let which = index % ids.len();
        let data: Vec<u8> = driver.rng.array::<RELAY_DATA_MAX>()[..len].to_vec();
        driver.send(circ_id, exit, RelayCommand::Data, ids[which], &data)?;
        sent[which].extend_from_slice(&data);
        driver.data.push(data);
    }
    // Bound: each turn handles one cell and `exchange` stops after `STEPS_MAX` steps.
    while ours_waiting(driver, circ_id, &ids, &sent)? {
        ours_deliver(driver)?;
    }
    ours_finish(driver, circ_id, exit, &ids, &sent)
}

fn ours_finish(
    driver: &mut Ours,
    circ_id: u32,
    exit: usize,
    ids: &[u16],
    sent: &[Vec<u8>],
) -> Result<Vec<u8>, Failure> {
    let mut echoed = Vec::new();
    for (&id, sent) in ids.iter().zip(sent) {
        let mut received = Vec::new();
        let streams = &mut driver.tunnel(circ_id)?.streams;
        streams.read(id, &mut received, usize::MAX);
        if &received != sent {
            return Err(Failure::Violated("the echo differs from what was sent"));
        }
        if streams.close(id) {
            driver.send(circ_id, exit, RelayCommand::End, id, &[END_REASON_DONE])?;
        }
        echoed.extend_from_slice(&received);
    }
    ours_settle(driver)?;
    Ok(echoed)
}

fn ours_connected(driver: &mut Ours, circ_id: u32, ids: &[u16]) -> Result<bool, Failure> {
    let streams = &driver.tunnel(circ_id)?.streams;
    Ok(ids.iter().all(|&id| streams.is_connected(id)))
}

fn ours_waiting(
    driver: &mut Ours,
    circ_id: u32,
    ids: &[u16],
    sent: &[Vec<u8>],
) -> Result<bool, Failure> {
    let streams = &driver.tunnel(circ_id)?.streams;
    Ok(ids
        .iter()
        .zip(sent)
        .any(|(&id, sent)| streams.buffered(id) < sent.len()))
}

fn ours_settle(driver: &mut Ours) -> Result<(), Failure> {
    // Bound: `exchange` stops after `STEPS_MAX` steps.
    while driver.exchange() {
        driver.feed()?;
        // Bound: each turn removes one cell from the mux's input.
        while let Some(note) = driver.mux.next(&mut driver.out).map_err(Failure::Mux)? {
            if let Note::Closed { hops, cause, .. } = note {
                return Err(closed(hops, cause));
            }
        }
        if driver.mux.buffered() == 0 && driver.wire.real_link.to_client.is_empty() {
            return Ok(());
        }
    }
    Ok(())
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
struct PipeState {
    to_relay: Vec<u8>,
    to_client: VecDeque<u8>,
    reader: Option<Waker>,
}

#[derive(Clone, Default)]
struct Pipe(Arc<Mutex<PipeState>>);

impl Pipe {
    fn state(&self) -> MutexGuard<'_, PipeState> {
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
        let len = buf.len().min(state.to_client.len());
        for (slot, byte) in buf.iter_mut().zip(state.to_client.drain(..len)) {
            *slot = byte;
        }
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

struct Timeouts;

impl TimeoutEstimator for Timeouts {
    fn circuit_build_timeout(&self, _length: usize) -> Duration {
        Duration::from_secs(BUILD_TIMEOUT_S)
    }
}

struct Script {
    guard: OwnedChanTarget,
    address: SocketAddr,
    tls_cert: Vec<u8>,
    hops: Vec<(HopKind, OwnedCircTarget)>,
    params: CircParameters,
    streams: usize,
    data: Vec<Vec<u8>>,
}

type Reactors = Arc<Mutex<Vec<Exit>>>;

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

fn socket(address: [u8; 4]) -> SocketAddr {
    SocketAddr::new(IpAddr::V4(Ipv4Addr::from(address)), RELAY_PORT)
}

fn arti_world(seed: u64, plan: &Plan) -> (Network, Vec<u8>) {
    let mut network = world::world(seed, plan);
    let guard_cert = network.relays[0].identity.tls_digest.to_vec();
    for relay in &mut network.relays {
        let mut digest = Sha256::new();
        digest.update(&relay.identity.tls_digest);
        relay.identity.tls_digest = digest.finalize();
    }
    (network, guard_cert)
}

fn circ_target(network: &Network, relay: usize) -> OwnedCircTarget {
    let relay = &network.relays[relay];
    let mut builder = OwnedCircTarget::builder();
    builder
        .chan_target()
        .addrs(vec![socket(relay.address)])
        .ed_identity(Ed25519Identity::new(relay.identity.ed_id()))
        .rsa_identity(RsaIdentity::from(relay.identity.rsa_id()));
    builder
        .ntor_onion_key(NtorPublic::from(relay.identity.ntor_public))
        .protocols(tor_protover::Protocols::new())
        .build()
        .expect("a complete circuit target")
}

fn script(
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
        .map(|(index, &kind)| (kind, circ_target(network, index)))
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
    }
}

pub fn run(seed: u64) -> ArtiOutcome {
    let observed = ours(seed);
    let plan = observed.plan;
    let (real, guard_cert) = arti_world(seed, &plan);
    let mut wire = Wire::new(real, arti_world(seed, &plan).0);
    let mut rng = seeded(seed, b"arti");
    let script = script(&wire.real, guard_cert, &plan, observed.data, &mut rng);
    let wallclock = UNIX_EPOCH + Duration::from_secs(NOW_S);
    let rt = MockRuntime::builder()
        .sleep_provider(SimpleMockTimeProvider::from_wallclock(wallclock))
        .build();
    let reactors = Reactors::default();
    let (result, exits) = rt.block_on(drive(rt.clone(), &mut wire, &mut rng, script, &reactors));
    ArtiOutcome {
        plan,
        sent: wire.sent,
        diverged: wire.diverged,
        exits,
        result,
    }
}

async fn drive(
    rt: MockRuntime,
    wire: &mut Wire,
    rng: &mut Drbg,
    script: Script,
    reactors: &Reactors,
) -> (Result<Vec<u8>, ArtiFailure>, Vec<Exit>) {
    let pipe = Pipe::default();
    let done: Arc<Mutex<Option<Done>>> = Arc::default();
    let slot = Arc::clone(&done);
    let task = scenario(rt.clone(), pipe.clone(), script, Arc::clone(reactors));
    rt.spawn_identified("arti client", async move {
        let finished = task.await;
        *slot.lock().expect("never poisoned") = Some(finished);
    });
    for _ in 0..STEPS_MAX {
        rt.advance_by(Duration::from_millis(STEP_MS)).await;
        let finished = done.lock().expect("never poisoned").is_some();
        let moved = exchange(wire, &pipe, rng);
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

async fn scenario(rt: MockRuntime, pipe: Pipe, script: Script, reactors: Reactors) -> Done {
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

async fn open_channel(
    rt: &MockRuntime,
    pipe: Pipe,
    script: &Script,
    reactors: &Reactors,
) -> Result<Arc<Channel>, ArtiFailure> {
    let mut builder = tor_proto::ClientChannelBuilder::new();
    builder.set_declared_method(ChannelMethod::Direct(vec![script.address]));
    let clock = rt.clone();
    let unverified = builder
        .launch(pipe, rt.clone(), ChannelAccount::new_noop())
        .connect(move || clock.wallclock())
        .await
        .map_err(|error| ArtiFailure::of(&error))?;
    let (channel, reactor) = unverified
        .verify(&script.guard, &script.tls_cert, Some(rt.wallclock()))
        .map_err(|error| ArtiFailure::of(&error))?
        .finish(MaybeSensitive::not_sensitive(PeerAddr::from(
            script.address,
        )))
        .await
        .map_err(|error| ArtiFailure::of(&error))?;
    let reactors = Arc::clone(reactors);
    rt.spawn_identified("channel reactor", async move {
        note_exit(&reactors, "channel", reactor.run().await);
    });
    Ok(channel)
}

async fn build(
    rt: &MockRuntime,
    channel: &Arc<Channel>,
    script: &Script,
    reactors: &Reactors,
) -> Result<ClientTunnel, ArtiFailure> {
    let (pending, reactor) = channel
        .new_tunnel(Arc::new(Timeouts))
        .await
        .map_err(|error| ArtiFailure::of(&error))?;
    let reactors = Arc::clone(reactors);
    rt.spawn_identified("circuit reactor", async move {
        note_exit(&reactors, "circuit", Box::pin(reactor.run()).await);
    });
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
async fn first_hop(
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
async fn extend(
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
