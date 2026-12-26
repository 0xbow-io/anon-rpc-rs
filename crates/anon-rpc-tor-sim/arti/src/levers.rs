use std::collections::BTreeMap;
use std::future::Future;
use std::pin::pin;
use std::sync::Arc;
use std::task::Poll;

use anon_rpc_tor::circuit::Ntor3Request;
use anon_rpc_tor::client::{
    Client, Component, ConnId, Input, IsolationKey, Key, Output, RequestId, StorageError, StreamId,
    Target, VerifiedDirectory,
};
use anon_rpc_tor::path::guard::Now;
use anon_rpc_tor::rng::SEED_LEN;
use futures::io::{AsyncReadExt, AsyncWriteExt};
use std::time::{Duration, UNIX_EPOCH};
use tor_checkable::Timebound as _;
use tor_linkspec::OwnedCircTarget;
use tor_llcrypto::pk::curve25519::PublicKey as NtorPublic;
use tor_llcrypto::pk::ed25519::Ed25519Identity;
use tor_llcrypto::pk::rsa::RsaIdentity;
use tor_netdir::{MdReceiver as _, NetDir, PartialNetDir};
use tor_netdoc::doc::authcert::{AuthCert, AuthCertUnverified};
use tor_netdoc::doc::microdesc::{Microdesc, MicrodescAndHash};
use tor_netdoc::doc::netstatus::md::NetworkStatusUnverified;
use tor_netdoc::parse2::{self, ParseInput};
use tor_proto::ClientTunnel;
use tor_proto::channel::Channel;
use tor_proto::client::stream::DataStream;
use tor_rtcompat::Runtime;

use crate::arti::{self, Pipe, Reactors, Script};
use anon_rpc_tor_sim::client::{
    self as sim, DirectorySize, Exit, Fault, FirstWave, Plan, SimTransport, Warm,
};
use anon_rpc_tor_sim::compress::Encoding;
use anon_rpc_tor_sim::dirauth::Authority;
use anon_rpc_tor_sim::relay::{Link, Network};
use anon_rpc_tor_sim::world::{self, Kind as HopKind, NOW_S, seeded};

pub const CELL_DATA_LEN: usize = 498;
pub const CELL_LEN: usize = 514;
const STEPS_MAX: u32 = 100_000;
const QUIET_STEPS: u32 = 4;
const STALL_STEPS: u32 = 256;
const YIELDS_PER_STEP: u32 = 8;
const LOCAL_YIELDS_MAX: u32 = 4_096;
const OUTPUTS_ROOM: usize = 4_096;
const STEP_MS: u64 = 10;
const ECHO_HOST: &str = "echo.sim";
const ECHO_PORT: u16 = 443;
const HOP_PROTOCOLS: &str = "FlowCtrl=1-2 Relay=2-4 Link=4-5 LinkAuth=3";

pub trait Meter {
    fn sim(&mut self, on: bool);
    fn phase(&mut self, name: &'static str, units: u64);
}

#[derive(Clone, Copy, Debug)]
pub struct Shape {
    pub circuits: usize,
    pub streams: usize,
    pub outbound_cells: usize,
    pub bulk_cells: usize,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Built {
    pub circuits: u64,
    pub ready_circuits: u64,
}

enum Pending {
    Connected(ConnId),
    Loaded(Key),
    Stored(Key),
}

struct Ours<'m> {
    client: Client<SimTransport>,
    net: Network,
    links: BTreeMap<ConnId, Link>,
    pending: Vec<Pending>,
    files: BTreeMap<Key, Vec<u8>>,
    outputs: Vec<Output>,
    mono_ms: u64,
    opened: BTreeMap<u64, StreamId>,
    received: BTreeMap<StreamId, usize>,
    built: u64,
    bootstrapped: bool,
    failed: Option<String>,
    meter: &'m mut dyn Meter,
}

impl Ours<'_> {
    fn now(&self) -> Now {
        Now {
            wall_s: NOW_S + self.mono_ms / 1_000,
            mono_ms: self.mono_ms,
        }
    }

    fn feed(&mut self, input: Input<'_>) {
        let mut outputs = std::mem::take(&mut self.outputs);
        self.meter.sim(false);
        self.client.handle(input);
        // Bound: the client holds at most `OUTPUTS_MAX` outputs.
        while let Some(output) = self.client.poll_output() {
            outputs.push(output);
        }
        self.meter.sim(true);
        for output in outputs.drain(..) {
            self.on_output(output);
        }
        self.outputs = outputs;
    }

    fn on_output(&mut self, output: Output) {
        match output {
            Output::Connect { conn, address } => {
                let relay = (0..self.net.relays.len()).find(|&index| sim::socket(index) == address);
                if let Some(relay) = relay {
                    self.links.insert(conn, Link::new(relay));
                }
                self.pending.push(Pending::Connected(conn));
            }
            Output::Send { conn, bytes } => {
                if let Some(link) = self.links.get_mut(&conn) {
                    link.from_client.extend_from_slice(&bytes);
                }
            }
            Output::Close { conn } => {
                self.links.remove(&conn);
            }
            Output::Load { key } => self.pending.push(Pending::Loaded(key)),
            Output::Store { key, bytes } => {
                self.files.insert(key, bytes.as_slice().to_vec());
                self.pending.push(Pending::Stored(key));
            }
            Output::Append {
                key,
                offset_bytes,
                bytes,
            } => {
                let file = self.files.entry(key).or_default();
                file.truncate(usize::try_from(offset_bytes).unwrap_or(usize::MAX));
                file.extend_from_slice(&bytes);
                self.pending.push(Pending::Stored(key));
            }
            Output::Span(span) if span.component == Component::Circuit && span.event == "built" => {
                self.built += 1;
            }
            Output::Bootstrapped => self.bootstrapped = true,
            Output::Opened { request, stream } => {
                self.opened.insert(request.0, stream);
            }
            Output::Data { stream, bytes } => {
                *self.received.entry(stream).or_default() += bytes.len();
            }
            Output::Failed { kind, detail, .. } => {
                self.failed = Some(format!("{kind:?}: {detail}"));
            }
            _ => {}
        }
    }

    fn deliver_pending(&mut self) -> bool {
        let pending = std::mem::take(&mut self.pending);
        let any = !pending.is_empty();
        for item in pending {
            match item {
                Pending::Connected(conn) if self.links.contains_key(&conn) => {
                    self.feed(Input::Connected { conn });
                }
                Pending::Connected(conn) => self.feed(Input::ConnectFailed { conn }),
                Pending::Loaded(key) => {
                    let bytes = self.files.get(&key).cloned();
                    let result = bytes.ok_or(StorageError::Missing);
                    self.feed(Input::Loaded { key, result });
                }
                Pending::Stored(key) => self.feed(Input::Stored {
                    key,
                    result: Ok(()),
                }),
            }
        }
        any
    }

    fn exchange(&mut self) -> bool {
        let conns: Vec<ConnId> = self.links.keys().copied().collect();
        let mut any = false;
        for conn in conns {
            let Some(link) = self.links.get_mut(&conn) else {
                continue;
            };
            self.net.serve(link);
            if link.to_client.is_empty() {
                continue;
            }
            let chunk = std::mem::take(&mut link.to_client);
            any = true;
            self.feed(Input::Received {
                conn,
                bytes: &chunk,
            });
        }
        any
    }

    fn step(&mut self) -> bool {
        let delivered = self.deliver_pending();
        let exchanged = self.exchange();
        let busy =
            delivered || exchanged || self.links.values().any(|link| !link.from_client.is_empty());
        self.mono_ms += STEP_MS;
        let now = self.now();
        self.feed(Input::Tick { now });
        busy
    }

    fn pump(&mut self, done: impl Fn(&Self) -> bool) -> Result<(), String> {
        let mut quiet = 0;
        for _ in 0..STEPS_MAX {
            if let Some(failed) = &self.failed {
                return Err(failed.clone());
            }
            if done(self) {
                return Ok(());
            }
            quiet = if self.step() { 0 } else { quiet + 1 };
            if quiet > STALL_STEPS {
                return Err(String::from("our client stalled"));
            }
        }
        Err(String::from("our client ran out of steps"))
    }

    fn settle(&mut self) {
        let mut quiet = 0;
        for _ in 0..STEPS_MAX {
            quiet = if self.step() { 0 } else { quiet + 1 };
            if quiet >= QUIET_STEPS {
                return;
            }
        }
    }

    fn open(&mut self, request: usize, isolation: usize) {
        let target = Target {
            host: String::from(ECHO_HOST),
            port: ECHO_PORT,
        };
        self.feed(Input::Open {
            request: RequestId(u64::try_from(request).expect("few requests")),
            isolation: IsolationKey(u64::try_from(isolation).expect("few keys")),
            target: &target,
        });
    }

    fn sent_bytes(&self) -> usize {
        self.links.values().map(|link| link.from_client.len()).sum()
    }

    fn received_on(&self, request: u64) -> usize {
        self.opened
            .get(&request)
            .and_then(|stream| self.received.get(stream))
            .copied()
            .unwrap_or(0)
    }
}

fn ours_plan() -> Plan {
    Plan {
        congestion_control: true,
        encodings: vec![
            Encoding::Zstd {
                content_size: false
            };
            sim::RELAYS
        ],
        fault: Fault::None,
        opens: Vec::new(),
        warm: Warm::Cold,
        refresh: false,
        onion: None,
        rotate_guards: false,
        directory: DirectorySize::Small,
        later: Vec::new(),
        first_wave: FirstWave::StaysOpen,
        joining: Vec::new(),
        latency_ms: 0,
        stored_cbt: None,
        idle_ms: 0,
        exit: Exit::Close,
        readers: BTreeMap::new(),
        local: Vec::new(),
        addressed: Vec::new(),
        warm_age_s: 0,
    }
}

fn ours_client(seed: u64, meter: &mut dyn Meter) -> Result<Ours<'_>, String> {
    let plan = ours_plan();
    let world = sim::world(seed, &plan);
    let config = sim::config(&world);
    let transport = sim::transport(&world, &plan);
    let mut entropy = [0u8; SEED_LEN];
    seeded(seed, b"levers-entropy").fill(&mut entropy);
    meter.sim(false);
    let client = Client::new(
        config,
        transport,
        &entropy,
        Now {
            wall_s: NOW_S,
            mono_ms: 0,
        },
    );
    meter.sim(true);
    let client = client.map_err(|error| format!("{error:?}"))?;
    Ok(Ours {
        client,
        net: world.net,
        links: BTreeMap::new(),
        pending: Vec::new(),
        files: BTreeMap::new(),
        outputs: Vec::with_capacity(OUTPUTS_ROOM),
        mono_ms: 0,
        opened: BTreeMap::new(),
        received: BTreeMap::new(),
        built: 0,
        bootstrapped: false,
        failed: None,
        meter,
    })
}

fn ours_directory(seed: u64, meter: &mut dyn Meter) -> Result<(), String> {
    let text = directory_text(seed);
    meter.sim(false);
    let directory = VerifiedDirectory::verify(
        &text.trusted,
        &text.consensus,
        &text.certs,
        &text.microdescs,
        NOW_S,
    );
    meter.sim(true);
    let directory = directory.map_err(|error| format!("{error:?}"))?;
    meter.phase("directory", 1);
    meter.sim(false);
    drop(directory);
    meter.sim(true);
    meter.phase("dropped", 1);
    Ok(())
}

pub fn ours(seed: u64, shape: Shape, meter: &mut dyn Meter) -> Result<Built, String> {
    ours_directory(seed, meter)?;
    let mut ours = ours_client(seed, meter)?;
    ours.feed(Input::Bootstrap);
    ours.pump(|ours| ours.bootstrapped)?;
    ours.settle();
    ours.meter.phase("ready", 1);
    let built_before = ours.built;
    let ready_circuits = ours.built;
    for index in 0..shape.circuits {
        ours.open(index, index + 1);
    }
    ours.pump(|ours| ours.opened.len() >= shape.circuits)?;
    ours.settle();
    let built = Built {
        circuits: ours.built - built_before,
        ready_circuits,
    };
    ours.meter.phase("circuits", count(shape.circuits));
    for index in 0..shape.streams {
        ours.open(shape.circuits + index, 1);
    }
    ours.pump(|ours| ours.opened.len() >= shape.circuits + shape.streams)?;
    ours.settle();
    ours.meter.phase("streams", count(shape.streams));
    ours_data(&mut ours, shape)?;
    Ok(built)
}

fn ours_data(ours: &mut Ours<'_>, shape: Shape) -> Result<(), String> {
    let stream = *ours.opened.get(&0).ok_or("no first stream")?;
    let data = vec![0x5a; shape.outbound_cells * CELL_DATA_LEN];
    let before = ours.sent_bytes();
    ours.feed(Input::Write {
        stream,
        bytes: &data,
    });
    let cells = (ours.sent_bytes() - before) / CELL_LEN;
    ours.meter.phase("outbound", count(cells));
    let echoed = data.len();
    ours.pump(|ours| ours.received_on(0) >= echoed)?;
    ours.meter.phase("echo", count(shape.outbound_cells));
    let bulk = vec![0xa5; shape.bulk_cells * CELL_DATA_LEN];
    ours.feed(Input::Write {
        stream,
        bytes: &bulk,
    });
    let total = echoed + bulk.len();
    ours.pump(|ours| ours.received_on(0) >= total)?;
    ours.meter.phase("bulk", count(shape.bulk_cells));
    Ok(())
}

fn count(units: usize) -> u64 {
    u64::try_from(units).expect("a count fits u64")
}

struct ArtiWire {
    net: Network,
    link: Link,
    pipe: Pipe,
}

impl ArtiWire {
    fn exchange(&mut self) -> bool {
        let out = std::mem::take(&mut self.pipe.state().to_relay);
        self.link.from_client.extend_from_slice(&out);
        self.net.serve(&mut self.link);
        let chunk = std::mem::take(&mut self.link.to_client);
        let moved = !out.is_empty() || !chunk.is_empty();
        let mut state = self.pipe.state();
        state.to_client.extend(chunk);
        if !state.to_client.is_empty()
            && let Some(reader) = state.reader.take()
        {
            reader.wake();
        }
        moved
    }

    fn sent_bytes(&self) -> usize {
        self.pipe.state().to_relay.len()
    }
}

async fn yields() {
    for _ in 0..YIELDS_PER_STEP {
        tokio::task::yield_now().await;
    }
}

async fn relayed<T>(
    wire: &mut ArtiWire,
    meter: &mut dyn Meter,
    future: impl Future<Output = T>,
) -> Result<T, String> {
    let mut future = pin!(future);
    for _ in 0..STEPS_MAX {
        if let Poll::Ready(value) = futures::poll!(future.as_mut()) {
            return Ok(value);
        }
        yields().await;
        meter.sim(true);
        wire.exchange();
        meter.sim(false);
    }
    Err(String::from("Arti ran out of steps"))
}

async fn settle(wire: &mut ArtiWire, meter: &mut dyn Meter) {
    let mut quiet = 0;
    for _ in 0..STEPS_MAX {
        yields().await;
        meter.sim(true);
        let moved = wire.exchange();
        meter.sim(false);
        quiet = if moved { 0 } else { quiet + 1 };
        if quiet >= QUIET_STEPS {
            return;
        }
    }
}

async fn local<T>(future: impl Future<Output = T>, done: impl Fn() -> bool) -> Result<T, String> {
    let mut future = pin!(future);
    let mut value = None;
    for _ in 0..LOCAL_YIELDS_MAX {
        if value.is_none()
            && let Poll::Ready(ready) = futures::poll!(future.as_mut())
        {
            value = Some(ready);
        }
        if let Some(value) = value.take_if(|_| done()) {
            return Ok(value);
        }
        tokio::task::yield_now().await;
    }
    Err(String::from("Arti did not send without the relays"))
}

fn target_with_cc(network: &Network, relay: usize) -> OwnedCircTarget {
    let relay = &network.relays[relay];
    let mut builder = OwnedCircTarget::builder();
    builder
        .chan_target()
        .addrs(vec![arti::socket(relay.address)])
        .ed_identity(Ed25519Identity::new(relay.identity.ed_id()))
        .rsa_identity(RsaIdentity::from(relay.identity.rsa_id()));
    builder
        .ntor_onion_key(NtorPublic::from(relay.identity.ntor_public))
        .protocols(HOP_PROTOCOLS.parse().expect("the protocol list parses"))
        .build()
        .expect("a complete circuit target")
}

fn arti_setup(seed: u64) -> (ArtiWire, Script) {
    let plan = world::Plan {
        kinds: vec![HopKind::Ntor3; 3],
        requests: vec![Ntor3Request::Plain; 3],
        streams: 1,
        fault: world::Fault::None,
        echo_lens: vec![1],
    };
    let (net, guard_cert) = arti::arti_world(seed, &plan);
    let mut rng = seeded(seed, b"levers-arti");
    let mut script = arti::script(&net, guard_cert, &plan, Vec::new(), &mut rng);
    for (index, (_, target)) in script.hops.iter_mut().enumerate() {
        *target = target_with_cc(&net, index);
    }
    let wire = ArtiWire {
        net,
        link: Link::new(0),
        pipe: Pipe::default(),
    };
    (wire, script)
}

pub fn arti(seed: u64, shape: Shape, meter: &mut dyn Meter) -> Result<(), String> {
    let (mut wire, script) = arti_setup(seed);
    let runtime = tokio::runtime::Builder::new_current_thread()
        .enable_time()
        .build()
        .map_err(|error| error.to_string())?;
    runtime.block_on(async {
        meter.sim(false);
        let rt = tor_rtcompat::tokio::TokioNativeTlsRuntime::current()
            .map_err(|error| error.to_string());
        let result = match rt {
            Ok(rt) => arti_scenario(rt, &mut wire, (seed, &script), shape, meter).await,
            Err(error) => Err(error),
        };
        meter.sim(true);
        result
    })
}

struct Held {
    channel: Arc<Channel>,
    tunnels: Vec<Arc<ClientTunnel>>,
    streams: Vec<DataStream>,
}

async fn arti_circuits<R: Runtime>(
    rt: &R,
    wire: &mut ArtiWire,
    script: &Script,
    shape: Shape,
    meter: &mut dyn Meter,
) -> Result<Held, String> {
    let reactors = Reactors::default();
    let opening = arti::open_channel(rt, wire.pipe.clone(), script, &reactors);
    let channel = relayed(wire, meter, opening)
        .await?
        .map_err(|error| format!("{error:?}"))?;
    settle(wire, meter).await;
    meter.phase("ready", 1);
    let mut tunnels = Vec::new();
    let mut streams = Vec::new();
    for _ in 0..shape.circuits {
        let building = arti::build(rt, &channel, script, &reactors);
        let tunnel = relayed(wire, meter, building)
            .await?
            .map_err(|error| format!("{error:?}"))?;
        let tunnel = Arc::new(tunnel);
        let opening = tunnel.begin_stream(ECHO_HOST, ECHO_PORT, None);
        let stream = relayed(wire, meter, opening)
            .await?
            .map_err(|error| error.to_string())?;
        tunnels.push(tunnel);
        streams.push(stream);
    }
    settle(wire, meter).await;
    meter.phase("circuits", count(shape.circuits));
    Ok(Held {
        channel,
        tunnels,
        streams,
    })
}

async fn arti_scenario<R: Runtime>(
    rt: R,
    wire: &mut ArtiWire,
    (seed, script): (u64, &Script),
    shape: Shape,
    meter: &mut dyn Meter,
) -> Result<(), String> {
    let directory = arti_directory(seed, meter)?;
    let Held {
        channel,
        tunnels,
        mut streams,
    } = arti_circuits(&rt, wire, script, shape, meter).await?;
    let first = tunnels.first().ok_or("no first circuit")?;
    let opens = (0..shape.streams).map(|_| first.begin_stream(ECHO_HOST, ECHO_PORT, None));
    let extra = relayed(wire, meter, futures::future::try_join_all(opens))
        .await?
        .map_err(|error| error.to_string())?;
    settle(wire, meter).await;
    meter.phase("streams", count(shape.streams));
    let stream = streams.swap_remove(0);
    let result = arti_data(wire, stream, shape, meter).await;
    drop((extra, streams, tunnels, channel, directory));
    result
}

struct DirectoryText {
    consensus: String,
    certs: String,
    microdescs: String,
    trusted: Vec<[u8; 20]>,
}

fn directory_text(seed: u64) -> DirectoryText {
    let world = sim::world(seed, &ours_plan());
    let docs = &world.net.dir.docs;
    DirectoryText {
        consensus: docs.consensus.clone(),
        certs: docs.certs.clone(),
        microdescs: docs.microdescs.values().map(String::as_str).collect(),
        trusted: world.authorities.iter().map(Authority::v3ident).collect(),
    }
}

fn arti_directory(seed: u64, meter: &mut dyn Meter) -> Result<Arc<NetDir>, String> {
    meter.sim(true);
    let text = directory_text(seed);
    let trusted: Vec<RsaIdentity> = text
        .trusted
        .iter()
        .copied()
        .map(RsaIdentity::from)
        .collect();
    meter.sim(false);
    let now = UNIX_EPOCH + Duration::from_secs(NOW_S);
    let certs: Vec<AuthCert> = parse2::parse_netdoc_multiple_sophisticated::<AuthCertUnverified>(
        &ParseInput::new(&text.certs, ""),
    )
    .map_err(|error| error.to_string())?
    .into_iter()
    .filter_map(|(cert, _, _)| cert.ok()?.verify(&trusted).ok()?.if_valid_at(&now).ok())
    .collect();
    let consensus =
        parse2::parse_netdoc::<NetworkStatusUnverified>(&ParseInput::new(&text.consensus, ""))
            .map_err(|error| error.to_string())?
            .verify(&trusted, &certs)
            .map_err(|error| format!("{error:?}"))?
            .if_valid_at(&now)
            .map_err(|error| error.to_string())?;
    let mut partial = PartialNetDir::new(consensus, None);
    let input = ParseInput::new(&text.microdescs, "");
    let parsed = parse2::parse_netdoc_multiple_sophisticated::<Microdesc>(&input)
        .map_err(|error| error.to_string())?;
    for (md, start, end) in parsed {
        let bytes = text
            .microdescs
            .as_bytes()
            .get(start..end)
            .ok_or("a microdescriptor")?;
        let md = md.map_err(|error| error.to_string())?;
        let sha256 = sha2_hmac::sha256(bytes);
        partial.add_microdesc(MicrodescAndHash { md, sha256 });
    }
    let directory = partial
        .unwrap_if_sufficient()
        .map_err(|_| "the simulated directory is insufficient")?;
    meter.sim(true);
    drop(text);
    meter.phase("directory", 1);
    meter.sim(false);
    Ok(Arc::new(directory))
}

async fn arti_data(
    wire: &mut ArtiWire,
    stream: DataStream,
    shape: Shape,
    meter: &mut dyn Meter,
) -> Result<(), String> {
    let (mut reader, mut writer) = stream.split();
    meter.sim(true);
    let data = vec![0x5a; shape.outbound_cells * CELL_DATA_LEN];
    let mut echoed = vec![0; data.len()];
    let bulk = vec![0xa5; shape.bulk_cells * CELL_DATA_LEN];
    let mut bulk_echoed = vec![0; bulk.len()];
    meter.sim(false);
    let before = wire.sent_bytes();
    let target = before + shape.outbound_cells * CELL_LEN;
    let sending = async {
        writer.write_all(&data).await?;
        writer.flush().await
    };
    let pipe = wire.pipe.clone();
    local(sending, || pipe.state().to_relay.len() >= target)
        .await?
        .map_err(|error| error.to_string())?;
    let cells = (wire.sent_bytes() - before) / CELL_LEN;
    meter.phase("outbound", count(cells));
    relayed(wire, meter, reader.read_exact(&mut echoed))
        .await?
        .map_err(|error| error.to_string())?;
    meter.phase("echo", count(shape.outbound_cells));
    let both = async {
        let sending = async {
            writer.write_all(&bulk).await?;
            writer.flush().await
        };
        futures::try_join!(sending, reader.read_exact(&mut bulk_echoed))
    };
    relayed(wire, meter, both)
        .await?
        .map_err(|error| error.to_string())?;
    meter.phase("bulk", count(shape.bulk_cells));
    Ok(())
}
