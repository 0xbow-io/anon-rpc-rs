use anon_rpc_tor::cert::CertError;
use anon_rpc_tor::channel::{ChannelError, Clock, Target};
use anon_rpc_tor::circuit::{CircuitError, HopKey, Ntor3Request};
use anon_rpc_tor::conn::{Conn, ConnError};
use anon_rpc_tor::crypt::SendmeTag;
use anon_rpc_tor::handshake::HandshakeError;
use anon_rpc_tor::kind::Kind as TorKind;
use anon_rpc_tor::link::NetAddress;
use anon_rpc_tor::mux::{Cause, Mux, MuxError, Note, Tunnel};
use anon_rpc_tor::relay::{LinkSpecifier, RelayCommand, RelayFormat};
use anon_rpc_tor::rng::{Drbg, SEED_LEN};
use anon_rpc_tor::stream::{Kind as StreamKind, StreamError};
use sha2_hmac::Sha256;

use crate::Draw;
use crate::identity::Identity;
use crate::keys;
use crate::relay::{Behavior, Link, Network, Relay};
use crate::tls::SimTls;

pub const NOW_S: u64 = 1_798_000_000;
const CERTS_LIFETIME_S: u64 = 30 * 24 * 3_600;
pub const STEPS_MAX: u32 = 4_096;
pub const STEP_MS: u64 = 7;
const ECHO_CELLS_MAX: u64 = 12;
const BULK_ONE_IN: u64 = 8;
const BULK_CELLS: usize = 240;
const CELL_DATA_LEN_MAX: usize = 498;
const CIRCUIT_SENDME_EVERY: u32 = 100;
const STREAM_SENDME_EVERY: u32 = 50;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    None,
    LieOnCreate { hop: usize },
    CorruptBackward { hop: usize },
    MitmTls,
    ExpiredCerts,
    WrongIdentity,
    DataBeforeConnected,
    StrayStream,
    BadExtensions { hop: usize },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Fast,
    Ntor,
    Ntor3,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Plan {
    pub kinds: Vec<Kind>,
    pub requests: Vec<Ntor3Request>,
    pub streams: usize,
    pub fault: Fault,
    pub echo_lens: Vec<usize>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Failure {
    Channel(ChannelError),
    Circuit { hops: usize, error: CircuitError },
    Stalled,
    Stream(StreamError),
    Mux(MuxError),
    Conn(ConnError),
    Violated(&'static str),
}

pub struct Outcome {
    pub plan: Plan,
    pub digest: [u8; 32],
    pub result: Result<Vec<u8>, Failure>,
}

pub fn seeded(seed: u64, label: &[u8]) -> Drbg {
    let mut bytes = [0u8; SEED_LEN];
    bytes[..8].copy_from_slice(&seed.to_be_bytes());
    bytes[8..8 + label.len()].copy_from_slice(label);
    Drbg::new(&bytes)
}

pub fn plan(seed: u64) -> Plan {
    let mut rng = seeded(seed, b"plan");
    let hops = 1 + usize::try_from(rng.draw(3)).expect("small");
    let kinds: Vec<Kind> = (0..hops)
        .map(|hop| match rng.draw(if hop == 0 { 3 } else { 2 }) {
            0 => Kind::Ntor3,
            1 => Kind::Ntor,
            _ => Kind::Fast,
        })
        .collect();
    let ntor3_hops: Vec<usize> = (0..hops).filter(|&hop| kinds[hop] == Kind::Ntor3).collect();
    let fault = match rng.draw(11) {
        0 | 1 => Fault::LieOnCreate {
            hop: usize::try_from(rng.draw(hops as u64)).expect("small"),
        },
        2 => Fault::CorruptBackward {
            hop: usize::try_from(rng.draw(hops as u64)).expect("small"),
        },
        3 => Fault::MitmTls,
        4 => Fault::ExpiredCerts,
        5 => Fault::WrongIdentity,
        6 => Fault::DataBeforeConnected,
        7 => Fault::StrayStream,
        8 if !ntor3_hops.is_empty() => Fault::BadExtensions {
            hop: ntor3_hops[usize::try_from(rng.draw(ntor3_hops.len() as u64)).expect("small")],
        },
        _ => Fault::None,
    };
    let streams = 1 + usize::try_from(rng.draw(3)).expect("small");
    let mut echo_lens: Vec<usize> = (0..=rng.draw(ECHO_CELLS_MAX))
        .map(|_| 1 + usize::try_from(rng.draw(498)).expect("small"))
        .collect();
    if rng.draw(BULK_ONE_IN) == 0 {
        echo_lens = vec![CELL_DATA_LEN_MAX; BULK_CELLS];
    }
    let requests = requests(&mut rng, &kinds);
    Plan {
        kinds,
        requests,
        streams,
        fault,
        echo_lens,
    }
}

fn requests(rng: &mut Drbg, kinds: &[Kind]) -> Vec<Ntor3Request> {
    let mode = rng.draw(3);
    kinds
        .iter()
        .map(|&kind| {
            let cgo = match mode {
                0 => false,
                1 => true,
                _ => rng.draw(2) == 0,
            };
            match (kind, cgo) {
                (Kind::Ntor3, true) => Ntor3Request::Cgo,
                _ => Ntor3Request::Plain,
            }
        })
        .collect()
}

pub trait Observer {
    fn served(&mut self, sent: &[u8], replied: &[u8]);
    fn data(&mut self, data: &[u8]);
}

struct Unobserved;

impl Observer for Unobserved {
    fn served(&mut self, _sent: &[u8], _replied: &[u8]) {}
    fn data(&mut self, _data: &[u8]) {}
}

struct Driver {
    net: Network,
    link: Link,
    conn: Option<Conn<SimTls>>,
    input: Vec<u8>,
    rng: Drbg,
    transcript: Sha256,
    step: u32,
    observer: Box<dyn Observer>,
    relay_ns: u128,
    circuit_cells: u32,
    stream_cells: std::collections::BTreeMap<u16, u32>,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Timing {
    pub total_ns: u128,
    pub relay_ns: u128,
}

impl Timing {
    pub fn client_ns(self) -> u128 {
        self.total_ns.saturating_sub(self.relay_ns)
    }
}

impl Driver {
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
        let out = self.conn.as_mut().map_or_else(Vec::new, |conn| {
            let mut out = Vec::new();
            if conn.flush(&mut out).is_err() {
                return Vec::new();
            }
            out
        });
        self.transcript.update(&[0]);
        self.transcript.update(&out);
        let before = self.link.to_client.len();
        self.link.from_client.extend_from_slice(&out);
        let served = std::time::Instant::now();
        self.net.serve(&mut self.link);
        self.relay_ns += served.elapsed().as_nanos();
        self.observer
            .served(&out, self.link.to_client.get(before..).unwrap_or_default());
        let available = self.link.to_client.len();
        let take = if available == 0 {
            0
        } else {
            1 + usize::try_from(self.rng.draw(available as u64)).expect("fits")
        };
        let chunk: Vec<u8> = self.link.to_client.drain(..take).collect();
        self.transcript.update(&[1]);
        self.transcript.update(&chunk);
        self.input.extend_from_slice(&chunk);
        true
    }
}

pub fn world(seed: u64, plan: &Plan) -> Network {
    let mut rng = seeded(seed, b"world");
    let relays = keys::pool(1024)
        .into_iter()
        .take(plan.kinds.len())
        .enumerate()
        .map(|(index, rsa)| {
            let exit = index + 1 == plan.kinds.len();
            let behavior = match plan.fault {
                Fault::LieOnCreate { hop } if hop == index => Behavior::LieOnCreate,
                Fault::BadExtensions { hop } if hop == index => Behavior::BadExtensions,
                Fault::CorruptBackward { hop } if hop == index => Behavior::CorruptBackward,
                Fault::DataBeforeConnected if exit => Behavior::DataBeforeConnected,
                Fault::StrayStream if exit => Behavior::StrayStream,
                _ => Behavior::Honest,
            };
            let expires_s = if plan.fault == Fault::ExpiredCerts {
                NOW_S - CERTS_LIFETIME_S
            } else {
                NOW_S + CERTS_LIFETIME_S
            };
            Relay {
                identity: Identity::new(&mut rng, rsa, expires_s),
                address: [198, 51, 100, u8::try_from(index + 1).expect("few relays")],
                behavior,
                cgo: plan.requests.get(index) == Some(&Ntor3Request::Cgo),
            }
        })
        .collect();
    Network::new(relays, seeded(seed, b"relays"), NOW_S)
}

pub fn hop_key(identity: &Identity, kind: Kind) -> HopKey {
    match kind {
        Kind::Fast => HopKey::Fast,
        Kind::Ntor => HopKey::Ntor(identity.ntor_key()),
        Kind::Ntor3 => HopKey::Ntor3(identity.ntor3_key()),
    }
}

pub fn run(seed: u64) -> Outcome {
    run_observed(seed, Box::new(Unobserved))
}

pub fn run_observed(seed: u64, observer: Box<dyn Observer>) -> Outcome {
    run_plan_observed(seed, plan(seed), observer).0
}

pub fn run_timed(seed: u64, plan: Plan) -> (Outcome, Timing) {
    run_plan_observed(seed, plan, Box::new(Unobserved))
}

pub fn run_plan_observed(seed: u64, plan: Plan, observer: Box<dyn Observer>) -> (Outcome, Timing) {
    let net = world(seed, &plan);
    let mut driver = Driver {
        net,
        link: Link::new(0),
        conn: None,
        input: Vec::new(),
        rng: seeded(seed, b"client"),
        transcript: Sha256::new(),
        step: 0,
        observer,
        relay_ns: 0,
        circuit_cells: 0,
        stream_cells: std::collections::BTreeMap::new(),
    };
    let started = std::time::Instant::now();
    let result = drive(&mut driver, &plan);
    let timing = Timing {
        total_ns: started.elapsed().as_nanos(),
        relay_ns: driver.relay_ns,
    };
    let outcome = Outcome {
        plan,
        digest: driver.transcript.finalize(),
        result,
    };
    (outcome, timing)
}

fn drive(driver: &mut Driver, plan: &Plan) -> Result<Vec<u8>, Failure> {
    open_channel(driver, plan)?;
    let circ_id = build(driver, plan)?;
    echo(driver, circ_id, plan)
}

fn open_channel(driver: &mut Driver, plan: &Plan) -> Result<(), Failure> {
    let guard = &driver.net.relays[0];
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
    driver.conn = Some(Conn::new(SimTls::new(tls_digest), target));
    // Bound: `exchange` stops after `STEPS_MAX` steps.
    while driver.exchange() {
        feed(driver)?;
        if conn(driver)?.opened().is_some() {
            return Ok(());
        }
    }
    Err(Failure::Stalled)
}

pub fn specifiers(identity: &Identity, address: [u8; 4]) -> Vec<LinkSpecifier> {
    vec![
        LinkSpecifier::Ipv4(address, 9001),
        LinkSpecifier::RsaId(identity.rsa_id()),
        LinkSpecifier::Ed25519Id(identity.ed_id()),
    ]
}

fn conn(driver: &mut Driver) -> Result<&mut Conn<SimTls>, Failure> {
    driver
        .conn
        .as_mut()
        .ok_or(Failure::Violated("no connection to the guard"))
}

fn conn_failure(error: ConnError) -> Failure {
    match error {
        ConnError::Channel(error) => Failure::Channel(error),
        ConnError::Mux(error) => Failure::Mux(error),
        error => Failure::Conn(error),
    }
}

fn feed(driver: &mut Driver) -> Result<(), Failure> {
    let input = core::mem::take(&mut driver.input);
    let now = driver.clock();
    conn(driver)?.receive(&input, now).map_err(conn_failure)
}

fn pump(driver: &mut Driver) -> Result<Note, Failure> {
    // Bound: `exchange` stops after `STEPS_MAX` steps.
    loop {
        feed(driver)?;
        if let Some(note) = conn(driver)?.next_note().map_err(conn_failure)? {
            return match note {
                Note::Closed { hops, cause, .. } => Err(closed(hops, cause)),
                note => Ok(note),
            };
        }
        if !driver.exchange() {
            return Err(Failure::Stalled);
        }
    }
}

pub fn closed(hops: usize, cause: Cause) -> Failure {
    match cause {
        Cause::Circuit(error) => Failure::Circuit { hops, error },
        Cause::Stream(error) => Failure::Stream(error),
        Cause::Destroyed(reason) => Failure::Circuit {
            hops,
            error: CircuitError::Destroyed(reason),
        },
    }
}

fn open(driver: &mut Driver) -> Result<(&mut Mux, &mut Vec<u8>), Failure> {
    conn(driver)?
        .split()
        .ok_or(Failure::Violated("the channel is not open"))
}

fn tunnel(driver: &mut Driver, circ_id: u32) -> Result<&mut Tunnel, Failure> {
    open(driver)?
        .0
        .tunnel(circ_id)
        .ok_or(Failure::Violated("the circuit left the mux without a note"))
}

fn open_tunnel(
    driver: &mut Driver,
    circ_id: u32,
) -> Result<(&mut Tunnel, &mut Vec<u8>, &mut Drbg), Failure> {
    let rng = &mut driver.rng;
    let (mux, out) = driver
        .conn
        .as_mut()
        .and_then(Conn::split)
        .ok_or(Failure::Violated("the channel is not open"))?;
    let tunnel = mux
        .tunnel(circ_id)
        .ok_or(Failure::Violated("the circuit left the mux without a note"))?;
    Ok((tunnel, out, rng))
}

fn build(driver: &mut Driver, plan: &Plan) -> Result<u32, Failure> {
    let key = hop_key(&driver.net.relays[0].identity, plan.kinds[0]);
    let rng = &mut driver.rng;
    let (mux, out) = driver
        .conn
        .as_mut()
        .and_then(Conn::split)
        .ok_or(Failure::Violated("the channel is not open"))?;
    let circ_id = mux
        .create(key, plan.requests[0].message(), rng, out)
        .map_err(Failure::Mux)?
        .map_err(|error| Failure::Circuit { hops: 0, error })?;
    // Bound: `exchange` stops after `STEPS_MAX` steps.
    while tunnel(driver, circ_id)?.circuit.hops() < plan.kinds.len() {
        let Note::Extended { hop, .. } = pump(driver)? else {
            return Err(Failure::Violated(
                "a relay message before the circuit was built",
            ));
        };
        let (Some(&kind), Some(request)) = (plan.kinds.get(hop + 1), plan.requests.get(hop + 1))
        else {
            continue;
        };
        let relay = &driver.net.relays[hop + 1];
        let specs = specifiers(&relay.identity, relay.address);
        let key = hop_key(&relay.identity, kind);
        let (tunnel, out, rng) = open_tunnel(driver, circ_id)?;
        tunnel
            .circuit
            .extend(&specs, key, request.message(), rng, out)
            .map_err(|error| Failure::Circuit {
                hops: hop + 1,
                error,
            })?;
    }
    Ok(circ_id)
}

fn deliver(driver: &mut Driver) -> Result<(), Failure> {
    match pump(driver)? {
        Note::Data {
            circ_id,
            stream_id,
            hop,
            tag,
            ..
        } => acknowledge(driver, circ_id, stream_id, hop, &tag),
        Note::Connected { .. } | Note::Ended { .. } => Ok(()),
        Note::Relay { command, .. } if command == RelayCommand::Sendme as u8 => Ok(()),
        Note::Extended { .. } => Err(Failure::Violated("an extension after the build")),
        Note::Resolved { .. }
        | Note::Relay { .. }
        | Note::Closed { .. }
        | Note::HalfClosedData { .. } => {
            Err(Failure::Violated("a relay message the exit never sends"))
        }
    }
}

fn acknowledge(
    driver: &mut Driver,
    circ_id: u32,
    stream_id: u16,
    hop: usize,
    tag: &SendmeTag,
) -> Result<(), Failure> {
    let cgo = tunnel(driver, circ_id)?.circuit.format(hop) == Some(RelayFormat::V1);
    let every = if cgo {
        u32::from(crate::relay::SENDME_INC_CELLS)
    } else {
        CIRCUIT_SENDME_EVERY
    };
    driver.circuit_cells += 1;
    if driver.circuit_cells.is_multiple_of(every) {
        let body = anon_rpc_tor::relay::sendme(tag);
        send(driver, circ_id, hop, RelayCommand::Sendme, 0, &body)?;
    }
    if cgo {
        return Ok(());
    }
    let cells = driver.stream_cells.entry(stream_id).or_default();
    *cells += 1;
    if (*cells).is_multiple_of(STREAM_SENDME_EVERY) {
        send(driver, circ_id, hop, RelayCommand::Sendme, stream_id, &[])?;
    }
    Ok(())
}

fn echo(driver: &mut Driver, circ_id: u32, plan: &Plan) -> Result<Vec<u8>, Failure> {
    let exit = plan.kinds.len() - 1;
    let mut ids = Vec::new();
    for _ in 0..plan.streams {
        let id = tunnel(driver, circ_id)?
            .streams
            .open(StreamKind::Data, exit)
            .map_err(Failure::Stream)?;
        let begin = anon_rpc_tor::relay::begin(b"echo.sim", 443, 0);
        send(driver, circ_id, exit, RelayCommand::Begin, id, &begin)?;
        ids.push(id);
    }
    // Bound: each turn handles one cell and `exchange` stops after `STEPS_MAX` steps.
    while !connected(driver, circ_id, &ids)? {
        deliver(driver)?;
    }
    let data_max = tunnel(driver, circ_id)?
        .circuit
        .format(exit)
        .map_or(0, |format| format.data_max(RelayCommand::Data));
    let mut sent = vec![Vec::new(); ids.len()];
    for (index, &len) in plan.echo_lens.iter().enumerate() {
        let len = len.min(data_max);
        let which = index % ids.len();
        let data: Vec<u8> = driver.rng.array::<498>()[..len].to_vec();
        send(driver, circ_id, exit, RelayCommand::Data, ids[which], &data)?;
        driver.observer.data(&data);
        sent[which].extend_from_slice(&data);
    }
    // Bound: each turn handles one cell and `exchange` stops after `STEPS_MAX` steps.
    while waiting(driver, circ_id, &ids, &sent)? {
        deliver(driver)?;
    }
    let mut echoed = Vec::new();
    for (&id, sent) in ids.iter().zip(&sent) {
        let mut received = Vec::new();
        let streams = &mut tunnel(driver, circ_id)?.streams;
        streams.read(id, &mut received, usize::MAX);
        if &received != sent {
            return Err(Failure::Violated("the echo differs from what was sent"));
        }
        if streams.close(id) {
            send(driver, circ_id, exit, RelayCommand::End, id, &[6])?;
        }
        echoed.extend_from_slice(&received);
    }
    settle(driver)?;
    Ok(echoed)
}

fn connected(driver: &mut Driver, circ_id: u32, ids: &[u16]) -> Result<bool, Failure> {
    let streams = &tunnel(driver, circ_id)?.streams;
    Ok(ids.iter().all(|&id| streams.is_connected(id)))
}

fn waiting(
    driver: &mut Driver,
    circ_id: u32,
    ids: &[u16],
    sent: &[Vec<u8>],
) -> Result<bool, Failure> {
    let streams = &tunnel(driver, circ_id)?.streams;
    Ok(ids
        .iter()
        .zip(sent)
        .any(|(&id, sent)| streams.buffered(id) < sent.len()))
}

fn settle(driver: &mut Driver) -> Result<(), Failure> {
    // Bound: `exchange` stops after `STEPS_MAX` steps.
    while driver.exchange() {
        feed(driver)?;
        // Bound: each turn removes one cell from the mux's input.
        while let Some(note) = conn(driver)?.next_note().map_err(conn_failure)? {
            if let Note::Closed { hops, cause, .. } = note {
                return Err(closed(hops, cause));
            }
        }
        let buffered = open(driver)?.0.buffered();
        if buffered == 0 && driver.link.to_client.is_empty() {
            return Ok(());
        }
    }
    Ok(())
}

fn send(
    driver: &mut Driver,
    circ_id: u32,
    hop: usize,
    command: RelayCommand,
    stream_id: u16,
    data: &[u8],
) -> Result<(), Failure> {
    let (tunnel, out, rng) = open_tunnel(driver, circ_id)?;
    tunnel
        .circuit
        .send(hop, command, stream_id, data, rng, out)
        .map(|_| ())
        .map_err(|error| Failure::Circuit {
            hops: hop + 1,
            error,
        })
}

pub fn holds(plan: &Plan, result: &Result<Vec<u8>, Failure>) -> bool {
    let failure = result.as_ref().err();
    match plan.fault {
        Fault::None => result.is_ok(),
        Fault::CorruptBackward { .. } => matches!(
            failure,
            Some(Failure::Circuit {
                error: CircuitError::Unrecognized,
                ..
            })
        ),
        Fault::DataBeforeConnected => matches!(
            failure,
            Some(Failure::Stream(StreamError::Unexpected { command, .. })) if *command == RelayCommand::Data as u8
        ),
        Fault::StrayStream => matches!(
            failure,
            Some(Failure::Stream(StreamError::UnknownStream(_)))
        ),
        Fault::LieOnCreate { hop } => {
            failure
                == Some(&Failure::Circuit {
                    hops: hop,
                    error: CircuitError::Handshake(HandshakeError::Refused),
                })
        }
        Fault::BadExtensions { hop } => {
            failure
                == Some(&Failure::Circuit {
                    hops: hop,
                    error: CircuitError::BadExtensions,
                })
        }
        Fault::MitmTls => failure == Some(&Failure::Channel(ChannelError::TlsCertMismatch)),
        Fault::ExpiredCerts => {
            failure == Some(&Failure::Channel(ChannelError::Cert(CertError::Expired)))
        }
        Fault::WrongIdentity => failure == Some(&Failure::Channel(ChannelError::IdentityMismatch)),
    }
}

pub fn kind(failure: &Failure) -> Option<TorKind> {
    match failure {
        Failure::Channel(error) => Some(error.kind()),
        Failure::Circuit {
            hops,
            error: CircuitError::Destroyed(reason),
        } => Some(Cause::Destroyed(*reason).kind(*hops)),
        Failure::Circuit { error, .. } => Some(error.kind()),
        Failure::Stream(error) => Some(error.kind()),
        Failure::Mux(error) => Some(error.kind()),
        Failure::Conn(error) => Some(error.kind()),
        Failure::Stalled | Failure::Violated(_) => None,
    }
}

pub fn expected_kind(fault: Fault) -> Option<TorKind> {
    match fault {
        Fault::None => None,
        Fault::LieOnCreate { .. }
        | Fault::BadExtensions { .. }
        | Fault::CorruptBackward { .. }
        | Fault::DataBeforeConnected
        | Fault::StrayStream => Some(TorKind::TorProtocolViolation),
        Fault::MitmTls | Fault::ExpiredCerts | Fault::WrongIdentity => {
            Some(TorKind::TorAccessFailed)
        }
    }
}

pub fn judge(seed: u64) -> Result<[u8; 32], String> {
    let outcome = run(seed);
    let failed_kind = outcome.result.as_ref().err().and_then(kind);
    if holds(&outcome.plan, &outcome.result) && failed_kind == expected_kind(outcome.plan.fault) {
        Ok(outcome.digest)
    } else {
        Err(format!(
            "seed {seed}: {:?} ended {:?}",
            outcome.plan, outcome.result
        ))
    }
}
