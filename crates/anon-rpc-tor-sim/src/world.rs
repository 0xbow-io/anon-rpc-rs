use anon_rpc_tor::cell::{self, CIRC_ID_LEN};
use anon_rpc_tor::cert::CertError;
use anon_rpc_tor::channel::{ChannelError, Clock, Handshake, Progress, Target};
use anon_rpc_tor::circuit::{self, Circuit, CircuitError, Event, HopKey};
use anon_rpc_tor::handshake::HandshakeError;
use anon_rpc_tor::link::NetAddress;
use anon_rpc_tor::relay::{LinkSpecifier, RelayCommand};
use anon_rpc_tor::rng::{Drbg, SEED_LEN};
use anon_rpc_tor::stream::{Kind as StreamKind, StreamError, StreamMap};
use sha2_hmac::Sha256;

use crate::identity::Identity;
use crate::keys;
use crate::relay::{Behavior, Link, Network, Relay};

pub const NOW_S: u64 = 1_798_000_000;
const CERTS_LIFETIME_S: u64 = 30 * 24 * 3_600;
const STEPS_MAX: u32 = 4_096;
const STEP_MS: u64 = 7;
const ECHO_CELLS_MAX: u64 = 12;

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
    Violated(&'static str),
}

pub struct Outcome {
    pub plan: Plan,
    pub digest: [u8; 32],
    pub result: Result<Vec<u8>, Failure>,
}

fn seeded(seed: u64, label: &[u8]) -> Drbg {
    let mut bytes = [0u8; SEED_LEN];
    bytes[..8].copy_from_slice(&seed.to_be_bytes());
    bytes[8..8 + label.len()].copy_from_slice(label);
    Drbg::new(&bytes)
}

pub fn plan(seed: u64) -> Plan {
    let mut rng = seeded(seed, b"plan");
    let hops = 1 + usize::try_from(rng.below(3)).expect("small");
    let kinds = (0..hops)
        .map(|hop| match rng.below(if hop == 0 { 3 } else { 2 }) {
            0 => Kind::Ntor3,
            1 => Kind::Ntor,
            _ => Kind::Fast,
        })
        .collect();
    let fault = match rng.below(10) {
        0 | 1 => Fault::LieOnCreate {
            hop: usize::try_from(rng.below(hops as u64)).expect("small"),
        },
        2 => Fault::CorruptBackward {
            hop: usize::try_from(rng.below(hops as u64)).expect("small"),
        },
        3 => Fault::MitmTls,
        4 => Fault::ExpiredCerts,
        5 => Fault::WrongIdentity,
        6 => Fault::DataBeforeConnected,
        7 => Fault::StrayStream,
        _ => Fault::None,
    };
    let streams = 1 + usize::try_from(rng.below(3)).expect("small");
    let echo_lens = (0..=rng.below(ECHO_CELLS_MAX))
        .map(|_| 1 + usize::try_from(rng.below(498)).expect("small"))
        .collect();
    Plan {
        kinds,
        streams,
        fault,
        echo_lens,
    }
}

struct Driver {
    net: Network,
    link: Link,
    input: Vec<u8>,
    out: Vec<u8>,
    rng: Drbg,
    transcript: Sha256,
    step: u32,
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
        self.transcript.update(&[0]);
        self.transcript.update(&self.out);
        self.link.from_client.append(&mut self.out);
        self.net.serve(&mut self.link);
        let available = self.link.to_client.len();
        let take = if available == 0 {
            0
        } else {
            1 + usize::try_from(self.rng.below(available as u64)).expect("fits")
        };
        let chunk: Vec<u8> = self.link.to_client.drain(..take).collect();
        self.transcript.update(&[1]);
        self.transcript.update(&chunk);
        self.input.extend_from_slice(&chunk);
        true
    }
}

fn world(seed: u64, plan: &Plan) -> Network {
    let mut rng = seeded(seed, b"world");
    let relays = keys::pool(1024)
        .into_iter()
        .take(plan.kinds.len())
        .enumerate()
        .map(|(index, rsa)| {
            let exit = index + 1 == plan.kinds.len();
            let behavior = match plan.fault {
                Fault::LieOnCreate { hop } if hop == index => Behavior::LieOnCreate,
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
            }
        })
        .collect();
    Network::new(relays, seeded(seed, b"relays"), NOW_S)
}

fn hop_key(identity: &Identity, kind: Kind) -> HopKey {
    match kind {
        Kind::Fast => HopKey::Fast,
        Kind::Ntor => HopKey::Ntor(identity.ntor_key()),
        Kind::Ntor3 => HopKey::Ntor3(identity.ntor3_key()),
    }
}

pub fn run(seed: u64) -> Outcome {
    let plan = plan(seed);
    let net = world(seed, &plan);
    let mut driver = Driver {
        net,
        link: Link::new(0),
        input: Vec::new(),
        out: Vec::new(),
        rng: seeded(seed, b"client"),
        transcript: Sha256::new(),
        step: 0,
    };
    let result = drive(&mut driver, &plan);
    Outcome {
        plan,
        digest: driver.transcript.finalize(),
        result,
    }
}

fn drive(driver: &mut Driver, plan: &Plan) -> Result<Vec<u8>, Failure> {
    open_channel(driver, plan)?;
    let mut circuit = build(driver, plan)?;
    echo(driver, &mut circuit, plan)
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

fn specifiers(identity: &Identity, address: [u8; 4]) -> Vec<LinkSpecifier> {
    vec![
        LinkSpecifier::Ipv4(address, 9001),
        LinkSpecifier::RsaId(identity.rsa_id()),
        LinkSpecifier::Ed25519Id(identity.ed_id()),
    ]
}

fn build(driver: &mut Driver, plan: &Plan) -> Result<Circuit, Failure> {
    let circ_id = circuit::initiator_circ_id(&mut driver.rng);
    let key = hop_key(&driver.net.relays[0].identity, plan.kinds[0]);
    let mut circuit = Circuit::create(circ_id, key, &[], &mut driver.rng, &mut driver.out)
        .map_err(|error| Failure::Circuit { hops: 0, error })?;
    // Bound: `exchange` stops after `STEPS_MAX` steps.
    while circuit.hops() < plan.kinds.len() {
        let hops = circuit.hops();
        let extended = next_event(driver, &mut circuit)?;
        if !extended {
            return Err(Failure::Violated(
                "a relay message before the circuit was built",
            ));
        }
        if circuit.hops() == hops {
            return Err(Failure::Stalled);
        }
        if let Some(&kind) = plan.kinds.get(circuit.hops()) {
            let relay = &driver.net.relays[circuit.hops()];
            let specs = specifiers(&relay.identity, relay.address);
            let key = hop_key(&relay.identity, kind);
            circuit
                .extend(&specs, key, &[], &mut driver.rng, &mut driver.out)
                .map_err(|error| Failure::Circuit {
                    hops: circuit.hops(),
                    error,
                })?;
        }
    }
    Ok(circuit)
}

fn next_event(driver: &mut Driver, circuit: &mut Circuit) -> Result<bool, Failure> {
    let (data, _) = next_relay(driver, circuit, None)?;
    Ok(data.is_none())
}

type Received = (Option<(u8, Vec<u8>)>, usize);

fn next_relay(
    driver: &mut Driver,
    circuit: &mut Circuit,
    _want: Option<u8>,
) -> Result<Received, Failure> {
    // Bound: `exchange` stops after `STEPS_MAX` steps.
    loop {
        if let Some((raw, used)) =
            cell::decode(&driver.input, CIRC_ID_LEN).expect("relays send cells the codec reads")
        {
            let hops = circuit.hops();
            let event = circuit
                .on_cell(&raw)
                .map_err(|error| Failure::Circuit { hops, error });
            let received = match event? {
                Event::Extended { hop, .. } => (None, hop),
                Event::Relay { hop, cell, .. } => (Some((cell.command, cell.data.to_vec())), hop),
                Event::Destroyed { reason } => {
                    return Err(Failure::Circuit {
                        hops,
                        error: CircuitError::Destroyed(reason),
                    });
                }
            };
            driver.input.drain(..used);
            return Ok(received);
        }
        if !driver.exchange() {
            return Err(Failure::Stalled);
        }
    }
}

fn deliver(
    driver: &mut Driver,
    circuit: &mut Circuit,
    streams: &mut StreamMap,
) -> Result<(), Failure> {
    // Bound: `exchange` stops after `STEPS_MAX` steps.
    loop {
        if let Some((raw, used)) =
            cell::decode(&driver.input, CIRC_ID_LEN).expect("relays send cells the codec reads")
        {
            let hops = circuit.hops();
            let event = circuit
                .on_cell(&raw)
                .map_err(|error| Failure::Circuit { hops, error })?;
            let result = match event {
                Event::Relay { hop, cell, .. } => match cell.command() {
                    Ok(command) => streams
                        .on_message(hop, command, cell.stream_id, cell.data)
                        .map(|_| ())
                        .map_err(Failure::Stream),
                    Err(error) => Err(Failure::Circuit {
                        hops,
                        error: CircuitError::Relay(error),
                    }),
                },
                Event::Extended { .. } => Err(Failure::Violated("an extension after the build")),
                Event::Destroyed { reason } => Err(Failure::Circuit {
                    hops,
                    error: CircuitError::Destroyed(reason),
                }),
            };
            driver.input.drain(..used);
            return result;
        }
        if !driver.exchange() {
            return Err(Failure::Stalled);
        }
    }
}

fn echo(driver: &mut Driver, circuit: &mut Circuit, plan: &Plan) -> Result<Vec<u8>, Failure> {
    let exit = circuit.hops() - 1;
    let mut streams = StreamMap::new(&mut driver.rng);
    let mut ids = Vec::new();
    for _ in 0..plan.streams {
        let id = streams
            .open(StreamKind::Data, exit)
            .map_err(Failure::Stream)?;
        let begin = anon_rpc_tor::relay::begin(b"echo.sim", 443, 0);
        send(driver, circuit, exit, RelayCommand::Begin, id, &begin)?;
        ids.push(id);
    }
    // Bound: each turn handles one cell and `exchange` stops after `STEPS_MAX` steps.
    while !ids.iter().all(|&id| streams.is_connected(id)) {
        deliver(driver, circuit, &mut streams)?;
    }
    let mut sent = vec![Vec::new(); ids.len()];
    for (index, &len) in plan.echo_lens.iter().enumerate() {
        let which = index % ids.len();
        let data: Vec<u8> = driver.rng.array::<498>()[..len].to_vec();
        send(driver, circuit, exit, RelayCommand::Data, ids[which], &data)?;
        sent[which].extend_from_slice(&data);
    }
    // Bound: each turn handles one cell and `exchange` stops after `STEPS_MAX` steps.
    while ids
        .iter()
        .zip(&sent)
        .any(|(&id, sent)| streams.buffered(id) < sent.len())
    {
        deliver(driver, circuit, &mut streams)?;
    }
    let mut echoed = Vec::new();
    for (&id, sent) in ids.iter().zip(&sent) {
        let mut received = Vec::new();
        streams.read(id, &mut received, usize::MAX);
        if &received != sent {
            return Err(Failure::Violated("the echo differs from what was sent"));
        }
        if streams.close(id) {
            send(driver, circuit, exit, RelayCommand::End, id, &[6])?;
        }
        echoed.extend_from_slice(&received);
    }
    // Bound: each turn handles one cell and `exchange` stops after `STEPS_MAX` steps.
    while driver.exchange() && !(driver.input.is_empty() && driver.link.to_client.is_empty()) {
        if !driver.input.is_empty() {
            deliver(driver, circuit, &mut streams)?;
        }
    }
    Ok(echoed)
}

fn send(
    driver: &mut Driver,
    circuit: &mut Circuit,
    hop: usize,
    command: RelayCommand,
    stream_id: u16,
    data: &[u8],
) -> Result<(), Failure> {
    circuit
        .send(
            hop,
            command,
            stream_id,
            data,
            &mut driver.rng,
            &mut driver.out,
        )
        .map(|_| ())
        .map_err(|error| Failure::Circuit {
            hops: circuit.hops(),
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
        Fault::MitmTls => failure == Some(&Failure::Channel(ChannelError::TlsCertMismatch)),
        Fault::ExpiredCerts => {
            failure == Some(&Failure::Channel(ChannelError::Cert(CertError::Expired)))
        }
        Fault::WrongIdentity => failure == Some(&Failure::Channel(ChannelError::IdentityMismatch)),
    }
}

pub fn judge(seed: u64) -> Result<[u8; 32], String> {
    let outcome = run(seed);
    if holds(&outcome.plan, &outcome.result) {
        Ok(outcome.digest)
    } else {
        Err(format!(
            "seed {seed}: {:?} ended {:?}",
            outcome.plan, outcome.result
        ))
    }
}
