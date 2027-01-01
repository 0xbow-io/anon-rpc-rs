use anon_rpc_nox::client::{Answer, Client, Handle, Purpose, TUNNELS_MAX};
use anon_rpc_nox::directory::Directory;
use anon_rpc_nox::kind::Kind;
use anon_rpc_nox::primitives::{sha256_public, sha256_two};
use anon_rpc_nox::rng::{Drbg, SEED_LEN};
use anon_rpc_nox::topology::{LAYER_ENTRY, LAYER_EXIT, LAYER_MIX};

use crate::directory::{Case, fetch};
use crate::exit::Behavior;
use crate::members::members;
use crate::server::{client_hello, frame, frame_reply, hello_reply};
use crate::world::{Faults, Reply, World};

pub const TIME_LIMIT_MS: u64 = 3_600_000;
pub const HOST: &str = "rpc.sim.test";
pub const ATTEMPTS_MAX: u32 = 4;
pub const READ_CHUNK: usize = 8_192;
pub const PAUSE_FROM_MS: u64 = 300;
pub const LOSE_HOP_MAX: u64 = 60;
pub const ONE_LOSS_MS_MAX: u64 = 5_000;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scenario {
    Clean,
    Lossy,
    DeadEntry,
    DeadMix,
    ExitDiesMidway,
    Rejects,
    Background,
    Isolation,
    Starved,
    EntriesDown,
    OneLoss,
    ClaimsRefused,
}

impl Scenario {
    pub const ALL: [Scenario; 12] = [
        Scenario::Clean,
        Scenario::Lossy,
        Scenario::DeadEntry,
        Scenario::DeadMix,
        Scenario::ExitDiesMidway,
        Scenario::Rejects,
        Scenario::Background,
        Scenario::Isolation,
        Scenario::Starved,
        Scenario::EntriesDown,
        Scenario::OneLoss,
        Scenario::ClaimsRefused,
    ];
}

#[derive(Clone, Debug)]
pub struct Outcome {
    pub digest: [u8; 32],
    pub scenario: Scenario,
    pub case: Case,
    pub verdict: Result<(), String>,
    pub elapsed_ms: u64,
    pub wasted: u64,
    pub uploaded_again: u64,
}

pub fn seed_bytes(seed: u64, label: &[u8]) -> [u8; SEED_LEN] {
    let first = sha256_public(&[label, &seed.to_be_bytes(), b"0"]);
    let second = sha256_public(&[label, &seed.to_be_bytes(), b"1"]);
    let mut out = [0u8; SEED_LEN];
    out[..32].copy_from_slice(&first);
    out[32..].copy_from_slice(&second);
    out
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Phase {
    Hello,
    Requests,
    Closing,
    Done,
}

struct Stream {
    handle: Option<Handle>,
    requests: Vec<(u32, Vec<u8>)>,
    next: usize,
    expected: Vec<u8>,
    got: Vec<u8>,
    phase: Phase,
    attempts: u32,
    failure: Option<Kind>,
    seen: Vec<Kind>,
    hello: Vec<u8>,
}

fn plan(rng: &mut Drbg, large: bool) -> Stream {
    let hello = client_hello(HOST, &rng.array::<16>());
    let mut expected = hello_reply(&hello);
    let count = 1 + rng.below(3);
    let sizes = [50u32, 3_000, 40_000, 140_000, 1_500_000];
    let bodies = [20usize, 2_000, 70_000];
    let mut requests = Vec::new();
    for _ in 0..count {
        let size = sizes[usize::try_from(rng.below(if large { 5 } else { 3 })).unwrap_or(0)];
        let body_len = bodies[usize::try_from(rng.below(3)).unwrap_or(0)];
        let body = crate::server::expand(&rng.array::<8>(), body_len);
        let framed = frame(size, &body);
        expected.extend_from_slice(&frame_reply(&framed));
        requests.push((size, framed));
    }
    Stream {
        handle: None,
        requests,
        next: 0,
        expected,
        got: Vec::new(),
        phase: Phase::Hello,
        attempts: 0,
        failure: None,
        seen: Vec::new(),
        hello,
    }
}

struct Peer {
    client: Client,
    streams: Vec<Stream>,
    current: usize,
    paused_until: u64,
    held: Vec<(u64, Reply)>,
}

fn answer(reply: &Reply) -> Answer<'_> {
    match reply {
        Reply::Accepted => Answer::Accepted,
        Reply::Batch(body) => Answer::Batch(body),
        Reply::Empty => Answer::Empty,
        Reply::Refused => Answer::Refused,
        Reply::Unreachable => Answer::Unreachable,
    }
}

fn retryable(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::ExitUnavailable | Kind::GatewayUnavailable | Kind::StreamTimeout
    )
}

fn drive_stream(client: &mut Client, stream: &mut Stream, now_ms: u64) {
    if stream.phase == Phase::Done {
        return;
    }
    let Some(handle) = stream.handle else {
        match client.open(HOST, 443, now_ms) {
            Ok(handle) => {
                stream.handle = Some(handle);
                stream.attempts += 1;
                stream.got.clear();
                stream.next = 0;
                stream.phase = Phase::Hello;
                if let Some(tunnel) = client.tunnel_mut(handle, now_ms) {
                    tunnel.write(&stream.hello, now_ms);
                }
            }
            Err(error) => {
                stream.failure = Some(error.kind);
                stream.phase = Phase::Done;
            }
        }
        return;
    };
    let Some(tunnel) = client.tunnel_mut(handle, now_ms) else {
        stream.phase = Phase::Done;
        return;
    };
    let mut buffer = [0u8; READ_CHUNK];
    // Bound: each turn drains at most `READ_CHUNK` bytes from a finite inbox.
    loop {
        let read = tunnel.read(&mut buffer);
        if read == 0 {
            break;
        }
        stream.got.extend_from_slice(&buffer[..read]);
    }
    if let Some(error) = tunnel.failure() {
        client.release(handle, now_ms);
        stream.handle = None;
        if stream.seen.len() < usize::try_from(ATTEMPTS_MAX).unwrap_or(0) {
            stream.seen.push(error.kind);
        }
        if retryable(error.kind) && stream.attempts < ATTEMPTS_MAX {
            return;
        }
        stream.failure = Some(error.kind);
        stream.phase = Phase::Done;
        return;
    }
    advance(client, handle, stream, now_ms);
}

fn advance(client: &mut Client, handle: Handle, stream: &mut Stream, now_ms: u64) {
    let Some(tunnel) = client.tunnel_mut(handle, now_ms) else {
        return;
    };
    let hello_len = hello_reply(&stream.hello).len();
    let mut due = hello_len;
    for request in stream.requests.iter().take(stream.next) {
        due += frame_reply(&request.1).len();
    }
    if stream.got.len() < due {
        return;
    }
    match stream.phase {
        Phase::Hello | Phase::Requests => {
            stream.phase = Phase::Requests;
            if let Some((_, framed)) = stream.requests.get(stream.next) {
                if tunnel.writable() >= framed.len() {
                    tunnel.write(framed, now_ms);
                    stream.next += 1;
                }
            } else {
                tunnel.shutdown();
                stream.phase = Phase::Closing;
            }
        }
        Phase::Closing => {
            if tunnel.at_eof() {
                client.release(handle, now_ms);
                stream.handle = None;
                stream.phase = Phase::Done;
            }
        }
        Phase::Done => {}
    }
}

fn setup(scenario: Scenario, world: &mut World, rng: &mut Drbg) -> (Faults, u64) {
    let pick = |world: &World, layer: u8, rng: &mut Drbg| -> usize {
        let choices: Vec<usize> = (0..world.members.len())
            .filter(|at| world.members[*at].layer == layer)
            .collect();
        choices[usize::try_from(rng.below(choices.len() as u64)).unwrap_or(0)]
    };
    let mut faults = Faults::default();
    let mut pause = 0;
    match scenario {
        Scenario::Lossy => {
            faults = Faults {
                drop_per_mille: 40,
                duplicate_per_mille: 40,
                jitter_ms: 400,
            };
        }
        Scenario::DeadEntry => {
            let at = pick(world, LAYER_ENTRY, rng);
            world.dead[at] = true;
        }
        Scenario::DeadMix => {
            let at = pick(world, LAYER_MIX, rng);
            world.dead[at] = true;
        }
        Scenario::EntriesDown => {
            for at in 0..world.members.len() {
                if world.members[at].layer == LAYER_ENTRY {
                    world.dead[at] = true;
                }
            }
        }
        Scenario::ClaimsRefused => world.claims_down = true,
        Scenario::OneLoss => world.lose_hop = Some(rng.below(LOSE_HOP_MAX)),
        Scenario::Background => pause = 40_000 + rng.below(160_000),
        _ => {}
    }
    world.faults = faults;
    (faults, pause)
}

fn behaviors(scenario: Scenario) -> Vec<Behavior> {
    match scenario {
        Scenario::Rejects => vec![
            Behavior {
                reject_opens: 1,
                ..Behavior::default()
            },
            Behavior {
                reject_opens: 1,
                ..Behavior::default()
            },
            Behavior::default(),
        ],
        Scenario::Starved => vec![
            Behavior {
                starve: true,
                ..Behavior::default()
            };
            3
        ],
        _ => Vec::new(),
    }
}

pub fn run(seed: u64) -> Outcome {
    let mut rng = Drbg::new(&seed_bytes(seed, b"world"));
    let members = members(&mut rng);
    let case = Case::ALL[usize::try_from(seed % Case::ALL.len() as u64).unwrap_or(0)];
    let scenario = Scenario::ALL[usize::try_from(
        (seed / Case::ALL.len() as u64) % Scenario::ALL.len() as u64,
    )
    .unwrap_or(0)];
    let mut outcome = Outcome {
        digest: [0; 32],
        scenario,
        case,
        verdict: Ok(()),
        elapsed_ms: 0,
        wasted: 0,
        uploaded_again: 0,
    };
    let got = fetch(&members, case).err().map(|error| error.kind);
    if got != case.expected() {
        outcome.verdict = Err(format!(
            "directory {case:?}: got {got:?}, wanted {:?}",
            case.expected()
        ));
        return outcome;
    }
    let directory = match fetch(&members, Case::Honest) {
        Ok(directory) => directory,
        Err(error) => {
            outcome.verdict = Err(format!("honest directory refused: {error}"));
            return outcome;
        }
    };
    check_directory(&directory, &members, &mut outcome);
    if outcome.verdict.is_err() {
        return outcome;
    }
    traffic(seed, scenario, members, &directory, &mut rng, &mut outcome);
    outcome
}

fn check_directory(
    directory: &Directory,
    members: &[crate::members::Member],
    outcome: &mut Outcome,
) {
    let same = directory.nodes.len() == members.len()
        && directory.nodes.iter().zip(members).all(|(node, member)| {
            node.member.sphinx_key == member.key && node.member.url == member.url
        });
    if !same {
        outcome.verdict = Err(String::from(
            "the verified directory differs from the network",
        ));
    }
}

fn traffic(
    seed: u64,
    scenario: Scenario,
    members: Vec<crate::members::Member>,
    directory: &Directory,
    rng: &mut Drbg,
    outcome: &mut Outcome,
) {
    let mut world = World::new(
        members,
        Faults::default(),
        &seed_bytes(seed, b"net"),
        &behaviors(scenario),
    );
    let (_, pause) = setup(scenario, &mut world, rng);
    let peers_count = if scenario == Scenario::Isolation {
        2
    } else {
        1
    };
    let mut peers = Vec::new();
    for at in 0..peers_count {
        let client_seed = seed_bytes(seed, format!("client {at}").as_bytes());
        let client = match Client::new(directory, &client_seed, 0) {
            Ok(client) => client,
            Err(error) => {
                outcome.verdict = Err(format!("client refused: {error}"));
                return;
            }
        };
        let large = scenario != Scenario::Lossy;
        let streams = (0..2).map(|_| plan(rng, large)).collect();
        peers.push(Peer {
            client,
            streams,
            current: 0,
            paused_until: 0,
            held: Vec::new(),
        });
    }
    if scenario == Scenario::Isolation {
        let checked = Client::new(directory, &seed_bytes(seed, b"limit"), 0)
            .map_err(|error| format!("client refused: {error}"))
            .and_then(|mut client| limit_check(&mut client));
        if let Err(problem) = checked {
            outcome.verdict = Err(problem);
            return;
        }
    }
    let result = run_loop(scenario, &mut world, &mut peers, pause, outcome);
    outcome.wasted = world.wasted_bytes;
    outcome.uploaded_again = world.uploaded_again;
    outcome.digest = sha256_two(&world.digest, &outcome.digest);
    outcome.verdict = result
        .and_then(|()| judge(scenario, &peers))
        .and_then(|()| match scenario {
            Scenario::OneLoss if outcome.elapsed_ms > ONE_LOSS_MS_MAX => Err(format!(
                "one lost packet held two streams up for {} ms",
                outcome.elapsed_ms
            )),
            Scenario::Clean if outcome.wasted > 0 => Err(format!(
                "a network without faults carried {} bytes twice",
                outcome.wasted
            )),
            _ if outcome.uploaded_again > 0 => Err(format!(
                "{} confirmed bytes were uploaded again",
                outcome.uploaded_again
            )),
            _ => Ok(()),
        });
}

fn limit_check(client: &mut Client) -> Result<(), String> {
    let mut handles = Vec::new();
    for _ in 0..TUNNELS_MAX {
        handles.push(
            client
                .open(HOST, 443, 0)
                .map_err(|error| format!("open below the limit: {error}"))?,
        );
    }
    let over = client.open(HOST, 443, 0).err().map(|error| error.kind);
    for handle in handles {
        client.release(handle, 0);
    }
    if over != Some(Kind::ClientLimit) {
        return Err(format!("the tunnel past the limit gave {over:?}"));
    }
    if client
        .open("10.0.0.1", 443, 0)
        .err()
        .map(|error| error.kind)
        != Some(Kind::ExitRefused)
    {
        return Err(String::from("an address target was not refused"));
    }
    if client.open(HOST, 8545, 0).err().map(|error| error.kind) != Some(Kind::ExitRefused) {
        return Err(String::from("a port other than 443 was not refused"));
    }
    Ok(())
}

fn run_loop(
    scenario: Scenario,
    world: &mut World,
    peers: &mut [Peer],
    pause: u64,
    outcome: &mut Outcome,
) -> Result<(), String> {
    let mut now = 0u64;
    let mut turns = 0u64;
    let mut exit_killed = false;
    if pause > 0 {
        peers[0].paused_until = PAUSE_FROM_MS + pause;
    }
    // Bound: virtual time rises every turn and stops at `TIME_LIMIT_MS`.
    while now <= TIME_LIMIT_MS {
        turns += 1;
        for (at, peer) in peers.iter_mut().enumerate() {
            if now < peer.paused_until && now >= PAUSE_FROM_MS {
                continue;
            }
            for (token, reply) in std::mem::take(&mut peer.held) {
                peer.client.on_answer(token, &answer(&reply), now);
            }
            drive_peer(at, peer, world, now);
        }
        if scenario == Scenario::ExitDiesMidway && !exit_killed && peers[0].current >= 1 {
            let exit = peers[0].client.route().exit;
            world.dead[exit] = true;
            exit_killed = true;
        }
        if scenario == Scenario::Isolation && turns.is_multiple_of(8) {
            isolation_check(peers)?;
        }
        if peers.iter().all(|peer| peer.current >= peer.streams.len()) {
            outcome.elapsed_ms = now;
            return Ok(());
        }
        let answers = world.step(now);
        for (client, token, reply) in answers {
            if let Some(peer) = peers.get_mut(client) {
                peer.held.push((token, reply));
            }
        }
        now = next_time(world, peers, now);
    }
    Err(format!("the run did not finish in {TIME_LIMIT_MS} ms"))
}

fn drive_peer(at: usize, peer: &mut Peer, world: &mut World, now: u64) {
    if let Some(stream) = peer.streams.get_mut(peer.current) {
        drive_stream(&mut peer.client, stream, now);
        if stream.phase == Phase::Done {
            peer.current += 1;
        }
    }
    // Bound: the client's packet queue and claim slots are bounded.
    while let Some(request) = peer.client.poll_request(now) {
        match request.purpose {
            Purpose::Packet => {
                world.post_packet(at, request.token, &request.host, request.body, now);
            }
            Purpose::Claim => {
                world.post_claim(at, request.token, &request.host, &request.body, now);
            }
        }
    }
}

fn next_time(world: &World, peers: &[Peer], now: u64) -> u64 {
    let mut next = now + 50;
    if let Some(at) = world.next_at() {
        next = next.min(at);
    }
    for peer in peers {
        if let Some(at) = peer.client.deadline() {
            next = next.min(at);
        }
        if !peer.held.is_empty() {
            next = next.min(now + 1);
        }
    }
    next.max(now + 1)
}

fn isolation_check(peers: &[Peer]) -> Result<(), String> {
    let (Some(first), Some(second)) = (peers.first(), peers.get(1)) else {
        return Ok(());
    };
    let ids: Vec<&[u8; 16]> = first.client.reply_ids().collect();
    if second.client.reply_ids().any(|id| ids.contains(&id)) {
        return Err(String::from("two isolation keys share a reply block"));
    }
    let tunnels: Vec<&[u8; 16]> = first.client.tunnel_ids().collect();
    if second.client.tunnel_ids().any(|id| tunnels.contains(&id)) {
        return Err(String::from("two isolation keys share a tunnel"));
    }
    Ok(())
}

fn judge(scenario: Scenario, peers: &[Peer]) -> Result<(), String> {
    for (at, peer) in peers.iter().enumerate() {
        for (index, stream) in peer.streams.iter().enumerate() {
            if matches!(scenario, Scenario::EntriesDown | Scenario::ClaimsRefused) {
                let blamed = stream
                    .seen
                    .iter()
                    .any(|kind| *kind != Kind::GatewayUnavailable);
                if stream.failure != Some(Kind::GatewayUnavailable) || blamed {
                    return Err(format!(
                        "client {at} stream {index}: {scenario:?} gave {:?}",
                        stream.seen
                    ));
                }
                continue;
            }
            if scenario == Scenario::Starved {
                if stream.failure != Some(Kind::ReplyBlocksExhausted) {
                    return Err(format!(
                        "client {at} stream {index}: a starving exit gave {:?}",
                        stream.failure
                    ));
                }
                continue;
            }
            if let Some(kind) = stream.failure {
                return Err(format!(
                    "client {at} stream {index} failed: {}",
                    kind.name()
                ));
            }
            if scenario == Scenario::Rejects && stream.attempts != 1 {
                return Err(format!(
                    "client {at} stream {index}: a refused open took {} streams, not one reopened tunnel",
                    stream.attempts
                ));
            }
            if stream.got != stream.expected {
                let first = stream
                    .got
                    .iter()
                    .zip(&stream.expected)
                    .position(|(a, b)| a != b);
                return Err(format!(
                    "client {at} stream {index}: {} bytes, wanted {}, first difference {first:?}",
                    stream.got.len(),
                    stream.expected.len()
                ));
            }
        }
    }
    Ok(())
}

pub fn exits_of(world: &World) -> Vec<usize> {
    (0..world.members.len())
        .filter(|at| world.members[*at].layer == LAYER_EXIT)
        .collect()
}
