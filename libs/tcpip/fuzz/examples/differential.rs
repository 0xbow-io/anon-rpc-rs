use tcpip::Config;
use tcpip_fuzz::link::{LinkConfig, mix};
use tcpip_fuzz::ours::Ours;
use tcpip_fuzz::smol::{Tuning, fork, vanilla};
use tcpip_fuzz::{Client, Link, Outcome, Server, Task, run};

fn scenario(seed: u64) -> (Task, LinkConfig) {
    let state = mix(seed);
    let bytes = 1 + usize::try_from(state % 300_000).unwrap_or(0);
    let task = if state >> 60 < 5 {
        Task::Echo {
            bytes: bytes / 4 + 1,
            seed,
        }
    } else {
        Task::Download { bytes, seed }
    };
    let link = LinkConfig {
        rtt_ms: 500 + (state >> 8) % 2500,
        jitter_ms: (state >> 20) % 800,
        loss_per_mille: (state >> 32) % 60,
        pace_ms: 1 + (state >> 40) % 20,
        seed,
    };
    (task, link)
}

fn once(seed: u64, peer_fork: bool) -> (Outcome, String) {
    let (task, link) = scenario(seed);
    let quiet = Tuning {
        keep_alive_ms: None,
        ..Tuning::NYM_WASM
    };
    let mut server = if peer_fork {
        Server::Fork(Box::new(fork::Host::server(task, quiet, seed)))
    } else {
        Server::Vanilla(Box::new(vanilla::Host::server(
            task,
            Tuning::NYM_NATIVE,
            seed,
        )))
    };
    let mut client = Client::Ours(Box::new(Ours::new(
        &task,
        Config {
            keepalive_idle_ms: std::env::var_os("NO_KEEPALIVE")
                .map_or(Config::new().keepalive_idle_ms, |_| None),
            ..Config::new()
        },
        1280,
        seed,
    )));
    let outcome = run(task, &mut client, &mut server, &mut Link::new(link));
    let client_state = match &client {
        Client::Ours(ours) => format!("{:?}", ours.state()),
        _ => String::new(),
    };
    let server_state = match &server {
        Server::Vanilla(host) => format!("{}", host.state()),
        Server::Fork(host) => format!("{}", host.state()),
    };
    let detail =
        format!("{task:?} {link:?} client {client_state} server {server_state}: {outcome:?}");
    (outcome, detail)
}

fn main() {
    let mut args = std::env::args().skip(1);
    let count: u64 = args
        .next()
        .map_or(200, |value| value.parse().expect("count"));
    let only: Option<u64> = args.next().map(|value| value.parse().expect("seed"));
    let mut wrong = 0;
    let mut unfinished = [0u64; 2];
    let mut fork_last_ack = 0;
    for seed in (0..count).filter(|seed| only.is_none_or(|only| only == *seed)) {
        for (index, peer_fork) in [false, true].into_iter().enumerate() {
            let (outcome, detail) = once(seed, peer_fork);
            if outcome.failure.is_some() || (outcome.done_ms.is_some() && !outcome.exact) {
                wrong += 1;
                println!("seed {seed} wrong bytes: {detail}");
            } else if outcome.done_ms.is_none() {
                let stalled = peer_fork && detail.contains("server LAST-ACK");
                fork_last_ack += u64::from(stalled);
                unfinished[index] += u64::from(!stalled);
                println!(
                    "seed {seed} unfinished{}: {detail}",
                    if stalled {
                        " (fork peer stalled in LAST-ACK)"
                    } else {
                        ""
                    }
                );
            }
        }
    }
    println!(
        "{count} seeds against each peer: {wrong} with wrong bytes; unfinished {} against smoltcp 0.13.1 and {} against the Nym fork, plus {fork_last_ack} where the fork stopped retransmitting in LAST-ACK",
        unfinished[0], unfinished[1]
    );
    assert_eq!(wrong, 0, "a run delivered wrong bytes");
    assert_eq!(unfinished, [0, 0], "a run did not finish");
}
