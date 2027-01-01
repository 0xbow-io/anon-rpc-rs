#![expect(
    clippy::cast_precision_loss,
    reason = "the report prints means and rates as floats"
)]

use tcpip::Config;
use tcpip_fuzz::link::LinkConfig;
use tcpip_fuzz::ours::Ours;
use tcpip_fuzz::smol::{Tuning, fork, vanilla};
use tcpip_fuzz::{Client, Event, Link, Server, Task, replay, run};

fn client(who: &str, task: &Task, seed: u64) -> Client {
    match who {
        "ours" => Client::Ours(Box::new(Ours::new(task, Config::new(), 1280, seed))),
        "fork" => Client::Fork(Box::new(fork::Host::client(task, Tuning::NYM_WASM, seed))),
        _ => Client::Vanilla(Box::new(vanilla::Host::client(
            task,
            Tuning::NYM_NATIVE,
            seed,
        ))),
    }
}

fn main() {
    let who = std::env::args().nth(1).unwrap_or_default();
    let rounds: u32 = std::env::args()
        .nth(2)
        .map_or(50, |value| value.parse().expect("rounds"));
    let loss: u64 = std::env::args()
        .nth(3)
        .map_or(0, |value| value.parse().expect("loss"));
    let paced = std::env::args().nth(4).is_some();
    let seed = 7;
    let task = Task::Download {
        bytes: if paced { 100 * 1024 } else { 1 << 20 },
        seed,
    };
    let link = LinkConfig {
        rtt_ms: 1_000,
        jitter_ms: if paced { 400 } else { 0 },
        loss_per_mille: loss,
        pace_ms: if paced { 10 } else { 0 },
        seed,
    };
    let mut server = Server::Vanilla(Box::new(vanilla::Host::server(
        task,
        Tuning::NYM_NATIVE,
        seed,
    )));
    let mut first = client(&who, &task, seed);
    unsafe_free_record();
    let outcome = run(task, &mut first, &mut server, &mut Link::new(link));
    assert!(outcome.exact, "the recorded run must deliver every byte");
    let events = outcome.events;
    let packets = events
        .iter()
        .filter(|event| matches!(event, Event::Receive(..)))
        .count() as u64
        + outcome.client_packets;
    let mut best = std::time::Duration::MAX;
    for _ in 0..rounds {
        let mut fresh = client(&who, &task, seed);
        best = best.min(replay(&events, &mut fresh));
    }
    println!(
        "{who}: {:.0} ns/packet (best of {rounds}), {packets} packets, {} client sent",
        best.as_nanos() as f64 / packets as f64,
        outcome.client_packets
    );
}

fn unsafe_free_record() {
    assert!(
        std::env::var_os("TCPIP_RECORD").is_some(),
        "run with TCPIP_RECORD=1"
    );
}
