#![expect(
    clippy::disallowed_methods,
    reason = "the benchmark reads the clock and runs its echo peers on threads of their own"
)]

mod ours;
mod theirs;

use std::io::{Read, Write};
use std::net::{Ipv4Addr, SocketAddr, TcpListener};
use std::process::Command;
use std::time::Duration;

pub(crate) const MESSAGE_BYTES: usize = 64;
pub(crate) const CHUNK_BYTES: usize = 64 * 1024;
pub(crate) const TIMER_TASKS: u32 = 1000;
pub(crate) const TIMER_ROUNDS: u32 = 20;
pub(crate) const SPAWN_TASKS: u32 = 1000;
pub(crate) const SPAWN_ROUNDS: u32 = 100;
pub(crate) const IDLE: Duration = Duration::from_secs(3);
const REPETITIONS: usize = 5;
const CHILD: &str = "--child";

#[derive(Clone, Copy, Debug)]
pub(crate) enum Scenario {
    Latency { connections: u32, round_trips: u32 },
    Throughput { connections: u32, bytes: u64 },
    Hop { round_trips: u32 },
    Spawn,
    Connect { count: u32 },
    Timers,
    Idle,
}

const SCENARIOS: [(&str, Scenario); 11] = [
    (
        "latency-1",
        Scenario::Latency {
            connections: 1,
            round_trips: 20_000,
        },
    ),
    (
        "latency-8",
        Scenario::Latency {
            connections: 8,
            round_trips: 2_500,
        },
    ),
    (
        "latency-64",
        Scenario::Latency {
            connections: 64,
            round_trips: 1_000,
        },
    ),
    (
        "throughput-1",
        Scenario::Throughput {
            connections: 1,
            bytes: 512 << 20,
        },
    ),
    (
        "throughput-64",
        Scenario::Throughput {
            connections: 64,
            bytes: 16 << 20,
        },
    ),
    (
        "hop",
        Scenario::Hop {
            round_trips: 20_000,
        },
    ),
    ("spawn", Scenario::Spawn),
    ("connect", Scenario::Connect { count: 500 }),
    ("timers", Scenario::Timers),
    ("idle", Scenario::Idle),
    (
        "setup",
        Scenario::Latency {
            connections: 1,
            round_trips: 1,
        },
    ),
];

const RUNTIMES: [&str; 3] = ["poll-loop", "poll-loop-caller", "tokio"];

fn echo_server() -> SocketAddr {
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).expect("a loopback listener");
    let address = listener.local_addr().expect("its address");
    std::thread::spawn(move || {
        for accepted in listener.incoming() {
            let Ok(mut peer) = accepted else {
                return;
            };
            peer.set_nodelay(true).expect("no delay");
            std::thread::spawn(move || {
                let mut buffer = vec![0_u8; CHUNK_BYTES];
                while let Ok(read @ 1..) = peer.read(&mut buffer) {
                    if peer.write_all(&buffer[..read]).is_err() {
                        return;
                    }
                }
            });
        }
    });
    address
}

pub(crate) fn thread_count() -> u64 {
    let output = Command::new("ps")
        .args(["-M", "-p", &std::process::id().to_string()])
        .output()
        .expect("ps runs");
    let lines = String::from_utf8_lossy(&output.stdout).lines().count();
    u64::try_from(lines.saturating_sub(1)).expect("few")
}

fn child(runtime: &str, name: &str, address: SocketAddr) {
    let scenario = SCENARIOS
        .iter()
        .find(|(known, _)| *known == name)
        .map_or_else(|| panic!("no scenario {name}"), |(_, scenario)| *scenario);
    let report = match runtime {
        "poll-loop" => ours::run(scenario, false, address),
        "poll-loop-caller" => ours::run(scenario, true, address),
        "tokio" => theirs::run(scenario, address),
        _ => panic!("no runtime {runtime}"),
    };
    println!("{report}");
}

#[derive(Debug, Default, Clone)]
struct Measured {
    inner: String,
    cpu_s: f64,
    instructions: u64,
    peak_bytes: u64,
    rss_bytes: u64,
}

fn field(report: &str, name: &str) -> u64 {
    report
        .lines()
        .find_map(|line| line.trim().strip_suffix(name)?.trim().parse().ok())
        .unwrap_or_else(|| panic!("no {name} in: {report}"))
}

fn seconds(report: &str, name: &str) -> f64 {
    report
        .lines()
        .find_map(|line| {
            let words: Vec<&str> = line.split_whitespace().collect();
            let at = words.iter().position(|word| *word == name)?;
            words.get(at.checked_sub(1)?)?.parse().ok()
        })
        .unwrap_or_else(|| panic!("no {name} in: {report}"))
}

fn measure(runtime: &str, name: &str, address: SocketAddr) -> Measured {
    let output = Command::new("/usr/bin/time")
        .arg("-l")
        .arg(std::env::current_exe().expect("this program"))
        .args([CHILD, runtime, name, &address.to_string()])
        .output()
        .expect("/usr/bin/time runs");
    let report = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{runtime} {name}: {report}");
    Measured {
        inner: String::from_utf8_lossy(&output.stdout).trim().to_owned(),
        cpu_s: seconds(&report, "user") + seconds(&report, "sys"),
        instructions: field(&report, "instructions retired"),
        peak_bytes: field(&report, "peak memory footprint"),
        rss_bytes: field(&report, "maximum resident set size"),
    }
}

fn wall(inner: &str) -> f64 {
    inner
        .split_whitespace()
        .next()
        .and_then(|first| first.parse().ok())
        .unwrap_or(f64::MAX)
}

fn spread<T: Copy + PartialOrd>(runs: &[Measured], value: impl Fn(&Measured) -> T) -> [T; 3] {
    let mut values: Vec<T> = runs.iter().map(value).collect();
    values.sort_by(|a, b| a.partial_cmp(b).expect("ordered"));
    [
        values[0],
        values[values.len() / 2],
        values[values.len() - 1],
    ]
}

fn report(name: &str, runtime: &str, runs: &[Measured]) {
    let [i0, i1, i2] = spread(runs, |run| run.instructions);
    let [c0, c1, c2] = spread(runs, |run| run.cpu_s);
    let [p0, p1, p2] = spread(runs, |run| run.peak_bytes / 1024);
    let [r0, r1, r2] = spread(runs, |run| run.rss_bytes / 1024);
    let [w0, w1, w2] = spread(runs, |run| wall(&run.inner));
    let median = runs
        .iter()
        .find(|run| (wall(&run.inner) - w1).abs() < f64::EPSILON)
        .map_or("", |run| run.inner.as_str());
    println!(
        "{name:<14} {runtime:<17} instr {i0}/{i1}/{i2} cpu {c0:.3}/{c1:.3}/{c2:.3}s \
         peak {p0}/{p1}/{p2} KiB rss {r0}/{r1}/{r2} KiB wall {w0:.4}/{w1:.4}/{w2:.4}s | {median}"
    );
}

fn main() {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    if let [child_flag, runtime, name, address] = arguments.as_slice()
        && child_flag == CHILD
    {
        child(runtime, name, address.parse().expect("an address"));
        return;
    }
    let address = echo_server();
    let only: Vec<&str> = arguments.iter().map(String::as_str).collect();
    for (name, _) in SCENARIOS {
        if !only.is_empty() && !only.contains(&name) {
            continue;
        }
        let mut runs: Vec<Vec<Measured>> = vec![Vec::new(); RUNTIMES.len()];
        for _ in 0..REPETITIONS {
            for (index, runtime) in RUNTIMES.iter().enumerate() {
                runs[index].push(measure(runtime, name, address));
            }
        }
        for (index, runtime) in RUNTIMES.iter().enumerate() {
            report(name, runtime, &runs[index]);
        }
    }
}
