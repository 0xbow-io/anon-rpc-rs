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
pub(crate) const IDLE: Duration = Duration::from_secs(3);
const REPETITIONS: usize = 5;

#[derive(Clone, Copy, Debug)]
pub(crate) enum Scenario {
    Latency { connections: u32, round_trips: u32 },
    Throughput { connections: u32, bytes: u64 },
    Timers,
    Idle,
}

const SCENARIOS: [(&str, Scenario); 6] = [
    (
        "latency-1",
        Scenario::Latency {
            connections: 1,
            round_trips: 20_000,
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
    ("timers", Scenario::Timers),
    ("idle", Scenario::Idle),
];

const RUNTIMES: [&str; 3] = ["poll-loop", "poll-loop-caller", "tokio"];

pub(crate) fn echo_server() -> SocketAddr {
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

fn child(runtime: &str, name: &str) {
    let scenario = SCENARIOS
        .iter()
        .find(|(known, _)| *known == name)
        .map_or_else(|| panic!("no scenario {name}"), |(_, scenario)| *scenario);
    let report = match runtime {
        "poll-loop" => ours::run(scenario, false),
        "poll-loop-caller" => ours::run(scenario, true),
        "tokio" => theirs::run(scenario),
        _ => panic!("no runtime {runtime}"),
    };
    println!("{report}");
}

#[derive(Debug, Default, Clone)]
struct Measured {
    inner: String,
    user_s: f64,
    sys_s: f64,
    instructions: u64,
    peak_bytes: u64,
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

fn measure(runtime: &str, name: &str) -> Measured {
    let output = Command::new("/usr/bin/time")
        .arg("-l")
        .arg(std::env::current_exe().expect("this program"))
        .args([runtime, name])
        .output()
        .expect("/usr/bin/time runs");
    let report = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{runtime} {name}: {report}");
    Measured {
        inner: String::from_utf8_lossy(&output.stdout).trim().to_owned(),
        user_s: seconds(&report, "user"),
        sys_s: seconds(&report, "sys"),
        instructions: field(&report, "instructions retired"),
        peak_bytes: field(&report, "peak memory footprint"),
    }
}

fn wall(inner: &str) -> f64 {
    inner
        .split_whitespace()
        .next()
        .and_then(|first| first.parse().ok())
        .unwrap_or(f64::MAX)
}

fn main() {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    if let [runtime, name] = arguments.as_slice() {
        child(runtime, name);
        return;
    }
    let only: Option<&str> = arguments.first().map(String::as_str);
    for (name, _) in SCENARIOS {
        if only.is_some_and(|only| only != name) {
            continue;
        }
        for runtime in RUNTIMES {
            let mut runs: Vec<Measured> =
                (0..REPETITIONS).map(|_| measure(runtime, name)).collect();
            runs.sort_by(|a, b| wall(&a.inner).total_cmp(&wall(&b.inner)));
            let median = &runs[REPETITIONS / 2];
            println!(
                "{name:<14} {runtime:<17} cpu {:>7.3}s (user {:.3} sys {:.3}) instr {:>14} peak {:>6} KiB | {}",
                median.user_s + median.sys_s,
                median.user_s,
                median.sys_s,
                median.instructions,
                median.peak_bytes / 1024,
                median.inner,
            );
        }
    }
}
