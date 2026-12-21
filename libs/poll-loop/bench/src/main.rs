#![expect(
    clippy::disallowed_methods,
    reason = "the benchmark reads the clock and runs its echo peers on threads of their own"
)]

#[cfg(feature = "heap")]
mod heap;
mod ours;
mod theirs;
mod usage;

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
const DEFAULT_REPETITIONS: usize = 5;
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

#[cfg(target_os = "macos")]
pub(crate) fn thread_count() -> u64 {
    let output = Command::new("ps")
        .args(["-M", "-p", &std::process::id().to_string()])
        .output()
        .expect("ps runs");
    let lines = String::from_utf8_lossy(&output.stdout).lines().count();
    u64::try_from(lines.saturating_sub(1)).expect("few")
}

#[cfg(target_os = "linux")]
pub(crate) fn thread_count() -> u64 {
    let tasks = std::fs::read_dir("/proc/self/task").expect("the task directory");
    u64::try_from(tasks.count()).expect("few")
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
    #[cfg(feature = "heap")]
    let report = format!(
        "{report} | heap {} allocs, {} peak bytes",
        heap::allocations(),
        heap::heap_bytes().1
    );
    println!("{report}");
    println!("{}", usage::Usage::read().line());
}

#[derive(Debug, Default, Clone)]
struct Measured {
    inner: String,
    usage: usage::Usage,
    instructions: u64,
    cycles: u64,
    peak_bytes: u64,
}

#[cfg(target_os = "macos")]
fn field(report: &str, name: &str) -> u64 {
    report
        .lines()
        .find_map(|line| line.trim().strip_suffix(name)?.trim().parse().ok())
        .unwrap_or_else(|| panic!("no {name} in: {report}"))
}

fn measure(runtime: &str, name: &str, address: SocketAddr) -> Measured {
    let program = std::env::current_exe().expect("this program");
    let arguments = [CHILD, runtime, name, &address.to_string()];
    #[cfg(target_os = "macos")]
    let output = Command::new("/usr/bin/time")
        .arg("-l")
        .arg(program)
        .args(arguments)
        .output()
        .expect("/usr/bin/time runs");
    #[cfg(target_os = "linux")]
    let output = Command::new(program)
        .args(arguments)
        .output()
        .expect("the child runs");
    let report = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{runtime} {name}: {report}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    let mut lines = stdout.lines();
    let inner = lines.next().unwrap_or_default().trim().to_owned();
    let usage = usage::Usage::parse(lines.next().unwrap_or_default());
    #[cfg(target_os = "macos")]
    let (instructions, cycles, peak_bytes) = (
        field(&report, "instructions retired"),
        field(&report, "cycles elapsed"),
        field(&report, "peak memory footprint"),
    );
    #[cfg(target_os = "linux")]
    let (instructions, cycles, peak_bytes) = (0, 0, usage.max_rss_bytes);
    Measured {
        inner,
        usage,
        instructions,
        cycles,
        peak_bytes,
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
    let [y0, y1, y2] = spread(runs, |run| run.cycles);
    let [c0, c1, c2] = spread(runs, |run| run.usage.cpu_us());
    let [p0, p1, p2] = spread(runs, |run| run.peak_bytes / 1024);
    let [r0, r1, r2] = spread(runs, |run| run.usage.max_rss_bytes / 1024);
    let [v0, v1, v2] = spread(runs, |run| run.usage.voluntary);
    let [n0, n1, n2] = spread(runs, |run| run.usage.involuntary);
    let [w0, w1, w2] = spread(runs, |run| wall(&run.inner));
    let median = runs
        .iter()
        .find(|run| (wall(&run.inner) - w1).abs() < f64::EPSILON)
        .map_or("", |run| run.inner.as_str());
    println!(
        "{name:<14} {runtime:<17} instr {i0}/{i1}/{i2} cycles {y0}/{y1}/{y2} cpu {c0}/{c1}/{c2}us \
         peak {p0}/{p1}/{p2} KiB rss {r0}/{r1}/{r2} KiB vcsw {v0}/{v1}/{v2} ivcsw {n0}/{n1}/{n2} \
         wall {w0:.4}/{w1:.4}/{w2:.4}s | {median}"
    );
}

fn repetitions() -> usize {
    std::env::var("BENCH_REPEATS")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(DEFAULT_REPETITIONS)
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
    let runtimes: Vec<String> = std::env::var("BENCH_RUNTIMES").map_or_else(
        |_| RUNTIMES.iter().map(|&runtime| runtime.to_owned()).collect(),
        |listed| listed.split(',').map(str::to_owned).collect(),
    );
    for (name, _) in SCENARIOS {
        if !only.is_empty() && !only.contains(&name) {
            continue;
        }
        let mut runs: Vec<Vec<Measured>> = vec![Vec::new(); runtimes.len()];
        for _ in 0..repetitions() {
            for (index, runtime) in runtimes.iter().enumerate() {
                runs[index].push(measure(runtime, name, address));
            }
        }
        for (index, runtime) in runtimes.iter().enumerate() {
            report(name, runtime, &runs[index]);
        }
    }
}
