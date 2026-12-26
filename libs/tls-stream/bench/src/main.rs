#![expect(
    clippy::disallowed_methods,
    reason = "the benchmark reads the clock and the entropy device and runs its server on threads of its own"
)]

mod direct;
#[cfg(feature = "heap")]
mod heap;
mod ours;
mod raw;
mod scenario;
mod server;
mod theirs;

use std::net::SocketAddr;
use std::process::Command;

use scenario::{SCENARIOS, Scenario};

const REPETITIONS: usize = 5;
const CLIENTS: [&str; 5] = [
    "tls-stream",
    "libs-tls-direct",
    "libs-tls",
    "libs-tls-x25519",
    "tokio-rustls",
];

fn hex(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    bytes
        .iter()
        .flat_map(|byte| {
            [
                DIGITS[usize::from(byte >> 4)],
                DIGITS[usize::from(byte & 15)],
            ]
        })
        .map(char::from)
        .collect()
}

fn unhex(text: &str) -> Vec<u8> {
    (0..text.len())
        .step_by(2)
        .map(|at| u8::from_str_radix(&text[at..at + 2], 16).expect("hex"))
        .collect()
}

fn child(client: &str, name: &str, address: &str, root: &str) {
    let scenario: Scenario = SCENARIOS
        .iter()
        .find(|(known, _)| *known == name)
        .map_or_else(|| panic!("no scenario {name}"), |(_, scenario)| *scenario);
    let address: SocketAddr = address.parse().expect("an address");
    let root = unhex(root);
    let report = match client {
        "tls-stream" => ours::run(scenario, address, &root),
        "libs-tls-direct" => direct::run(scenario, address, &root),
        "libs-tls" => raw::run(scenario, address, &root, true),
        "libs-tls-x25519" => raw::run(scenario, address, &root, false),
        "tokio-rustls" => theirs::run(scenario, address, &root),
        _ => panic!("no client {client}"),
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
    resident_bytes: u64,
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

fn measure(client: &str, name: &str, address: SocketAddr, root: &str) -> Measured {
    let output = Command::new("/usr/bin/time")
        .arg("-l")
        .arg(std::env::current_exe().expect("this program"))
        .args([client, name, &address.to_string(), root])
        .output()
        .expect("/usr/bin/time runs");
    let report = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{client} {name}: {report}");
    Measured {
        inner: String::from_utf8_lossy(&output.stdout).trim().to_owned(),
        user_s: seconds(&report, "user"),
        sys_s: seconds(&report, "sys"),
        instructions: field(&report, "instructions retired"),
        peak_bytes: field(&report, "peak memory footprint"),
        resident_bytes: field(&report, "maximum resident set size"),
    }
}

fn wall(inner: &str) -> f64 {
    inner
        .split_whitespace()
        .next()
        .and_then(|first| first.parse().ok())
        .unwrap_or(f64::MAX)
}

fn context() {
    for (program, arguments) in [
        ("date", &[][..]),
        ("uptime", &[][..]),
        ("sysctl", &["-n", "machdep.cpu.brand_string"][..]),
    ] {
        let output = Command::new(program)
            .args(arguments)
            .output()
            .expect("runs");
        println!("{}", String::from_utf8_lossy(&output.stdout).trim());
    }
}

fn main() {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    if let [client, name, address, root] = arguments.as_slice() {
        child(client, name, address, root);
        return;
    }
    context();
    let chain = server::chain();
    let address = server::start(&chain);
    let root = hex(&chain.root);
    let only: Option<&str> = arguments.first().map(String::as_str);
    for (name, _) in SCENARIOS {
        if only.is_some_and(|only| only != name) || (only.is_none() && name == "heap-64") {
            continue;
        }
        for client in CLIENTS {
            let mut runs: Vec<Measured> = (0..REPETITIONS)
                .map(|_| measure(client, name, address, &root))
                .collect();
            runs.sort_by(|a, b| wall(&a.inner).total_cmp(&wall(&b.inner)));
            let median = &runs[REPETITIONS / 2];
            println!(
                "{name:<14} {client:<16} cpu {:>6.3}s (user {:.3} sys {:.3}) instr {:>13} peak {:>6} KiB rss {:>6} KiB | {}",
                median.user_s + median.sys_s,
                median.user_s,
                median.sys_s,
                median.instructions,
                median.peak_bytes / 1024,
                median.resident_bytes / 1024,
                median.inner,
            );
        }
    }
}
