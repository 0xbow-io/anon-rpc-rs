#![expect(
    clippy::disallowed_methods,
    reason = "the benchmark reads the clock and runs its server on threads of its own"
)]

mod counting;
mod ours;
mod scenario;
mod server;
mod theirs;

use std::process::Command;

use scenario::{SCENARIOS, Scenario};

const REPETITIONS: usize = 5;
const CLIENTS: [&str; 4] = ["anon-rpc", "hyper", "hyper-resume", "hyper-mt"];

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

fn child(client: &str, name: &str, port: &str, root: &str, timed: &str) {
    let scenario = scenario::find(name);
    let port: u16 = port.parse().expect("a port");
    let root = unhex(root);
    let timed = timed == "timed";
    let report = match client {
        "anon-rpc" => ours::run(scenario, port, &root, timed),
        "hyper" | "hyper-resume" | "hyper-mt" => {
            let setup = theirs::Setup {
                resume: client == "hyper-resume",
                multi_thread: client == "hyper-mt",
            };
            theirs::run(scenario, port, &root, &setup, timed)
        }
        _ => panic!("no client {client}"),
    };
    println!("{report}");
}

#[derive(Debug, Default, Clone)]
struct Measured {
    inner: String,
    cpu_s: f64,
    instructions: u64,
    peak_bytes: u64,
    resident_bytes: u64,
    voluntary: u64,
    involuntary: u64,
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

fn measure(
    client: &str,
    name: &str,
    port: u16,
    root: &str,
    timed: bool,
) -> Result<Measured, String> {
    let output = Command::new("/usr/bin/time")
        .arg("-l")
        .arg(std::env::current_exe().expect("this program"))
        .args([
            "child",
            client,
            name,
            &port.to_string(),
            root,
            if timed { "timed" } else { "setup" },
        ])
        .output()
        .expect("/usr/bin/time runs");
    let report = String::from_utf8_lossy(&output.stderr);
    if !output.status.success() {
        let failure = report
            .lines()
            .find(|line| line.contains("panicked") || line.starts_with("a response"))
            .map_or_else(
                || report.lines().next().unwrap_or_default(),
                |_| {
                    report
                        .lines()
                        .skip_while(|line| !line.contains("panicked"))
                        .nth(1)
                        .unwrap_or_default()
                },
            );
        return Err(failure.to_owned());
    }
    Ok(Measured {
        inner: String::from_utf8_lossy(&output.stdout).trim().to_owned(),
        cpu_s: seconds(&report, "user") + seconds(&report, "sys"),
        instructions: field(&report, "instructions retired"),
        peak_bytes: field(&report, "peak memory footprint"),
        resident_bytes: field(&report, "maximum resident set size"),
        voluntary: field(&report, " voluntary context switches"),
        involuntary: field(&report, "involuntary context switches"),
    })
}

fn word_after(inner: &str, name: &str) -> u64 {
    let words: Vec<&str> = inner.split_whitespace().collect();
    words
        .iter()
        .position(|word| *word == name)
        .and_then(|at| words.get(at + 1))
        .and_then(|word| {
            word.trim_end_matches(|c: char| c.is_alphabetic() || c == '/')
                .parse()
                .ok()
        })
        .unwrap_or(0)
}

fn median(mut runs: Vec<Measured>, key: impl Fn(&Measured) -> u64) -> Measured {
    runs.sort_by_key(|run| key(run));
    runs[runs.len() / 2].clone()
}

fn context(label: &str) {
    println!("-- {label}");
    for program in ["date", "uptime"] {
        let output = Command::new(program).output().expect("runs");
        println!("   {}", String::from_utf8_lossy(&output.stdout).trim());
    }
}

fn machine() {
    for key in ["machdep.cpu.brand_string", "hw.ncpu", "hw.memsize"] {
        let output = Command::new("sysctl")
            .args(["-n", key])
            .output()
            .expect("runs");
        println!("{key}: {}", String::from_utf8_lossy(&output.stdout).trim());
    }
}

fn float_after(inner: &str, name: &str) -> f64 {
    let words: Vec<&str> = inner.split_whitespace().collect();
    words
        .iter()
        .position(|word| *word == name)
        .and_then(|at| words.get(at + 1))
        .and_then(|word| {
            word.trim_end_matches(|c: char| c.is_alphabetic() || c == '/')
                .parse()
                .ok()
        })
        .unwrap_or(0.0)
}

fn spread(mut values: Vec<f64>) -> String {
    values.sort_by(f64::total_cmp);
    let last = values.len() - 1;
    format!(
        "{:.1}/{:.1}/{:.1}",
        values[0],
        values[values.len() / 2],
        values[last]
    )
}

fn setup_switches(setup: &Measured, count: fn(&Measured) -> u64) -> u64 {
    count(setup)
}

fn per_thousand(count: u64, requests: f64) -> f64 {
    f64::from(u32::try_from(count).unwrap_or(u32::MAX)) * 1000.0 / requests
}

fn report(
    scenario: Scenario,
    client: &str,
    timed: Vec<Result<Measured, String>>,
    setup: Vec<Result<Measured, String>>,
) {
    let failed = timed
        .iter()
        .chain(&setup)
        .find_map(|run| run.as_ref().err());
    if let Some(failure) = failed {
        println!("{:<10} {client:<13} FAILED: {failure}", scenario.name);
        return;
    }
    let timed: Vec<Measured> = timed.into_iter().flatten().collect();
    let setup: Vec<Measured> = setup.into_iter().flatten().collect();
    let requests = f64::from(scenario.requests);
    let setup = median(setup, |run| run.instructions);
    let per_request = |run: &Measured| {
        let extra = run.instructions.saturating_sub(setup.instructions);
        f64::from(u32::try_from(extra / u64::from(scenario.requests)).unwrap_or(u32::MAX))
    };
    let instructions = spread(timed.iter().map(per_request).collect());
    let cpu_us = spread(
        timed
            .iter()
            .map(|run| (run.cpu_s - setup.cpu_s).max(0.0) * 1e6 / requests)
            .collect(),
    );
    let allocations = spread(
        timed
            .iter()
            .map(|run| float_after(&run.inner, "allocs/req"))
            .collect(),
    );
    let rps = spread(
        timed
            .iter()
            .map(|run| float_after(&run.inner, "rps"))
            .collect(),
    );
    let kib = |bytes: u64| f64::from(u32::try_from(bytes / 1024).unwrap_or(u32::MAX));
    let peak = spread(timed.iter().map(|run| kib(run.peak_bytes)).collect());
    let resident = spread(timed.iter().map(|run| kib(run.resident_bytes)).collect());
    let switches = |count: fn(&Measured) -> u64| {
        let base = setup_switches(&setup, count);
        spread(
            timed
                .iter()
                .map(|run| per_thousand(count(run).saturating_sub(base), requests))
                .collect(),
        )
    };
    let voluntary = switches(|run| run.voluntary);
    let involuntary = switches(|run| run.involuntary);
    let timed = median(timed, |run| word_after(&run.inner, "rps"));
    println!(
        "{:<10} {client:<13} {}\n    instr/req {instructions} | allocs/req {allocations} | cpu/req us {cpu_us} | rps {rps} | rss KiB {resident} | peak KiB {peak}\n    switches/1k req voluntary {voluntary} involuntary {involuntary}",
        scenario.name, timed.inner,
    );
}

fn rows(scenario: Scenario, clients: &[&str], ports: [u16; 2], root: &str) {
    let mut timed: Vec<Vec<Result<Measured, String>>> =
        clients.iter().map(|_| Vec::new()).collect();
    let mut setup: Vec<Vec<Result<Measured, String>>> =
        clients.iter().map(|_| Vec::new()).collect();
    for _ in 0..REPETITIONS {
        for (at, client) in clients.iter().enumerate() {
            let port = if *client == "hyper-resume" {
                ports[1]
            } else {
                ports[0]
            };
            timed[at].push(measure(client, scenario.name, port, root, true));
            setup[at].push(measure(client, scenario.name, port, root, false));
        }
    }
    for ((client, timed), setup) in clients.iter().zip(timed).zip(setup) {
        report(scenario, client, timed, setup);
    }
}

fn main() {
    let arguments: Vec<String> = std::env::args()
        .skip(1)
        .filter(|argument| !argument.starts_with("--"))
        .collect();
    if let [mode, client, name, port, root, timed] = arguments.as_slice()
        && mode == "child"
    {
        child(client, name, port, root, timed);
        return;
    }
    machine();
    let chain = server::chain();
    let plain = server::start(&chain, false);
    let tickets = server::start(&chain, true);
    let root = hex(&chain.root);
    if arguments.first().is_some_and(|first| first == "serve") {
        println!("{plain} {tickets} {root}");
        std::thread::park();
        return;
    }
    let only_scenario = arguments.first().map(String::as_str);
    let only_client = arguments.get(1).map(String::as_str);
    for scenario in SCENARIOS {
        if only_scenario.is_some_and(|only| only != scenario.name && only != "all") {
            continue;
        }
        context(scenario.name);
        let clients: Vec<&str> = CLIENTS
            .into_iter()
            .filter(|client| {
                only_client.is_none_or(|only| only.split(',').any(|one| one == *client))
            })
            .collect();
        rows(scenario, &clients, [plain, tickets], &root);
        context("after");
    }
}
