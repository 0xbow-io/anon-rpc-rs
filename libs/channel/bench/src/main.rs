mod counting;
mod footprint;
mod runs;

use std::process::Command;

const OPERATIONS: u64 = 1_000_000;
const REPETITIONS: usize = 5;
const CHILD: &str = "--child";

const FOOTPRINT: &str = "mpsc-memory";
const SCENARIOS: [&str; 4] = ["mpsc-same", "mpsc-cross", "oneshot-same", "oneshot-cross"];
const CHANNELS: [&str; 3] = ["channel", "tokio", "futures"];

struct Measured {
    instructions: u64,
    allocations: u64,
    bytes: u64,
    peak_bytes: u64,
}

fn field(report: &str, name: &str) -> u64 {
    report
        .lines()
        .find_map(|line| line.trim().strip_suffix(name)?.trim().parse().ok())
        .unwrap_or_else(|| panic!("no {name} in: {report}"))
}

fn word(report: &str, name: &str) -> u64 {
    report
        .split_whitespace()
        .skip_while(|word| *word != name)
        .nth(1)
        .and_then(|value| value.parse().ok())
        .unwrap_or_else(|| panic!("no {name} in: {report}"))
}

fn measure(channel: &str, scenario: &str, operations: u64) -> Measured {
    let output = Command::new("/usr/bin/time")
        .arg("-l")
        .arg(std::env::current_exe().expect("this program"))
        .args([CHILD, channel, scenario, &operations.to_string()])
        .output()
        .expect("/usr/bin/time runs");
    let report = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{channel} {scenario}: {report}");
    let inner = String::from_utf8_lossy(&output.stdout);
    Measured {
        instructions: field(&report, "instructions retired"),
        allocations: word(&inner, "allocations"),
        bytes: word(&inner, "bytes"),
        peak_bytes: field(&report, "peak memory footprint"),
    }
}

fn spread(mut values: Vec<f64>) -> [f64; 3] {
    values.sort_by(f64::total_cmp);
    [
        values[0],
        values[values.len() / 2],
        values[values.len() - 1],
    ]
}

fn per_operation(
    runs: &[Measured],
    idle: &[Measured],
    value: impl Fn(&Measured) -> u64,
) -> [f64; 3] {
    let mut idle: Vec<u64> = idle.iter().map(&value).collect();
    idle.sort_unstable();
    let base = idle[idle.len() / 2];
    #[expect(clippy::cast_precision_loss, reason = "counts far below 2^52")]
    spread(
        runs.iter()
            .map(|run| value(run).saturating_sub(base) as f64 / OPERATIONS as f64)
            .collect(),
    )
}

fn main() {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    if let [flag, channel, scenario, operations] = arguments.as_slice()
        && flag == CHILD
    {
        runs::child(channel, scenario, operations.parse().expect("a count"));
        return;
    }
    let only: Vec<&str> = arguments.iter().map(String::as_str).collect();
    if only.is_empty() || only.contains(&FOOTPRINT) {
        footprint::report();
    }
    for scenario in SCENARIOS {
        if !only.is_empty() && !only.contains(&scenario) {
            continue;
        }
        let mut runs: Vec<(Vec<Measured>, Vec<Measured>)> =
            CHANNELS.iter().map(|_| (Vec::new(), Vec::new())).collect();
        for _ in 0..REPETITIONS {
            for (index, channel) in CHANNELS.iter().enumerate() {
                runs[index].0.push(measure(channel, scenario, OPERATIONS));
                runs[index].1.push(measure(channel, scenario, 0));
            }
        }
        for (index, channel) in CHANNELS.iter().enumerate() {
            let (timed, idle) = &runs[index];
            let [i0, i1, i2] = per_operation(timed, idle, |run| run.instructions);
            let [a0, a1, a2] = per_operation(timed, idle, |run| run.allocations);
            let [b0, b1, b2] = per_operation(timed, idle, |run| run.bytes);
            let [p0, p1, p2] = spread(
                timed
                    .iter()
                    .map(|run| f64::from(u32::try_from(run.peak_bytes / 1024).expect("small")))
                    .collect(),
            );
            println!(
                "{scenario:<14} {channel:<8} instr/op {i0:.1}/{i1:.1}/{i2:.1} allocs/op \
                 {a0:.3}/{a1:.3}/{a2:.3} bytes/op {b0:.1}/{b1:.1}/{b2:.1} peak {p0}/{p1}/{p2} KiB"
            );
        }
    }
}
