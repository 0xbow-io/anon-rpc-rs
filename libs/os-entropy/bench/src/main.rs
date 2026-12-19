use std::hint::black_box;
use std::process::Command;

const LENGTHS: [usize; 5] = [32, 128, 256, 257, 4096];
const SOURCES: [&str; 2] = ["ours", "getrandom"];
const FILLS: u64 = 200_000;
const REPETITIONS: u32 = 5;

#[derive(Clone, Copy, Debug)]
struct Counts {
    instructions: u64,
    cycles: u64,
    peak: u64,
}

fn fill(source: &str, length: usize, fills: u64) {
    let mut buffer = vec![0_u8; length];
    match source {
        "ours" => {
            for _ in 0..fills {
                os_entropy::fill_entropy(black_box(&mut buffer)).expect("the system's entropy");
            }
        }
        "getrandom" => {
            for _ in 0..fills {
                #[expect(clippy::disallowed_methods, reason = "the bench times the incumbent")]
                getrandom::fill(black_box(&mut buffer)).expect("the system's entropy");
            }
        }
        _ => panic!("no source {source}"),
    }
    black_box(&buffer);
}

fn field(report: &str, name: &str) -> u64 {
    report
        .lines()
        .find_map(|line| line.trim().strip_suffix(name)?.trim().parse().ok())
        .unwrap_or_else(|| panic!("no {name} in: {report}"))
}

fn run(source: &str, length: usize, fills: u64) -> Counts {
    let output = Command::new("/usr/bin/time")
        .arg("-l")
        .arg(std::env::current_exe().expect("this program's path"))
        .args([source, &length.to_string(), &fills.to_string()])
        .output()
        .expect("/usr/bin/time runs");
    let report = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "{source} {length} failed: {report}"
    );
    Counts {
        instructions: field(&report, "instructions retired"),
        cycles: field(&report, "cycles elapsed"),
        peak: field(&report, "peak memory footprint"),
    }
}

fn smallest(source: &str, length: usize, fills: u64) -> Counts {
    (0..REPETITIONS)
        .map(|_| run(source, length, fills))
        .reduce(|a, b| Counts {
            instructions: a.instructions.min(b.instructions),
            cycles: a.cycles.min(b.cycles),
            peak: a.peak.min(b.peak),
        })
        .expect("one repetition")
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if let [source, length, fills] = args.as_slice() {
        let length = length.parse().expect("a length");
        fill(source, length, fills.parse().expect("a count"));
        return;
    }
    println!("| source | octets | instructions/fill | cycles/fill | peak octets |");
    println!("|---|---:|---:|---:|---:|");
    for length in LENGTHS {
        for source in SOURCES {
            let (none, all) = (smallest(source, length, 0), smallest(source, length, FILLS));
            println!(
                "| {source} | {length} | {} | {} | {} |",
                all.instructions.saturating_sub(none.instructions) / FILLS,
                all.cycles.saturating_sub(none.cycles) / FILLS,
                all.peak
            );
        }
    }
}
