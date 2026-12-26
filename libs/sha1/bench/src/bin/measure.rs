use std::path::{Path, PathBuf};
use std::process::Command;

const DEFAULT_CASES: &[&str] = &[
    "ours:digest-20",
    "rustcrypto:digest-20",
    "ours:digest-64",
    "rustcrypto:digest-64",
    "ours:digest-509",
    "rustcrypto:digest-509",
    "ours:digest-1048576",
    "rustcrypto:digest-1048576",
    "ours:cell",
    "rustcrypto:cell",
];
const WORK_OCTETS: u64 = 200_000_000;
const MIN_ITERS: u64 = 200;
const MAX_ITERS: u64 = 4_000_000;
const DEFAULT_REPS: u32 = 5;
const MAX_REPS: u32 = 20;
const CELL_BYTES: u64 = 509;

fn default_iterations(op: &str) -> u64 {
    let len = if op == "cell" {
        CELL_BYTES
    } else {
        op.rsplit('-')
            .next()
            .and_then(|len| len.parse::<u64>().ok())
            .unwrap_or(0)
    };
    (WORK_OCTETS / (len + 64)).clamp(MIN_ITERS, MAX_ITERS)
}

#[derive(Clone, Copy, Debug)]
struct Counts {
    instructions: u64,
    cycles: u64,
    peak_bytes: u64,
}

fn field(stderr: &str, suffix: &str) -> u64 {
    stderr
        .lines()
        .find_map(|line| line.trim().strip_suffix(suffix)?.trim().parse().ok())
        .unwrap_or_else(|| panic!("no {suffix} in: {stderr}"))
}

fn run(ops: &Path, imp: &str, op: &str, iterations: u64) -> Counts {
    let output = Command::new("/usr/bin/time")
        .arg("-l")
        .arg(ops)
        .args([imp, op, &iterations.to_string()])
        .output()
        .expect("/usr/bin/time runs");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{imp} {op} failed: {stderr}");
    Counts {
        instructions: field(&stderr, "instructions retired"),
        cycles: field(&stderr, "cycles elapsed"),
        peak_bytes: field(&stderr, "peak memory footprint"),
    }
}

fn smallest(a: Counts, b: Counts) -> Counts {
    Counts {
        instructions: a.instructions.min(b.instructions),
        cycles: a.cycles.min(b.cycles),
        peak_bytes: a.peak_bytes.min(b.peak_bytes),
    }
}

fn measure(ops: &Path, case: &str, iterations: Option<u64>, reps: u32) {
    let (imp, op) = case.split_once(':').expect("cases are IMPL:OP");
    let iterations = iterations.unwrap_or_else(|| default_iterations(op));
    let (mut base, mut full) = (None::<Counts>, None::<Counts>);
    for _ in 0..reps {
        let b = run(ops, imp, op, 0);
        let f = run(ops, imp, op, iterations);
        base = Some(base.map_or(b, |old| smallest(old, b)));
        full = Some(full.map_or(f, |old| smallest(old, f)));
    }
    let (base, full) = (base.expect("one repetition"), full.expect("one repetition"));
    let per = |full: u64, base: u64| full.saturating_sub(base) / iterations;
    println!(
        "| {imp} | {op} | {} | {} | {} |",
        per(full.instructions, base.instructions),
        per(full.cycles, base.cycles),
        full.peak_bytes,
    );
}

fn main() {
    let mut args = std::env::args().skip(1);
    let mut iterations = None;
    let mut reps = DEFAULT_REPS;
    let mut cases = Vec::new();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--iters" => {
                iterations = Some(args.next().and_then(|v| v.parse().ok()).expect("--iters N"));
            }
            "--reps" => reps = args.next().and_then(|v| v.parse().ok()).expect("--reps R"),
            _ => cases.push(arg),
        }
    }
    assert!(
        (1..=MAX_REPS).contains(&reps),
        "--reps is 1 through {MAX_REPS}"
    );
    if cases.is_empty() {
        cases = DEFAULT_CASES
            .iter()
            .map(|case| (*case).to_owned())
            .collect();
    }
    let ops: PathBuf = std::env::current_exe()
        .expect("the current executable")
        .with_file_name("ops");
    println!("| impl | op | instructions/op | cycles/op | peak footprint bytes |");
    println!("|---|---|---:|---:|---:|");
    for case in &cases {
        measure(&ops, case, iterations, reps);
    }
}
