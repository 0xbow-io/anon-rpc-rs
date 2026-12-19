use std::path::{Path, PathBuf};
use std::process::Command;

const DEFAULT_CASES: &[&str] = &[
    "ours:verify-44",
    "rustcrypto:verify-44",
    "libcrux:verify-44",
    "fips204:verify-44",
    "ours:verify-65",
    "rustcrypto:verify-65",
    "libcrux:verify-65",
    "fips204:verify-65",
    "ours:verify-87",
    "ours:decode-44",
    "ours:decode-65",
    "ours:decode-87",
    "rustcrypto:verify-87",
    "libcrux:verify-87",
    "fips204:verify-87",
];
const DEFAULT_ITERATIONS: u64 = 20_000;
const DEFAULT_REPS: u32 = 3;
const MAX_REPS: u32 = 20;

#[derive(Clone, Copy, Debug)]
struct Counts {
    instructions: u64,
    cycles: u64,
    peak_bytes: u64,
    heap_allocations: u64,
    heap_bytes: u64,
    wall_ns: u64,
}

fn field(stderr: &str, suffix: &str) -> u64 {
    stderr
        .lines()
        .find_map(|line| line.trim().strip_suffix(suffix)?.trim().parse().ok())
        .unwrap_or_else(|| panic!("no {suffix} in: {stderr}"))
}

fn stdout_field(stdout: &str, prefix: &str) -> u64 {
    stdout
        .lines()
        .find_map(|line| line.strip_prefix(prefix)?.trim().parse().ok())
        .unwrap_or_else(|| panic!("no {prefix} in: {stdout}"))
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
    let stdout = String::from_utf8_lossy(&output.stdout);
    Counts {
        instructions: field(&stderr, "instructions retired"),
        cycles: field(&stderr, "cycles elapsed"),
        peak_bytes: field(&stderr, "peak memory footprint"),
        heap_allocations: stdout_field(&stdout, "heap_allocations "),
        heap_bytes: stdout_field(&stdout, "heap_bytes "),
        wall_ns: stdout_field(&stdout, "wall_ns_per_op "),
    }
}

fn stack(ops: &Path, imp: &str, op: &str) -> u64 {
    let output = Command::new(ops)
        .args(["stack", imp, op])
        .output()
        .expect("ops runs");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(output.status.success(), "{imp} {op} stack failed: {stdout}");
    stdout_field(&stdout, "stack_bytes ")
}

fn smallest(a: Counts, b: Counts) -> Counts {
    Counts {
        instructions: a.instructions.min(b.instructions),
        cycles: a.cycles.min(b.cycles),
        peak_bytes: a.peak_bytes.min(b.peak_bytes),
        heap_allocations: a.heap_allocations.min(b.heap_allocations),
        heap_bytes: a.heap_bytes.min(b.heap_bytes),
        wall_ns: a.wall_ns.min(b.wall_ns),
    }
}

fn measure(ops: &Path, case: &str, iterations: Option<u64>, reps: u32) {
    let (imp, op) = case.split_once(':').expect("cases are IMPL:OP");
    let iterations = iterations.unwrap_or(DEFAULT_ITERATIONS);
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
        "| {imp} | {op} | {} | {} | {} | {} | {} | {} | {} |",
        per(full.instructions, base.instructions),
        per(full.cycles, base.cycles),
        full.wall_ns,
        full.heap_allocations - base.heap_allocations,
        full.heap_bytes - base.heap_bytes,
        full.peak_bytes,
        stack(ops, imp, op),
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
    println!(
        "| impl | op | instructions/op | cycles/op | wall ns/op | heap allocations (all ops) | heap bytes (all ops) | peak footprint bytes | stack bytes |"
    );
    println!("|---|---|---:|---:|---:|---:|---:|---:|---:|");
    for case in &cases {
        measure(&ops, case, iterations, reps);
    }
}
