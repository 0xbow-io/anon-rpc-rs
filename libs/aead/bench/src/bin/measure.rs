use std::path::{Path, PathBuf};
use std::process::Command;

const DEFAULT_CASES: &[&str] = &[
    "ours:xchacha-seal-128",
    "rustcrypto:xchacha-seal-128",
    "ours:xchacha-open-128",
    "rustcrypto:xchacha-open-128",
    "ours:xchacha-reject-128",
    "rustcrypto:xchacha-reject-128",
    "ours:hchacha",
    "rustcrypto:hchacha",
    "ours:chacha20-128",
    "rustcrypto:chacha20-128",
    "ours:poly1305-128",
    "rustcrypto:poly1305-128",
    "ours:xchacha-seal-1024",
    "rustcrypto:xchacha-seal-1024",
    "ours:chacha-seal-16384",
    "rustcrypto:chacha-seal-16384",
    "ours:poly1305-1024",
    "rustcrypto:poly1305-1024",
    "ours:aes128gcm-key",
    "rustcrypto:aes128gcm-key",
    "ours:aes128gcm-seal-64",
    "rustcrypto:aes128gcm-seal-64",
    "ours:aes128gcm-seal-1024",
    "rustcrypto:aes128gcm-seal-1024",
    "ours:aes128gcm-open-16384",
    "rustcrypto:aes128gcm-open-16384",
    "ours:aes256gcm-seal-16384",
    "rustcrypto:aes256gcm-seal-16384",
    "ours:aes128ctr-509",
    "rustcrypto:aes128ctr-509",
    "ours:aes128ctr-16384",
    "rustcrypto:aes128ctr-16384",
    "ours:aes128ctr-stream-16",
    "rustcrypto:aes128ctr-stream-16",
    "ours:aes128ctr-stream-20",
    "rustcrypto:aes128ctr-stream-20",
    "ours:aes128ctr-stream-100",
    "rustcrypto:aes128ctr-stream-100",
    "ours:aes128ctr-stream-509",
    "rustcrypto:aes128ctr-stream-509",
];
const WORK_OCTETS: u64 = 400_000_000;
const MIN_ITERS: u64 = 2_000;
const MAX_ITERS: u64 = 1_000_000;
const DEFAULT_REPS: u32 = 3;
const MAX_REPS: u32 = 20;

fn default_iterations(op: &str) -> u64 {
    let len = op
        .rsplit('-')
        .next()
        .and_then(|len| len.parse::<u64>().ok())
        .unwrap_or(0);
    (WORK_OCTETS / (len + 256)).clamp(MIN_ITERS, MAX_ITERS)
}

#[derive(Clone, Copy, Debug)]
struct Counts {
    instructions: u64,
    cycles: u64,
    peak_bytes: u64,
    heap_allocations: u64,
    heap_bytes: u64,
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
    }
}

fn smallest(a: Counts, b: Counts) -> Counts {
    Counts {
        instructions: a.instructions.min(b.instructions),
        cycles: a.cycles.min(b.cycles),
        peak_bytes: a.peak_bytes.min(b.peak_bytes),
        heap_allocations: a.heap_allocations.min(b.heap_allocations),
        heap_bytes: a.heap_bytes.min(b.heap_bytes),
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
        "| {imp} | {op} | {} | {} | {} | {} | {} |",
        per(full.instructions, base.instructions),
        per(full.cycles, base.cycles),
        full.heap_allocations - base.heap_allocations,
        full.heap_bytes - base.heap_bytes,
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
    println!(
        "| impl | op | instructions/op | cycles/op | heap allocations (all ops) | heap bytes (all ops) | peak footprint bytes |"
    );
    println!("|---|---|---:|---:|---:|---:|---:|");
    for case in &cases {
        measure(&ops, case, iterations, reps);
    }
}
