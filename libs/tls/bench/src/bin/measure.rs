use std::path::Path;
use std::process::Command;

const DEFAULT_CASES: &[&str] = &[
    "ours:handshake-secp384r1mlkem1024",
    "floor:handshake-secp384r1mlkem1024",
    "rustls:handshake-secp384r1mlkem1024",
    "ours:handshake-x25519mlkem768",
    "floor:handshake-x25519mlkem768",
    "rustls:handshake-x25519mlkem768",
    "ours:handshake-secp384r1",
    "floor:handshake-secp384r1",
    "rustls:handshake-secp384r1",
    "rustls-ring:handshake-secp384r1",
    "ours:handshake-secp256r1",
    "floor:handshake-secp256r1",
    "rustls:handshake-secp256r1",
    "rustls-ring:handshake-secp256r1",
    "ours:handshake-x25519",
    "floor:handshake-x25519",
    "rustls:handshake-x25519",
    "rustls-ring:handshake-x25519",
    "ours:send-aes128gcm",
    "floor:send-aes128gcm",
    "rustls:send-aes128gcm",
    "rustls-ring:send-aes128gcm",
    "ours:send-chacha20poly1305",
    "floor:send-chacha20poly1305",
    "rustls:send-chacha20poly1305",
    "rustls-ring:send-chacha20poly1305",
    "ours:recv-aes128gcm",
    "floor:recv-aes128gcm",
    "rustls:recv-aes128gcm",
    "rustls-ring:recv-aes128gcm",
    "ours:recv-chacha20poly1305",
    "floor:recv-chacha20poly1305",
    "rustls:recv-chacha20poly1305",
    "rustls-ring:recv-chacha20poly1305",
];
const COMPONENT_CASES: &[&str] = &[
    "ours:schedule-sha256",
    "floor:schedule-sha256",
    "ours:schedule-sha384",
    "floor:schedule-sha384",
    "ours:seal-aes128gcm",
    "floor:seal-aes128gcm",
    "ours:seal-chacha20poly1305",
    "floor:seal-chacha20poly1305",
    "ours:open-aes128gcm",
    "floor:open-aes128gcm",
    "ours:open-chacha20poly1305",
    "floor:open-chacha20poly1305",
    "ours:codec-hello",
    "ours:codec-flight",
];
const HANDSHAKE_ITERS: u64 = 1_000;
const RECORD_ITERS: u64 = 50_000;
const COMPONENT_ITERS: u64 = 20_000;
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
    let iterations = iterations.unwrap_or(if op.starts_with("handshake") {
        HANDSHAKE_ITERS
    } else if op.starts_with("schedule") || op.starts_with("codec") {
        COMPONENT_ITERS
    } else {
        RECORD_ITERS
    });
    let (mut base, mut full) = (None::<Counts>, None::<Counts>);
    for _ in 0..reps {
        let b = run(ops, imp, op, 0);
        let f = run(ops, imp, op, iterations);
        base = Some(base.map_or(b, |old| smallest(old, b)));
        full = Some(full.map_or(f, |old| smallest(old, f)));
    }
    let (base, full) = (base.expect("one repetition"), full.expect("one repetition"));
    let per = |full: u64, base: u64| full.saturating_sub(base) / iterations;
    let cycles = per(full.cycles, base.cycles);
    println!(
        "| {imp} | {op} | {} | {cycles} | {} | {} | {} | {} |",
        per(full.instructions, base.instructions),
        heap(full.heap_allocations, base.heap_allocations, iterations),
        heap(full.heap_bytes, base.heap_bytes, iterations),
        full.peak_bytes,
        full.wall_ns,
    );
}

fn heap(full: u64, base: u64, iterations: u64) -> i64 {
    let signed = |v: u64| i64::try_from(v).expect("a count fits in i64");
    (signed(full) - signed(base)) / signed(iterations)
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
            "--components" => cases.extend(COMPONENT_CASES.iter().map(|c| (*c).to_owned())),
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
    let ops = std::env::current_exe()
        .expect("the current executable")
        .with_file_name("ops");
    println!(
        "| client | op | instructions/op | cycles/op | heap allocations/op | heap bytes/op | peak footprint bytes | wall ns/op |"
    );
    println!("|---|---|---:|---:|---:|---:|---:|---:|");
    for case in &cases {
        measure(&ops, case, iterations, reps);
    }
}
