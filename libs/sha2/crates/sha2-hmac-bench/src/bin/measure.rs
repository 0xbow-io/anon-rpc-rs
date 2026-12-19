use std::process::Command;

const DEFAULT_CASES: &[&str] = &[
    "ours:compress256",
    "sha2:compress256",
    "ours:compress512",
    "sha2:compress512",
    "ours:sha256-32",
    "sha2:sha256-32",
    "ring:sha256-32",
    "ours:sha256-64",
    "sha2:sha256-64",
    "ring:sha256-64",
    "ours:sha256-1024",
    "sha2:sha256-1024",
    "ring:sha256-1024",
    "ours:sha256-16384",
    "sha2:sha256-16384",
    "ring:sha256-16384",
    "ours:sha512-64",
    "sha2:sha512-64",
    "ring:sha512-64",
    "ours:sha512-16384",
    "sha2:sha512-16384",
    "ring:sha512-16384",
    "ours:hmac256-64",
    "sha2:hmac256-64",
    "ring:hmac256-64",
    "ours:hmac512-64",
    "sha2:hmac512-64",
    "ring:hmac512-64",
    "ours:hkdf256-32",
    "sha2:hkdf256-32",
    "ring:hkdf256-32",
    "ours:mgf1-256-128",
];

struct Counts {
    instructions: u64,
    cycles: u64,
    heap: u64,
    wall: Option<u64>,
}

fn field(stderr: &str, suffix: &str) -> u64 {
    stderr
        .lines()
        .find_map(|l| l.trim().strip_suffix(suffix)?.trim().parse().ok())
        .unwrap_or_else(|| panic!("no '{suffix}' in: {stderr}"))
}

fn run(ops: &std::path::Path, imp: &str, op: &str, iters: usize) -> Counts {
    let output = Command::new("/usr/bin/time")
        .arg("-l")
        .arg(ops)
        .args([imp, op, &iters.to_string()])
        .output()
        .expect("/usr/bin/time runs");
    assert!(
        output.status.success(),
        "{imp} {op} failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    let stdout = String::from_utf8_lossy(&output.stdout);
    let line = |key: &str| {
        stdout
            .lines()
            .find_map(|l| l.strip_prefix(key)?.trim().parse::<u64>().ok())
    };
    Counts {
        instructions: field(&stderr, "instructions retired"),
        cycles: field(&stderr, "cycles elapsed"),
        heap: line("heap_peak_bytes ").expect("heap peak"),
        wall: line("wall_ns_per_op "),
    }
}

fn main() {
    let mut args = std::env::args().skip(1);
    let mut iters = 20_000usize;
    let mut reps = 5usize;
    let mut cases = Vec::new();
    while let Some(a) = args.next() {
        match a.as_str() {
            "--iters" => iters = args.next().and_then(|v| v.parse().ok()).expect("--iters N"),
            "--reps" => reps = args.next().and_then(|v| v.parse().ok()).expect("--reps R"),
            _ => cases.push(a),
        }
    }
    if cases.is_empty() {
        cases = DEFAULT_CASES.iter().map(|s| (*s).to_owned()).collect();
    }
    let ops = std::env::current_exe()
        .expect("current exe")
        .with_file_name("sha2-ops");
    let per = |full: u64, base: u64| full.saturating_sub(base) / iters as u64;
    println!(
        "| impl | op | instructions/op | cycles/op | heap peak bytes | wall ns/op (under load) |"
    );
    println!("|---|---|---:|---:|---:|---:|");
    for case in &cases {
        let (imp, op) = case.split_once(':').expect("cases are IMPL:OP");
        let (mut insns, mut cycles, mut heap, mut wall) = (u64::MAX, u64::MAX, 0, u64::MAX);
        for _ in 0..reps {
            let base = run(&ops, imp, op, 0);
            let full = run(&ops, imp, op, iters);
            insns = insns.min(per(full.instructions, base.instructions));
            cycles = cycles.min(per(full.cycles, base.cycles));
            heap = heap.max(full.heap);
            wall = wall.min(full.wall.unwrap_or(u64::MAX));
        }
        println!("| {imp} | {op} | {insns} | {cycles} | {heap} | {wall} |");
    }
}
