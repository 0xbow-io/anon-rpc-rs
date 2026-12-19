use std::path::PathBuf;
use std::process::Command;

const DEFAULT_CASES: &[&str] = &[
    "ours:field-mul",
    "p384:field-mul",
    "fiat:field-mul",
    "ours:field-square",
    "p384:field-square",
    "fiat:field-square",
    "ours:field-invert",
    "p384:field-invert",
    "ours:mul-fixed",
    "p384:mul-fixed",
    "ours:ecdh",
    "p384:ecdh",
    "ours:exp",
    "p384:exp",
    "ours:exp-generator",
    "p384:exp-generator",
    "ours:exp-batch-1",
    "p384:exp-batch-1",
    "ours:exp-batch-16",
    "p384:exp-batch-16",
    "ours:exp-batch-64",
    "p384:exp-batch-64",
    "ours:p256-field-mul",
    "ours:p256-field-invert",
    "ours:p256-scalar-mul",
    "theirs:p256-scalar-mul",
    "ours:p256-scalar-invert",
    "theirs:p256-scalar-invert",
    "ours:p256-mul-fixed",
    "theirs:p256-mul-fixed",
    "ours:p256-ecdh",
    "theirs:p256-ecdh",
    "ours:p256-sec1-decode",
    "theirs:p256-sec1-decode",
    "ours:p256-sign",
    "ours:p256-sign-unhardened",
    "theirs:p256-sign-unhardened",
    "ours:p256-verify",
    "theirs:p256-verify",
    "ours:p256-der-decode",
    "theirs:p256-der-decode",
    "ours:p256-der-encode",
    "theirs:p256-der-encode",
    "ours:p256-nonce",
    "ours:k256-field-mul",
    "ours:k256-field-invert",
    "ours:k256-scalar-mul",
    "theirs:k256-scalar-mul",
    "ours:k256-scalar-invert",
    "theirs:k256-scalar-invert",
    "ours:k256-mul-fixed",
    "theirs:k256-mul-fixed",
    "ours:k256-mul",
    "theirs:k256-mul",
    "ours:k256-sec1-decompress",
    "theirs:k256-sec1-decompress",
    "ours:k256-sign",
    "ours:k256-sign-unhardened",
    "theirs:k256-sign-unhardened",
    "ours:k256-verify",
    "theirs:k256-verify",
    "ours:k256-recover",
    "theirs:k256-recover",
    "ours:p384-verify",
    "theirs:p384-verify",
];
const FIELD_ITERS: u64 = 1_000_000;
const GROUP_ITERS: u64 = 2_048;
const DEFAULT_REPS: u32 = 3;
const MAX_REPS: u32 = 20;

enum Counter {
    Native(PathBuf),
    Wasm { module: PathBuf, host: PathBuf },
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

fn run(counter: &Counter, imp: &str, op: &str, iterations: u64) -> Counts {
    let iterations = iterations.to_string();
    let output = match counter {
        Counter::Native(ops) => Command::new("/usr/bin/time")
            .arg("-l")
            .arg(ops)
            .args([imp, op, &iterations])
            .output(),
        Counter::Wasm { module, host } => Command::new(host)
            .arg(module)
            .args([imp, op, &iterations])
            .output(),
    }
    .expect("the counter runs");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{imp} {op} failed: {stderr}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    let heap_allocations = stdout_field(&stdout, "heap_allocations ");
    let heap_bytes = stdout_field(&stdout, "heap_bytes ");
    match counter {
        Counter::Native(_) => Counts {
            instructions: field(&stderr, "instructions retired"),
            cycles: field(&stderr, "cycles elapsed"),
            peak_bytes: field(&stderr, "peak memory footprint"),
            heap_allocations,
            heap_bytes,
        },
        Counter::Wasm { .. } => Counts {
            instructions: stderr
                .lines()
                .find_map(|line| {
                    line.trim()
                        .strip_prefix("fuel consumed:")?
                        .trim()
                        .parse()
                        .ok()
                })
                .unwrap_or_else(|| panic!("no fuel count in: {stderr}")),
            cycles: stdout_field(&stdout, "wall_ns_per_op "),
            peak_bytes: 0,
            heap_allocations,
            heap_bytes,
        },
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

fn measure(counter: &Counter, case: &str, iterations: Option<u64>, reps: u32) {
    let (imp, op) = case.split_once(':').expect("cases are IMPL:OP");
    let iterations = iterations.unwrap_or(
        if op.contains("field-mul")
            || op.contains("field-square")
            || op.contains("field-invert")
            || op.contains("scalar-")
            || op.contains("der-")
        {
            FIELD_ITERS
        } else {
            GROUP_ITERS
        },
    );
    let (mut base, mut full) = (None::<Counts>, None::<Counts>);
    for _ in 0..reps {
        let b = run(counter, imp, op, 0);
        let f = run(counter, imp, op, iterations);
        base = Some(base.map_or(b, |old| smallest(old, b)));
        full = Some(full.map_or(f, |old| smallest(old, f)));
    }
    let (base, full) = (base.expect("one repetition"), full.expect("one repetition"));
    let per = |full: u64, base: u64| full.saturating_sub(base) / iterations;
    let cycles = match counter {
        Counter::Native(_) => per(full.cycles, base.cycles),
        Counter::Wasm { .. } => full.cycles,
    };
    println!(
        "| {imp} | {op} | {} | {cycles} | {} | {} | {} |",
        per(full.instructions, base.instructions),
        full.heap_allocations - base.heap_allocations,
        full.heap_bytes - base.heap_bytes,
        full.peak_bytes,
    );
}

fn main() {
    let mut args = std::env::args().skip(1);
    let mut iterations = None;
    let mut reps = DEFAULT_REPS;
    let (mut wasm, mut host) = (None, None);
    let mut cases = Vec::new();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--wasm" => wasm = Some(PathBuf::from(args.next().expect("--wasm OPS.wasm"))),
            "--fuel-host" => host = Some(PathBuf::from(args.next().expect("--fuel-host HOST"))),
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
    let counter = match (wasm, host) {
        (None, None) => Counter::Native(
            std::env::current_exe()
                .expect("the current executable")
                .with_file_name("ops"),
        ),
        (Some(module), Some(host)) => Counter::Wasm { module, host },
        _ => panic!("--wasm and --fuel-host go together"),
    };
    match counter {
        Counter::Native(_) => println!(
            "| impl | op | instructions/op | cycles/op | heap allocations (all ops) | heap bytes (all ops) | peak footprint bytes |"
        ),
        Counter::Wasm { .. } => println!(
            "| impl | op | fuel/op | wasmtime wall ns/op | heap allocations (all ops) | heap bytes (all ops) | peak footprint bytes (not counted) |"
        ),
    }
    println!("|---|---|---:|---:|---:|---:|---:|");
    for case in &cases {
        measure(&counter, case, iterations, reps);
    }
}
