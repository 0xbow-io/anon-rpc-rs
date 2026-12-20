use std::path::{Path, PathBuf};
use std::process::Command;

const DEFAULT_CASES: &[&str] = &[
    "ours:wipe-chacha-state",
    "incumbent:wipe-chacha-state",
    "ours:wipe-aes-keys",
    "incumbent:wipe-aes-keys",
    "ours:wipe-64",
    "incumbent:wipe-64",
    "ours:wipe-4096",
    "incumbent:wipe-4096",
    "ours:wipe-2097152",
    "incumbent:wipe-2097152",
    "ours:wipe-vec-4096",
    "incumbent:wipe-vec-4096",
    "ours:wipe-vec-2097152",
    "incumbent:wipe-vec-2097152",
    "ours:eq-16",
    "incumbent:eq-16",
    "ours:eq-32",
    "incumbent:eq-32",
    "ours:select-p384",
    "incumbent:select-p384",
    "ecc:select-p384",
    "ours:lookup-p384",
    "incumbent:lookup-p384",
    "ecc:lookup-p384",
    "ours:lt-p384",
    "incumbent:lt-p384",
    "ours:hex-decode-32",
    "incumbent:hex-decode-32",
    "ours:hex-ct-decode-32",
    "incumbent:hex-ct-decode-32",
    "ours:hex-encode-32",
    "incumbent:hex-encode-32",
    "ours:hex-ct-encode-32",
    "incumbent:hex-ct-encode-32",
    "ours:hex-decode-4096",
    "incumbent:hex-decode-4096",
    "ours:hex-ct-decode-4096",
    "incumbent:hex-ct-decode-4096",
    "ours:hex-encode-4096",
    "incumbent:hex-encode-4096",
    "ours:hex-ct-encode-4096",
    "incumbent:hex-ct-encode-4096",
    "ours:b64-nopad-encode-32",
    "base64-0.23:b64-nopad-encode-32",
    "base64ct:b64-nopad-encode-32",
    "ours:b64-nopad-decode-32",
    "base64-0.23:b64-nopad-decode-32",
    "base64ct:b64-nopad-decode-32",
    "ours:b64-nopad-decode-1400",
    "base64-0.23:b64-nopad-decode-1400",
    "base64ct:b64-nopad-decode-1400",
];
const WORK_OCTETS: u64 = 400_000_000;
const MIN_ITERS: u64 = 200;
const MAX_ITERS: u64 = 10_000_000;
const DEFAULT_REPS: u32 = 3;
const MAX_REPS: u32 = 20;

fn default_iterations(op: &str) -> u64 {
    let len = op
        .rsplit('-')
        .next()
        .and_then(|len| len.parse::<u64>().ok())
        .unwrap_or(0);
    (WORK_OCTETS / (len + 40)).clamp(MIN_ITERS, MAX_ITERS)
}

#[derive(Clone, Copy, Debug)]
struct Counts {
    instructions: u64,
    cycles: u64,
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
    }
}

fn smallest(a: Counts, b: Counts) -> Counts {
    Counts {
        instructions: a.instructions.min(b.instructions),
        cycles: a.cycles.min(b.cycles),
    }
}

fn code_size(symbols: &[(u64, String)], imp: &str, op: &str) -> Option<u64> {
    let op = if op.starts_with("wipe-vec-") {
        "wipe_vec".to_owned()
    } else if op.starts_with("wipe-") && op[5..].parse::<u64>().is_ok() {
        "wipe".to_owned()
    } else if let Some((kind, _len)) = op.strip_prefix("hex-").and_then(|op| op.rsplit_once('-')) {
        format!("hex_{}", kind.replace('-', "_"))
    } else if let Some((kind, _len)) = op.strip_prefix("b64-").and_then(|op| op.rsplit_once('-')) {
        format!("b64_{}", kind.replace('-', "_"))
    } else {
        op.replace('-', "_")
    };
    let name = format!("case_{imp}_{op}");
    let suffix = format!("{}{name}", name.len());
    let at = symbols
        .iter()
        .position(|(_, symbol)| symbol.ends_with(&suffix))?;
    let next = symbols[at + 1..]
        .iter()
        .find(|(address, _)| *address > symbols[at].0)?;
    Some(next.0 - symbols[at].0)
}

fn symbols(ops: &Path) -> Vec<(u64, String)> {
    let output = Command::new("nm")
        .arg("-n")
        .arg(ops)
        .output()
        .expect("nm runs");
    assert!(output.status.success(), "nm failed");
    String::from_utf8_lossy(&output.stdout)
        .lines()
        .filter_map(|line| {
            let mut parts = line.split_whitespace();
            let address = u64::from_str_radix(parts.next()?, 16).ok()?;
            let kind = parts.next()?;
            let name = parts.next()?;
            matches!(kind, "t" | "T").then(|| (address, name.to_owned()))
        })
        .collect()
}

fn measure(ops: &Path, symbols: &[(u64, String)], case: &str, iterations: Option<u64>, reps: u32) {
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
    let size = code_size(symbols, imp, op).map_or_else(|| "merged".to_owned(), |s| s.to_string());
    println!(
        "| {imp} | {op} | {} | {} | {size} |",
        per(full.instructions, base.instructions),
        per(full.cycles, base.cycles),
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
    let symbols = symbols(&ops);
    println!("| impl | op | instructions/op | cycles/op | code octets |");
    println!("|---|---|---:|---:|---:|");
    for case in &cases {
        measure(&ops, &symbols, case, iterations, reps);
    }
}
