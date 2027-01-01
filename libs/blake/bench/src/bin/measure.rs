use std::process::Command;

const SIZES: [usize; 5] = [40, 64, 1024, 2048, 32768];
const OPS: [&str; 10] = [
    "b3-hash",
    "b3-keyed",
    "b3-derive",
    "b3-hasher",
    "b3-lthash",
    "b3-hmac",
    "b3-hmac-stream",
    "b3-hkdf",
    "b2-mac256",
    "b2-512",
];

struct Counts {
    instructions: u64,
    cycles: u64,
    heap: u64,
    footprint: u64,
    wall: u64,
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
        footprint: field(&stderr, "peak memory footprint"),
        wall: line("wall_ns_per_op ").unwrap_or(0),
    }
}

fn median(values: &mut [u64]) -> u64 {
    values.sort_unstable();
    values[values.len() / 2]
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
        for op in OPS {
            for size in SIZES {
                cases.push(format!("{op}-{size}"));
            }
        }
    }
    let ops = std::env::current_exe()
        .expect("current exe")
        .with_file_name("blake-ops");
    let per = |full: u64, base: u64| full.saturating_sub(base) / iters as u64;
    println!(
        "| op | impl | instructions/op | cycles/op | heap peak | footprint delta | wall ns/op |"
    );
    println!("|---|---|---:|---:|---:|---:|---:|");
    for op in &cases {
        let imps: &[&str] = if op.starts_with("b2-") {
            &["ours", "official", "simd"]
        } else {
            &["ours", "official"]
        };
        let mut rows: Vec<[Vec<u64>; 5]> = imps.iter().map(|_| Default::default()).collect();
        for _ in 0..reps {
            for (imp, row) in imps.iter().zip(rows.iter_mut()) {
                let base = run(&ops, imp, op, 0);
                let full = run(&ops, imp, op, iters);
                row[0].push(per(full.instructions, base.instructions));
                row[1].push(per(full.cycles, base.cycles));
                row[2].push(full.heap);
                row[3].push(full.footprint.saturating_sub(base.footprint));
                row[4].push(full.wall);
            }
        }
        for (imp, row) in imps.iter().zip(rows.iter_mut()) {
            let [instructions, cycles, heap, footprint, wall] = row;
            println!(
                "| {op} | {imp} | {} | {} | {} | {} | {} |",
                median(instructions),
                median(cycles),
                median(heap),
                median(footprint),
                median(wall)
            );
        }
    }
}
