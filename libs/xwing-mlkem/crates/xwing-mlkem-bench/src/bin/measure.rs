use std::path::PathBuf;
use std::process::Command;

const DEFAULT_CASES: &[&str] = &[
    "ours:keygen",
    "libcrux:keygen",
    "libcrux-portable:keygen",
    "rustcrypto:keygen",
    "ours:encaps",
    "ours:encaps-cached",
    "libcrux:encaps",
    "libcrux-portable:encaps",
    "rustcrypto:encaps",
    "ours:decaps",
    "ours:decaps-cached",
    "libcrux:decaps",
    "libcrux-portable:decaps",
    "libcrux-portable:decaps-cached",
    "rustcrypto:decaps-cached",
    "ours:expand",
    "ours:xwing-keygen",
    "rustcrypto:xwing-keygen",
    "ours:xwing-encaps",
    "rustcrypto:xwing-encaps",
    "ours:xwing-decaps",
    "rustcrypto:xwing-decaps",
    "ours:xwing-decaps-cached",
    "ours:1024-keygen",
    "libcrux:1024-keygen",
    "libcrux-portable:1024-keygen",
    "rustcrypto:1024-keygen",
    "ours:1024-encaps",
    "ours:1024-encaps-cached",
    "libcrux:1024-encaps",
    "libcrux-portable:1024-encaps",
    "rustcrypto:1024-encaps",
    "ours:1024-decaps",
    "ours:1024-decaps-cached",
    "libcrux:1024-decaps",
    "libcrux-portable:1024-decaps",
    "libcrux-portable:1024-decaps-cached",
    "rustcrypto:1024-decaps-cached",
    "ours:hybrid-keygen",
    "composition:hybrid-keygen",
    "ours:hybrid-encaps",
    "composition:hybrid-encaps",
    "ours:hybrid-decaps",
    "composition:hybrid-decaps",
    "ours:hybrid-decaps-cached",
    "composition:hybrid-decaps-cached",
    "ours:hybrid-decaps-cached-x16",
];

struct Sample {
    count: u64,
    cycles: Option<u64>,
    peak: Option<u64>,
    wall: Option<u64>,
}

fn field(stderr: &str, suffix: &str) -> Option<u64> {
    stderr
        .lines()
        .find_map(|l| l.trim().strip_suffix(suffix)?.trim().parse().ok())
}

enum Counter {
    Native(PathBuf),
    Wasm { module: PathBuf, host: PathBuf },
}

impl Counter {
    fn run(&self, imp: &str, op: &str, iters: usize) -> Sample {
        let iters = iters.to_string();
        let output = match self {
            Self::Native(ops) if cfg!(target_os = "macos") => Command::new("/usr/bin/time")
                .arg("-l")
                .arg(ops)
                .args([imp, op, &iters])
                .output(),
            Self::Native(ops) => Command::new("perf")
                .args(["stat", "-x", ",", "-e", "instructions:u", "--"])
                .arg(ops)
                .args([imp, op, &iters])
                .output(),
            Self::Wasm { module, host } => Command::new(host)
                .arg(module)
                .args([imp, op, &iters])
                .output(),
        }
        .expect("the counter runs");
        assert!(
            output.status.success(),
            "{imp} {op} failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let stderr = String::from_utf8_lossy(&output.stderr);
        let count = stderr
            .lines()
            .find_map(|l| {
                let l = l.trim();
                if let Some(n) = l.strip_suffix("instructions retired") {
                    n.trim().parse().ok()
                } else if let Some(n) = l.strip_prefix("fuel consumed:") {
                    n.trim().parse().ok()
                } else if l.contains("instructions:u") {
                    l.split(',').next()?.trim().parse().ok()
                } else {
                    None
                }
            })
            .unwrap_or_else(|| panic!("no instruction count in: {stderr}"));
        let wall = String::from_utf8_lossy(&output.stdout)
            .lines()
            .find_map(|l| l.strip_prefix("wall_ns_per_op ")?.trim().parse().ok());
        Sample {
            count,
            cycles: field(&stderr, "cycles elapsed"),
            peak: field(&stderr, "peak memory footprint"),
            wall,
        }
    }
}

fn main() {
    let mut args = std::env::args().skip(1);
    let mut iters = 2000usize;
    let mut reps = 3usize;
    let mut wasm = None;
    let mut host = None;
    let mut cases = Vec::new();
    while let Some(a) = args.next() {
        match a.as_str() {
            "--iters" => iters = args.next().and_then(|v| v.parse().ok()).expect("--iters N"),
            "--reps" => reps = args.next().and_then(|v| v.parse().ok()).expect("--reps R"),
            "--wasm" => wasm = args.next().map(PathBuf::from),
            "--fuel-host" => host = args.next().map(PathBuf::from),
            _ => cases.push(a),
        }
    }
    if cases.is_empty() {
        cases = DEFAULT_CASES.iter().map(|s| (*s).to_owned()).collect();
    }
    let counter = match (wasm, host) {
        (Some(module), Some(host)) => Counter::Wasm { module, host },
        (None, None) => {
            let exe = std::env::current_exe().expect("current exe");
            Counter::Native(exe.with_file_name("ops"))
        }
        _ => panic!("--wasm and --fuel-host go together"),
    };
    let unit = if matches!(counter, Counter::Wasm { .. }) {
        "fuel/op"
    } else {
        "instructions/op"
    };
    println!("| impl | op | {unit} | cycles/op | peak bytes | wall ns/op |");
    println!("|---|---|---:|---:|---:|---:|");
    let per_op = |full: u64, base: u64| {
        full.saturating_sub(base) / u64::try_from(iters).expect("iters fits u64")
    };
    for case in &cases {
        let (imp, op) = case.split_once(':').expect("cases are IMPL:OP");
        let (mut base, mut base_cycles) = (u64::MAX, u64::MAX);
        let (mut full, mut full_cycles) = (u64::MAX, u64::MAX);
        let (mut peak, mut wall) = (0, u64::MAX);
        for _ in 0..reps {
            let empty = counter.run(imp, op, 0);
            base = base.min(empty.count);
            base_cycles = base_cycles.min(empty.cycles.unwrap_or(0));
            let sample = counter.run(imp, op, iters);
            full = full.min(sample.count);
            full_cycles = full_cycles.min(sample.cycles.unwrap_or(0));
            peak = peak.max(sample.peak.unwrap_or(0));
            wall = wall.min(sample.wall.unwrap_or(u64::MAX));
        }
        let (count, cycles) = (per_op(full, base), per_op(full_cycles, base_cycles));
        println!("| {imp} | {op} | {count} | {cycles} | {peak} | {wall} |");
    }
}
