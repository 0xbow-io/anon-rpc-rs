#[expect(unsafe_code, reason = "a counting global allocator is an unsafe trait")]
mod counting;

use std::hint::black_box;
use std::path::PathBuf;
use std::time::Instant;

const ROUNDS: usize = 31;
const CALLS_PER_SAMPLE: u32 = 200_000;
const CALLS_COUNTED: u32 = 100_000;

struct Case {
    function: &'static str,
    library: &'static str,
    call: fn() -> Option<PathBuf>,
}

const CASES: &[Case] = &[
    Case {
        function: "data_local_dir",
        library: "platform-dirs",
        call: platform_dirs::data_local_dir,
    },
    Case {
        function: "data_local_dir",
        library: "dirs 7.0.0",
        call: dirs::data_local_dir,
    },
    Case {
        function: "cache_dir",
        library: "platform-dirs",
        call: platform_dirs::cache_dir,
    },
    Case {
        function: "cache_dir",
        library: "dirs 7.0.0",
        call: dirs::cache_dir,
    },
];

#[expect(clippy::disallowed_methods, reason = "a benchmark reads the clock")]
fn now() -> Instant {
    Instant::now()
}

fn sample_ns(call: fn() -> Option<PathBuf>) -> f64 {
    let start = now();
    for _ in 0..CALLS_PER_SAMPLE {
        black_box(black_box(call)());
    }
    start.elapsed().as_secs_f64() * 1e9 / f64::from(CALLS_PER_SAMPLE)
}

fn counted(call: fn() -> Option<PathBuf>) -> (f64, f64) {
    let ((), allocations, bytes) = counting::count(|| {
        for _ in 0..CALLS_COUNTED {
            black_box(black_box(call)());
        }
    });
    #[expect(clippy::cast_precision_loss, reason = "counts far below 2^52")]
    let per_call = |count: u64| count as f64 / f64::from(CALLS_COUNTED);
    (per_call(allocations), per_call(bytes))
}

fn sorted(samples: &[f64]) -> Vec<f64> {
    let mut sorted = samples.to_vec();
    sorted.sort_by(f64::total_cmp);
    sorted
}

fn main() {
    for pair in CASES.chunks(2) {
        if let [ours, theirs] = pair {
            assert_eq!((ours.call)(), (theirs.call)(), "{}", ours.function);
        }
    }
    let mut samples: Vec<Vec<f64>> = CASES.iter().map(|_| Vec::new()).collect();
    for case in CASES {
        black_box(sample_ns(case.call));
    }
    for round in 0..ROUNDS {
        for offset in 0..CASES.len() {
            let index = (round + offset) % CASES.len();
            samples[index].push(sample_ns(CASES[index].call));
        }
    }
    println!(
        "binary: {}",
        std::env::current_exe().expect("a path").display()
    );
    println!("result: {:?}", (CASES[0].call)());
    println!(
        "| function | library | ns/call median | ns/call min | allocations/call | bytes/call |"
    );
    println!("|---|---|---:|---:|---:|---:|");
    for (case, samples) in CASES.iter().zip(&samples) {
        let sorted = sorted(samples);
        let (allocations, bytes) = counted(case.call);
        println!(
            "| {} | {} | {:.1} | {:.1} | {allocations:.2} | {bytes:.1} |",
            case.function,
            case.library,
            sorted[sorted.len() / 2],
            sorted[0],
        );
    }
}
