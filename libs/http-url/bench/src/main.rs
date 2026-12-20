#[expect(unsafe_code, reason = "a counting global allocator is an unsafe trait")]
mod counting;
mod inputs;
mod libraries;

use std::hint::black_box;
use std::process::Command;
use std::time::Instant;

use libraries::{Case, HttpUrl, Library, Op, Prepared, UrlCrate};

const ROUNDS: usize = 21;
const SAMPLE_NS: u128 = 2_000_000;
const COUNT_OPS: u64 = 400_000;
const COUNT_OPS_ACCESSOR: u64 = 20_000_000;
const REPETITIONS: u32 = 5;

struct Row {
    ns: [Vec<f64>; 2],
    instructions: [f64; 2],
    allocations: [f64; 2],
    bytes: [f64; 2],
    accepted: [u64; 2],
}

#[expect(clippy::cast_precision_loss, reason = "counts far below 2^52")]
fn per(count: u64, ops: u64) -> f64 {
    count as f64 / ops as f64
}

#[expect(clippy::disallowed_methods, reason = "a benchmark reads the clock")]
fn now() -> Instant {
    Instant::now()
}

fn passes_for(case: &Case) -> u64 {
    let ops = match case.op {
        Op::Parse | Op::Join(_) => COUNT_OPS,
        _ => COUNT_OPS_ACCESSOR,
    };
    ops.div_ceil(case.inputs.len() as u64)
}

fn run_passes<L: Library>(case: &Case, passes: u64) -> u64 {
    let prepared = Prepared::<L>::new(case);
    let mut sum: u64 = 0;
    for _ in 0..passes {
        sum = sum.wrapping_add(prepared.pass());
    }
    sum
}

fn time_ns<L: Library>(prepared: &Prepared<'_, L>, passes: u64) -> f64 {
    let start = now();
    for _ in 0..passes {
        black_box(prepared.pass());
    }
    let elapsed = u64::try_from(start.elapsed().as_nanos()).expect("a short sample");
    per(elapsed, passes * prepared.ops())
}

fn calibrate<L: Library>(prepared: &Prepared<'_, L>) -> u64 {
    black_box(prepared.pass());
    let start = now();
    black_box(prepared.pass());
    let one = start.elapsed().as_nanos().max(1);
    u64::try_from((SAMPLE_NS / one).max(1)).expect("a small pass count")
}

fn allocations<L: Library>(prepared: &Prepared<'_, L>) -> (f64, f64) {
    let (_, allocations, bytes) = counting::count(|| black_box(prepared.pass()));
    (per(allocations, prepared.ops()), per(bytes, prepared.ops()))
}

fn field(report: &str, name: &str) -> u64 {
    report
        .lines()
        .find_map(|line| line.trim().strip_suffix(name)?.trim().parse().ok())
        .unwrap_or_else(|| panic!("no {name} in: {report}"))
}

fn retired(library: &str, case: usize, passes: u64) -> u64 {
    let smallest = (0..REPETITIONS).map(|_| {
        let output = Command::new("/usr/bin/time")
            .arg("-l")
            .arg(std::env::current_exe().expect("this program's path"))
            .args(["count", library, &case.to_string(), &passes.to_string()])
            .output()
            .expect("/usr/bin/time runs");
        let report = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{library} {case} failed: {report}");
        field(&report, "instructions retired")
    });
    smallest.min().expect("one repetition")
}

fn instructions(library: &str, index: usize, case: &Case) -> f64 {
    let passes = passes_for(case);
    let all = retired(library, index, passes);
    let none = retired(library, index, 0);
    per(all.saturating_sub(none), passes * case.inputs.len() as u64)
}

fn measure_counts(cases: &[Case]) -> Vec<Row> {
    let mut rows = Vec::new();
    for (index, case) in cases.iter().enumerate() {
        let ours = Prepared::<HttpUrl>::new(case);
        let theirs = Prepared::<UrlCrate>::new(case);
        let (ours_allocations, ours_bytes) = allocations(&ours);
        let (theirs_allocations, theirs_bytes) = allocations(&theirs);
        rows.push(Row {
            ns: [Vec::new(), Vec::new()],
            instructions: [
                instructions(HttpUrl::NAME, index, case),
                instructions(UrlCrate::NAME, index, case),
            ],
            allocations: [ours_allocations, theirs_allocations],
            bytes: [ours_bytes, theirs_bytes],
            accepted: [ours.accepted(), theirs.accepted()],
        });
    }
    rows
}

fn measure_times(cases: &[Case], rows: &mut [Row]) {
    let prepared: Vec<_> = cases
        .iter()
        .map(|case| {
            (
                Prepared::<HttpUrl>::new(case),
                Prepared::<UrlCrate>::new(case),
            )
        })
        .collect();
    let passes: Vec<_> = prepared
        .iter()
        .map(|(ours, theirs)| (calibrate(ours), calibrate(theirs)))
        .collect();
    for round in 0..ROUNDS {
        for ((row, (ours, theirs)), &(ours_passes, theirs_passes)) in
            rows.iter_mut().zip(&prepared).zip(&passes)
        {
            if round % 2 == 0 {
                row.ns[0].push(time_ns(ours, ours_passes));
                row.ns[1].push(time_ns(theirs, theirs_passes));
            } else {
                row.ns[1].push(time_ns(theirs, theirs_passes));
                row.ns[0].push(time_ns(ours, ours_passes));
            }
        }
    }
}

fn median(samples: &[f64]) -> f64 {
    let mut sorted = samples.to_vec();
    sorted.sort_by(f64::total_cmp);
    sorted.get(sorted.len() / 2).copied().unwrap_or_default()
}

fn report(cases: &[Case], rows: &[Row]) {
    println!(
        "binary: {}",
        std::env::current_exe().expect("a path").display()
    );
    println!(
        "size_of::<Url>: http-url {}, url {}",
        size_of::<http_url::Url>(),
        size_of::<url::Url>()
    );
    println!(
        "| case | inputs | accepted (ours/url) | ns/op ours | ns/op url | ours/url | \
         instr/op ours | instr/op url | allocs/op ours | allocs/op url | bytes/op ours | bytes/op url |"
    );
    println!("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|");
    for (case, row) in cases.iter().zip(rows) {
        let (ours, theirs) = (median(&row.ns[0]), median(&row.ns[1]));
        println!(
            "| {} | {} | {}/{} | {ours:.1} | {theirs:.1} | {:.2} | {:.0} | {:.0} | {:.2} | {:.2} | \
             {:.1} | {:.1} |",
            case.name,
            case.inputs.len(),
            row.accepted[0],
            row.accepted[1],
            ours / theirs,
            row.instructions[0],
            row.instructions[1],
            row.allocations[0],
            row.allocations[1],
            row.bytes[0],
            row.bytes[1],
        );
    }
}

fn main() {
    let cases = inputs::cases();
    let args: Vec<String> = std::env::args().skip(1).collect();
    if let [mode, library, index, passes] = args.as_slice()
        && mode == "count"
    {
        let case = cases
            .get(index.parse::<usize>().expect("a case index"))
            .expect("a case");
        let passes = passes.parse().expect("a pass count");
        let sum = if library == HttpUrl::NAME {
            run_passes::<HttpUrl>(case, passes)
        } else {
            run_passes::<UrlCrate>(case, passes)
        };
        println!("{sum}");
        return;
    }
    let mut rows = measure_counts(&cases);
    measure_times(&cases, &mut rows);
    report(&cases, &rows);
}
