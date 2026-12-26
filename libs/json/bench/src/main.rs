use std::fmt::Write;
use std::hint::black_box;
use std::process::Command;

const CASES: [&str; 11] = [
    "read-value",
    "skip-value",
    "read-spans",
    "check-value",
    "read-strings",
    "read-escapes",
    "read-integers",
    "write-value",
    "write-escapes",
    "write-short-floats",
    "write-long-floats",
];
const CALLS: u64 = 2_000;
const REPETITIONS: u32 = 5;
const ROWS: u64 = 64;

#[derive(Clone, Copy, Debug)]
struct Counts {
    instructions: u64,
    cycles: u64,
    peak: u64,
}

fn rows() -> String {
    let mut text = String::from("[");
    for row in 0..ROWS {
        let comma = if row == 0 { "" } else { ",\n " };
        let digest = row.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let _ = write!(
            text,
            "{comma}{{\"id\": {row}, \"commitment\": \"0x{digest:016x}{digest:016x}{digest:016x}{digest:016x}\", \
             \"amount\": \"{}\", \"block\": {}, \"spent\": false, \"parents\": [null, {{\"depth\": {}, \
             \"rate\": 0.5}}]}}",
            digest / 3,
            19_000_000 + row,
            row % 7
        );
    }
    text.push(']');
    text
}

fn strings() -> String {
    let words = (0..ROWS).map(|row| format!("\"a plain string that names row {row}\""));
    format!("[{}]", words.collect::<Vec<_>>().join(","))
}

fn escapes() -> String {
    let words =
        (0..ROWS).map(|row| format!("\"line {row}\\n\\t\\\"\\u00e9\\ud83e\\udd80\\\\ end\""));
    format!("[{}]", words.collect::<Vec<_>>().join(","))
}

fn integers() -> String {
    let words = (0..ROWS).map(|row| (u64::MAX >> row).to_string());
    format!("[{}]", words.collect::<Vec<_>>().join(","))
}

#[expect(clippy::cast_precision_loss, reason = "small integers")]
fn short_floats() -> Vec<f64> {
    (0..ROWS).map(|row| (row * 137 + 1) as f64 / 1e4).collect()
}

#[expect(clippy::cast_precision_loss, reason = "small integers")]
fn long_floats() -> Vec<f64> {
    (0..ROWS).map(|row| (row + 1) as f64 / 97.0).collect()
}

fn first_party(case: &str, calls: u64) {
    let (rows, strings, escapes, integers) = (rows(), strings(), escapes(), integers());
    let value: json::Value = json::from_str(&rows).expect("the rows");
    let words: Vec<String> = json::from_str(&escapes).expect("the words");
    let (short, long) = (short_floats(), long_floats());
    for _ in 0..calls {
        match case {
            "read-value" => drop(json::from_str::<json::Value>(black_box(&rows)).expect("rows")),
            "skip-value" => {
                let raw = json::from_str::<Box<json::RawValue>>(black_box(&rows));
                black_box(raw.expect("rows"));
            }
            "read-spans" => {
                let span = json::RawSpan::read(black_box(&rows)).expect("rows");
                black_box(span.elements().expect("rows").expect("an array"));
            }
            "check-value" => json::check(black_box(&rows)).expect("rows"),
            "read-strings" => {
                drop(json::from_str::<Vec<String>>(black_box(&strings)).expect("strings"));
            }
            "read-escapes" => {
                drop(json::from_str::<Vec<String>>(black_box(&escapes)).expect("strings"));
            }
            "read-integers" => {
                drop(json::from_str::<Vec<u64>>(black_box(&integers)).expect("integers"));
            }
            "write-value" => drop(black_box(json::encode_string(black_box(&value)))),
            "write-short-floats" => drop(black_box(json::encode_string(black_box(&short)))),
            "write-long-floats" => drop(black_box(json::encode_string(black_box(&long)))),
            _ => drop(black_box(json::encode_string(black_box(&words)))),
        }
    }
}

fn reference(case: &str, calls: u64) {
    let (rows, strings, escapes, integers) = (rows(), strings(), escapes(), integers());
    let value: serde_json::Value = serde_json::from_str(&rows).expect("the rows");
    let words: Vec<String> = serde_json::from_str(&escapes).expect("the words");
    let (short, long) = (short_floats(), long_floats());
    for _ in 0..calls {
        match case {
            "read-value" | "check-value" => {
                drop(serde_json::from_str::<serde_json::Value>(black_box(&rows)).expect("rows"));
            }
            "skip-value" => {
                let raw = serde_json::from_str::<Box<serde_json::value::RawValue>>(&rows);
                black_box(raw.expect("rows"));
            }
            "read-spans" => {
                let spans = serde_json::from_str::<Vec<&serde_json::value::RawValue>>(&rows);
                black_box(spans.expect("rows"));
            }
            "read-strings" => {
                drop(serde_json::from_str::<Vec<String>>(black_box(&strings)).expect("strings"));
            }
            "read-escapes" => {
                drop(serde_json::from_str::<Vec<String>>(black_box(&escapes)).expect("strings"));
            }
            "read-integers" => {
                drop(serde_json::from_str::<Vec<u64>>(black_box(&integers)).expect("integers"));
            }
            "write-value" => drop(black_box(serde_json::to_string(black_box(&value)))),
            "write-short-floats" => drop(black_box(serde_json::to_string(black_box(&short)))),
            "write-long-floats" => drop(black_box(serde_json::to_string(black_box(&long)))),
            _ => drop(black_box(serde_json::to_string(black_box(&words)))),
        }
    }
}

fn field(report: &str, name: &str) -> u64 {
    report
        .lines()
        .find_map(|line| line.trim().strip_suffix(name)?.trim().parse().ok())
        .unwrap_or_else(|| panic!("no {name} in: {report}"))
}

fn run(library: &str, case: &str, calls: u64) -> Counts {
    let output = Command::new("/usr/bin/time")
        .arg("-l")
        .arg(std::env::current_exe().expect("this program's path"))
        .args([library, case, &calls.to_string()])
        .output()
        .expect("/usr/bin/time runs");
    let report = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{library} {case} failed: {report}");
    Counts {
        instructions: field(&report, "instructions retired"),
        cycles: field(&report, "cycles elapsed"),
        peak: field(&report, "peak memory footprint"),
    }
}

fn smallest(library: &str, case: &str, calls: u64) -> Counts {
    (0..REPETITIONS)
        .map(|_| run(library, case, calls))
        .reduce(|a, b| Counts {
            instructions: a.instructions.min(b.instructions),
            cycles: a.cycles.min(b.cycles),
            peak: a.peak.min(b.peak),
        })
        .expect("one repetition")
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if let [library, case, calls] = args.as_slice() {
        let calls = calls.parse().expect("a count");
        if library == "json" {
            first_party(case, calls);
        } else {
            reference(case, calls);
        }
        return;
    }
    println!("| library | case | instructions/call | cycles/call | peak octets |");
    println!("|---|---|---:|---:|---:|");
    for case in CASES {
        for library in ["json", "serde_json"] {
            let (none, all) = (smallest(library, case, 0), smallest(library, case, CALLS));
            println!(
                "| {library} | {case} | {} | {} | {} |",
                all.instructions.saturating_sub(none.instructions) / CALLS,
                all.cycles.saturating_sub(none.cycles) / CALLS,
                all.peak
            );
        }
    }
}
