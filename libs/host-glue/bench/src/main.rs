mod host;

use std::hint::black_box;
use std::process::Command;

use node_api::{Buffer, Env, JsResult, Method, Promise, deferred, js_object, method};
use wasm_abi::{Handles, finish, take_string, wasm_abi_alloc, wasm_abi_result_release};

const CASES: [&str; 7] = [
    "node-string",
    "node-bytes",
    "node-buffer",
    "node-object",
    "node-promise",
    "wasm-string",
    "wasm-handle",
];
const CROSSINGS: u64 = 200_000;
const REPETITIONS: u32 = 5;
const LENGTH: usize = 4096;

#[derive(Clone, Copy, Debug)]
struct Counts {
    instructions: u64,
    cycles: u64,
    peak: u64,
}

js_object! {
    struct Point {
        x as "x": u32,
        y as "y": u32,
        name as "name": String,
        proof as "proof": Buffer,
    }
}

js_object! {
    struct Answer {
        x as "x": u32,
        y as "y": u32,
        name as "name": String,
    }
}

#[expect(
    clippy::needless_pass_by_value,
    reason = "a method takes its arguments owned"
)]
fn string(text: String) -> u32 {
    u32::try_from(text.len()).unwrap_or(0)
}

#[expect(
    clippy::needless_pass_by_value,
    reason = "a method takes its arguments owned"
)]
fn bytes(bytes: Vec<u8>) -> u32 {
    u32::try_from(bytes.len()).unwrap_or(0)
}

fn buffer() -> Buffer {
    Buffer(vec![7; LENGTH])
}

fn object(point: Point) -> Answer {
    Answer {
        x: point.x ^ u32::try_from(point.proof.0.len()).unwrap_or(0),
        y: point.y,
        name: point.name,
    }
}

fn promise(env: Env) -> JsResult<Promise> {
    let (worker, promise) = deferred(env)?;
    worker.resolve(7_u32);
    Ok(promise)
}

static METHODS: [Method; 5] = [
    method!("string" => string(String)),
    method!("bytes" => bytes(Vec<u8>)),
    method!("buffer" => buffer()),
    method!("object" => object(Point)),
    method!("promise" => env promise()),
];

fn lists() -> [&'static [Method]; 1] {
    [&METHODS]
}

node_api::module!(lists);

fn cross(case: &str, crossings: u64) {
    #[expect(
        unsafe_code,
        reason = "the bench stands in for Node, which calls the entry point"
    )]
    // SAFETY: the host takes any environment and exports.
    unsafe {
        napi_register_module_v1(
            core::ptr::without_provenance_mut(16),
            core::ptr::without_provenance_mut(16),
        );
    }
    let handles = Handles::new("value");
    let at = CASES.iter().position(|name| *name == case).expect("a case");
    for round in 0..crossings {
        match case {
            "wasm-string" => {
                let at = wasm_abi_alloc(black_box(LENGTH)).addr();
                let status = finish(|| Ok(take_string(at, LENGTH)?.len() == LENGTH));
                assert_eq!(status, wasm_abi::STATUS_OK);
                wasm_abi_result_release();
            }
            "wasm-handle" => {
                let handle = handles.insert(round).expect("room");
                let read = handles.with(handle, |value| Ok(*value));
                assert_eq!(read.ok(), Some(round));
                handles.remove(handle);
            }
            _ => {
                host::call(at);
                host::turn();
            }
        }
    }
}

fn field(report: &str, name: &str) -> u64 {
    report
        .lines()
        .find_map(|line| line.trim().strip_suffix(name)?.trim().parse().ok())
        .unwrap_or_else(|| panic!("no {name} in: {report}"))
}

fn run(case: &str, crossings: u64) -> Counts {
    let output = Command::new("/usr/bin/time")
        .arg("-l")
        .arg(std::env::current_exe().expect("this program's path"))
        .args([case, &crossings.to_string()])
        .output()
        .expect("/usr/bin/time runs");
    let report = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{case} failed: {report}");
    Counts {
        instructions: field(&report, "instructions retired"),
        cycles: field(&report, "cycles elapsed"),
        peak: field(&report, "peak memory footprint"),
    }
}

fn smallest(case: &str, crossings: u64) -> Counts {
    (0..REPETITIONS)
        .map(|_| run(case, crossings))
        .reduce(|a, b| Counts {
            instructions: a.instructions.min(b.instructions),
            cycles: a.cycles.min(b.cycles),
            peak: a.peak.min(b.peak),
        })
        .expect("one repetition")
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if let [case, crossings] = args.as_slice() {
        cross(case, crossings.parse().expect("a count"));
        return;
    }
    println!("| case | instructions/crossing | cycles/crossing | peak octets |");
    println!("|---|---:|---:|---:|");
    for case in CASES {
        let (none, all) = (smallest(case, 0), smallest(case, CROSSINGS));
        println!(
            "| {case} | {} | {} | {} |",
            all.instructions.saturating_sub(none.instructions) / CROSSINGS,
            all.cycles.saturating_sub(none.cycles) / CROSSINGS,
            all.peak
        );
    }
}
