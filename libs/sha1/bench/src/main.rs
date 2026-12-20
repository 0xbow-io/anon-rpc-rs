use std::hint::black_box;

use rustcrypto_sha1::Digest as _;

const USAGE: &str = "usage: ops <ours|rustcrypto> <digest-N|cell> <iterations>\n       ops sizes";
const MESSAGE_BYTES_MAX: usize = 1 << 20;
const CELL_BYTES: usize = 509;
const _: () = assert!(CELL_BYTES < MESSAGE_BYTES_MAX);

type Case = fn(&[u8], u64) -> u8;

#[inline(never)]
fn case_ours_digest(message: &[u8], iterations: u64) -> u8 {
    let mut sink = 0u8;
    for _ in 0..iterations {
        sink ^= sha1::sha1(black_box(message))[0];
    }
    sink
}

#[inline(never)]
fn case_rustcrypto_digest(message: &[u8], iterations: u64) -> u8 {
    let mut sink = 0u8;
    for _ in 0..iterations {
        sink ^= rustcrypto_sha1::Sha1::digest(black_box(message))[0];
    }
    sink
}

#[inline(never)]
fn case_ours_cell(cell: &[u8], iterations: u64) -> u8 {
    let mut running = sha1::Sha1::new();
    let mut sink = 0u8;
    for _ in 0..iterations {
        running.update(black_box(cell));
        sink ^= running.clone().finalize()[0];
    }
    sink
}

#[inline(never)]
fn case_rustcrypto_cell(cell: &[u8], iterations: u64) -> u8 {
    let mut running = rustcrypto_sha1::Sha1::new();
    let mut sink = 0u8;
    for _ in 0..iterations {
        running.update(black_box(cell));
        sink ^= running.clone().finalize()[0];
    }
    sink
}

fn message(len: usize) -> Vec<u8> {
    (0..len)
        .map(|i| u8::try_from((i * 131 + i / 7) % 251).expect("below 251"))
        .collect()
}

fn run(imp: &str, op: &str, iterations: u64) -> Option<u8> {
    let (case, len): (Case, usize) = match (imp, op.split_once('-')) {
        ("ours", Some(("digest", len))) => (case_ours_digest, len.parse().ok()?),
        ("rustcrypto", Some(("digest", len))) => (case_rustcrypto_digest, len.parse().ok()?),
        ("ours", None) if op == "cell" => (case_ours_cell, CELL_BYTES),
        ("rustcrypto", None) if op == "cell" => (case_rustcrypto_cell, CELL_BYTES),
        _ => return None,
    };
    if len > MESSAGE_BYTES_MAX {
        return None;
    }
    let message = message(len);
    let ours = sha1::sha1(&message);
    let theirs: [u8; 20] = rustcrypto_sha1::Sha1::digest(&message).into();
    assert_eq!(ours, theirs, "the digests of {len} bytes agree");
    Some(case(&message, iterations))
}

fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.as_slice() == ["sizes"] {
        println!("sha1-digest {}", size_of::<sha1::Sha1>());
        println!("sha1 0.11.0 {}", size_of::<rustcrypto_sha1::Sha1>());
        return std::process::ExitCode::SUCCESS;
    }
    let [imp, op, iterations] = args.as_slice() else {
        eprintln!("{USAGE}");
        return std::process::ExitCode::FAILURE;
    };
    let Ok(iterations) = iterations.parse::<u64>() else {
        eprintln!("{USAGE}");
        return std::process::ExitCode::FAILURE;
    };
    let Some(sink) = run(imp, op, iterations) else {
        eprintln!("ops: {imp} has no operation {op}");
        return std::process::ExitCode::FAILURE;
    };
    black_box(sink);
    std::process::ExitCode::SUCCESS
}
