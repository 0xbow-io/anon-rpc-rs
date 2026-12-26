use std::hint::black_box;
use std::time::Instant;

use curve25519_dalek::montgomery::MontgomeryPoint;
use x25519::{x25519, x25519_base, x25519_batch_in_place};

const REPS: usize = 7;

struct Row {
    name: &'static str,
    run: fn(u64),
}

fn next(state: &mut [u8; 32]) {
    for (i, b) in state.iter_mut().enumerate() {
        *b = b
            .wrapping_mul(29)
            .wrapping_add(u8::try_from(i).unwrap_or(0) | 1);
    }
}

fn ours_single(ops: u64) {
    let mut k = [7u8; 32];
    let mut u = [9u8; 32];
    for _ in 0..ops {
        u = x25519(black_box(&k), black_box(&u));
        next(&mut k);
    }
    black_box(u);
}

fn ours_base(ops: u64) {
    let mut k = [7u8; 32];
    for _ in 0..ops {
        let pk = x25519_base(black_box(&k));
        k[0] ^= pk[0];
        next(&mut k);
    }
    black_box(k);
}

fn ours_batch<const N: usize>(ops: u64) {
    let k = [7u8; 32];
    let mut points = [[0u8; 32]; N];
    let mut seed = [3u8; 32];
    for p in &mut points {
        next(&mut seed);
        *p = seed;
    }
    for _ in 0..ops.div_ceil(N as u64) {
        x25519_batch_in_place(black_box(&k), black_box(&mut points));
    }
    black_box(points);
}

fn dalek_single(ops: u64) {
    let mut k = [7u8; 32];
    let mut u = [9u8; 32];
    for _ in 0..ops {
        u = x25519_dalek::x25519(black_box(k), black_box(u));
        next(&mut k);
    }
    black_box(u);
}

fn dalek_base(ops: u64) {
    let mut k = [7u8; 32];
    for _ in 0..ops {
        let pk = MontgomeryPoint::mul_base_clamped(black_box(k)).to_bytes();
        k[0] ^= pk[0];
        next(&mut k);
    }
    black_box(k);
}

const ROWS: &[Row] = &[
    Row {
        name: "x25519",
        run: ours_single,
    },
    Row {
        name: "x25519_base",
        run: ours_base,
    },
    Row {
        name: "batch/1",
        run: ours_batch::<1>,
    },
    Row {
        name: "batch/4",
        run: ours_batch::<4>,
    },
    Row {
        name: "batch/8",
        run: ours_batch::<8>,
    },
    Row {
        name: "batch/32",
        run: ours_batch::<32>,
    },
    Row {
        name: "batch/256",
        run: ours_batch::<256>,
    },
    Row {
        name: "dalek/x25519",
        run: dalek_single,
    },
    Row {
        name: "dalek/base",
        run: dalek_base,
    },
];

#[cfg(target_os = "macos")]
#[expect(
    unsafe_code,
    reason = "proc_pid_rusage fills one struct rusage_info_v4 that it is given"
)]
fn counters() -> Option<(u64, u64)> {
    const RUSAGE_INFO_V4: i32 = 4;
    const RUSAGE_INFO_V4_WORDS: usize = 37;
    const RI_INSTRUCTIONS_WORD: usize = 31;
    const RI_CYCLES_WORD: usize = 32;
    unsafe extern "C" {
        fn proc_pid_rusage(pid: i32, flavor: i32, buffer: *mut [u64; RUSAGE_INFO_V4_WORDS]) -> i32;
    }
    let pid = i32::try_from(std::process::id()).ok()?;
    let mut info = [0_u64; RUSAGE_INFO_V4_WORDS];
    // SAFETY: `info` is the 296 bytes of one `struct rusage_info_v4`, writable for the call.
    let done = unsafe { proc_pid_rusage(pid, RUSAGE_INFO_V4, &raw mut info) };
    (done == 0).then_some((info[RI_INSTRUCTIONS_WORD], info[RI_CYCLES_WORD]))
}

#[cfg(not(target_os = "macos"))]
fn counters() -> Option<(u64, u64)> {
    None
}

const OPS: u64 = 1024;

fn measure(row: &Row) -> (Option<u64>, Option<u64>, u64) {
    (row.run)(OPS / 8);
    let mut insns = u64::MAX;
    let mut cycles = u64::MAX;
    let mut nanos = u64::MAX;
    let mut counted = false;
    for _ in 0..REPS {
        let before = counters();
        #[expect(clippy::disallowed_methods, reason = "the bench times the operation")]
        let start = Instant::now();
        (row.run)(OPS);
        let elapsed = start.elapsed();
        let after = counters();
        if let (Some((i0, c0)), Some((i1, c1))) = (before, after) {
            counted = true;
            insns = insns.min((i1 - i0) / OPS);
            cycles = cycles.min((c1 - c0) / OPS);
        }
        let ns = u64::try_from(elapsed.as_nanos() / u128::from(OPS)).unwrap_or(u64::MAX);
        nanos = nanos.min(ns);
    }
    if counted {
        (Some(insns), Some(cycles), nanos)
    } else {
        (None, None, nanos)
    }
}

fn main() {
    let args: Vec<String> = std::env::args()
        .skip(1)
        .filter(|a| a != "--bench")
        .collect();
    if let [flag, name, ops] = args.as_slice()
        && flag == "--run"
    {
        let row = ROWS
            .iter()
            .find(|r| r.name == name)
            .expect("unknown row name");
        let ops: u64 = ops.parse().expect("operation count");
        (row.run)(OPS / 8);
        (row.run)(ops);
        return;
    }
    let filter = args.first().map_or("", String::as_str);
    println!(
        "{:<14} {:>12} {:>12} {:>10}",
        "row", "insns/op", "cycles/op", "ns/op"
    );
    for row in ROWS.iter().filter(|r| r.name.contains(filter)) {
        let (insns, cycles, ns) = measure(row);
        let show = |x: Option<u64>| x.map_or_else(|| "-".to_owned(), |v| v.to_string());
        println!(
            "{:<14} {:>12} {:>12} {:>10}",
            row.name,
            show(insns),
            show(cycles),
            ns
        );
    }
}
