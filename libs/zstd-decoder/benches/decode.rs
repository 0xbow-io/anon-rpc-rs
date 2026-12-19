use std::alloc::{GlobalAlloc, Layout, System};
use std::hint::black_box;
use std::process::ExitCode;
#[expect(
    clippy::disallowed_types,
    reason = "a global allocator keeps its counts in statics"
)]
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use zstd_decoder::{Decoder, decode};

const BATCHES: u32 = 15;
const BATCH_BYTES: usize = 32 << 20;
const WINDOW: u64 = 8 << 20;
const RUN_CALLS_MAX: u64 = 1 << 20;

const RECORDS: usize = 0;
const TEXT: usize = 1;
const MATCHES: usize = 2;
const RAW: usize = 3;
const RLE: usize = 4;
const LITERALS: usize = 5;

const COMPONENTS: [(&str, usize, usize, i32); 7] = [
    ("raw", RAW, 1 << 20, 1),
    ("rle", RLE, 1 << 20, 1),
    ("literals", LITERALS, 1 << 20, 1),
    ("sequences", MATCHES, 1 << 20, 19),
    ("records", RECORDS, 1 << 20, 3),
    ("text", TEXT, 1 << 20, 19),
    ("small", RECORDS, 4 << 10, 3),
];

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [run, component, calls] if run == "run" => match measured(component, calls) {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("error: {error}");
                ExitCode::FAILURE
            }
        },
        _ => {
            table(args.iter().find(|arg| !arg.starts_with('-')));
            ExitCode::SUCCESS
        }
    }
}

fn table(filter: Option<&String>) {
    println!(
        "{:<24} {:>12} {:>12} {:>12} {:>7}",
        "frame", "decode us", "Decoder us", "libzstd us", "ratio"
    );
    for (shape, name) in [
        (RECORDS, "records"),
        (TEXT, "text-like"),
        (MATCHES, "matches"),
    ] {
        for (len, size) in [(64 << 10, "64K"), (1 << 20, "1M"), (8 << 20, "8M")] {
            for level in [3, 19] {
                let row = format!("{name} {size} level {level}");
                if filter.is_some_and(|filter| !row.contains(filter.as_str())) {
                    continue;
                }
                bench(&row, &shaped(shape, len), level);
            }
        }
    }
}

fn measured(component: &str, calls: &str) -> Result<(), String> {
    let calls: u64 = calls
        .parse()
        .map_err(|_| format!("{calls} is not a count"))?;
    if calls > RUN_CALLS_MAX {
        return Err(format!("at most {RUN_CALLS_MAX} calls"));
    }
    let Some(&(_, shape, len, level)) = COMPONENTS.iter().find(|(name, ..)| *name == component)
    else {
        let names: Vec<&str> = COMPONENTS.iter().map(|(name, ..)| *name).collect();
        return Err(format!("{component} is not one of {names:?}"));
    };
    let data = shaped(shape, len);
    let frame = zstd::bulk::compress(&data, level).map_err(|e| e.to_string())?;
    let mut decoder = Decoder::new();
    let (out, rest) = decoder
        .decode(&frame, len, WINDOW)
        .map_err(|e| e.to_string())?;
    if out != data || !rest.is_empty() {
        return Err(format!("{component} decodes to other bytes"));
    }
    drop(out);
    let peak = heap_peak(|| {
        for _ in 0..calls {
            let out = decoder.decode(black_box(&frame), len, WINDOW);
            black_box(out.map(|(bytes, _)| bytes.len())).ok();
        }
    });
    eprintln!("heap peak {peak} bytes");
    Ok(())
}

fn bench(row: &str, data: &[u8], level: i32) {
    let frame = zstd::bulk::compress(data, level).expect("libzstd compresses");
    let len = data.len();
    let calls = u32::try_from(BATCH_BYTES.div_ceil(len)).expect("calls per batch");
    let (out, rest) = decode(&frame, len, WINDOW).expect("the frame decodes");
    assert!(out == data && rest.is_empty(), "{row}");
    let alone = best(calls, || {
        decode(black_box(&frame), len, WINDOW).map(|(out, _)| out.len())
    });
    let mut decoder = Decoder::new();
    let kept = best(calls, || {
        (decoder.decode(black_box(&frame), len, WINDOW)).map(|(out, _)| out.len())
    });
    let libzstd = best(calls, || {
        zstd::bulk::decompress(black_box(&frame), len).map(|out| out.len())
    });
    println!(
        "{row:<24} {alone:>12.1} {kept:>12.1} {libzstd:>12.1} {:>7.3}",
        alone / libzstd
    );
}

fn best<T, E: std::fmt::Debug>(calls: u32, mut f: impl FnMut() -> Result<T, E>) -> f64 {
    let mut best = f64::INFINITY;
    for _ in 0..BATCHES {
        #[expect(clippy::disallowed_methods, reason = "the bench times the operation")]
        let start = Instant::now();
        for _ in 0..calls {
            black_box(f().expect("the frame decodes"));
        }
        best = best.min(start.elapsed().as_secs_f64() * 1e6 / f64::from(calls));
    }
    best
}

fn shaped(shape: usize, len: usize) -> Vec<u8> {
    let mut state = 0x9e37_79b9_7f4a_7c15_u64;
    let mut next = move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    #[expect(clippy::disallowed_methods, reason = "a length the bench chose")]
    let mut out: Vec<u8> = Vec::with_capacity(len + 128);
    while out.len() < len {
        let word = next();
        let pick = |n: usize| usize::try_from(word % n as u64).expect("below n");
        match shape {
            RECORDS => {
                out.extend(u32::try_from(out.len() / 12).unwrap_or(0).to_le_bytes());
                out.extend((word & 0xff_ffff).to_le_bytes());
            }
            TEXT => out.push(b"eeeeeettaaoinshrdlu \n"[pick(21)]),
            RAW => out.extend(word.to_le_bytes()),
            RLE => out.push(0x5a),
            LITERALS => out.extend(
                word.to_le_bytes()
                    .map(|byte| b"eeetaoin"[usize::from(byte % 8)]),
            ),
            _ if out.len() > 8 && pick(4) != 0 => {
                let reach = [16, 400, 100_000, 4 << 20][pick(4)].min(out.len());
                let back = 1 + pick(reach);
                for _ in 0..4 + pick(60) {
                    out.push(out[out.len() - back]);
                }
            }
            _ => out.extend(word.to_le_bytes()),
        }
    }
    out.truncate(len);
    out
}

#[expect(
    clippy::disallowed_types,
    reason = "a global allocator keeps its counts in statics"
)]
static LIVE: AtomicU64 = AtomicU64::new(0);
#[expect(
    clippy::disallowed_types,
    reason = "a global allocator keeps its counts in statics"
)]
static PEAK: AtomicU64 = AtomicU64::new(0);

struct Counting;

#[expect(
    unsafe_code,
    reason = "a global allocator is an unsafe trait; each method forwards to System"
)]
// SAFETY: every method forwards its arguments unchanged to `System`, which upholds
// `GlobalAlloc`'s contract; the counters only add and subtract.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        grow(layout.size() as u64);
        // SAFETY: the caller's contract for `alloc` is `System`'s.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        LIVE.fetch_sub(layout.size() as u64, Ordering::Relaxed);
        // SAFETY: `ptr` came from `alloc` or `realloc` above, so from `System`.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        LIVE.fetch_sub(layout.size() as u64, Ordering::Relaxed);
        grow(new_size as u64);
        // SAFETY: `ptr` came from `System`, and the caller's contract is `System`'s.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

fn grow(bytes: u64) {
    let live = LIVE.fetch_add(bytes, Ordering::Relaxed) + bytes;
    PEAK.fetch_max(live, Ordering::Relaxed);
}

#[global_allocator]
static GLOBAL: Counting = Counting;

fn heap_peak(call: impl FnOnce()) -> u64 {
    let before = LIVE.load(Ordering::Relaxed);
    PEAK.store(before, Ordering::Relaxed);
    call();
    PEAK.load(Ordering::Relaxed) - before
}
