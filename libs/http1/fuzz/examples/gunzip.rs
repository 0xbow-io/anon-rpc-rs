#![expect(
    clippy::disallowed_types,
    reason = "the global allocator is process-wide, so its counters are too"
)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::hint::black_box;
use std::io::Read;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use flate2::read::MultiGzDecoder;
use http1::{DECODED_PER_WIRE_MAX, DECODED_STEP_BYTES_MAX, Gunzip};

const USAGE: &str = "usage: gunzip <body.gz> [ours|theirs <iterations>]";
const PIECE_BYTES: usize = 16 << 10;
const ROUNDS: u32 = 41;

struct Counting;

static LIVE: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);

#[expect(
    unsafe_code,
    reason = "a counting allocator measures the decoders' peak heap"
)]
// SAFETY: every call goes to the system allocator with the caller's layout and pointer.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let live = LIVE.fetch_add(layout.size(), Ordering::Relaxed) + layout.size();
        PEAK.fetch_max(live, Ordering::Relaxed);
        // SAFETY: the caller's layout goes to the system allocator unchanged.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        LIVE.fetch_sub(layout.size(), Ordering::Relaxed);
        // SAFETY: the pointer came from `alloc` with this layout.
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

fn ours(body: &[u8]) -> usize {
    let mut gunzip = Gunzip::new(DECODED_PER_WIRE_MAX);
    let mut total = 0;
    for piece in body.chunks(PIECE_BYTES) {
        let mut input = piece;
        while !input.is_empty() {
            let mut out = Vec::new();
            gunzip
                .decode(&mut input, &mut out)
                .expect("the body decodes");
            assert!(out.len() <= DECODED_STEP_BYTES_MAX);
            total += black_box(out).len();
        }
    }
    gunzip.finish().expect("the body ends");
    total
}

struct Pieces<'a>(std::slice::Chunks<'a, u8>, &'a [u8]);

impl Read for Pieces<'_> {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        if self.1.is_empty() {
            self.1 = self.0.next().unwrap_or_default();
        }
        let count = buf.len().min(self.1.len());
        buf[..count].copy_from_slice(&self.1[..count]);
        self.1 = &self.1[count..];
        Ok(count)
    }
}

fn theirs(body: &[u8]) -> usize {
    let mut decoder = MultiGzDecoder::new(Pieces(body.chunks(PIECE_BYTES), &[]));
    let mut total = 0;
    loop {
        let mut out = vec![0; DECODED_STEP_BYTES_MAX];
        let read = decoder.read(&mut out).expect("the body decodes");
        if read == 0 {
            return total;
        }
        out.truncate(read);
        total += black_box(out).len();
    }
}

fn peak(run: fn(&[u8]) -> usize, body: &[u8]) -> (usize, usize) {
    let before = LIVE.load(Ordering::Relaxed);
    PEAK.store(before, Ordering::Relaxed);
    let total = run(body);
    (total, PEAK.load(Ordering::Relaxed) - before)
}

#[expect(
    clippy::disallowed_methods,
    reason = "the benchmark measures wall time"
)]
fn best(run: fn(&[u8]) -> usize, body: &[u8]) -> Duration {
    let mut best = Duration::MAX;
    for _ in 0..ROUNDS {
        let start = Instant::now();
        black_box(run(black_box(body)));
        best = best.min(start.elapsed());
    }
    best
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let body = std::fs::read(args.get(1).expect(USAGE)).expect("the body");
    if let [_, _, decoder, iterations] = args.as_slice() {
        let run = if decoder == "ours" { ours } else { theirs };
        for _ in 0..iterations.parse::<u32>().expect(USAGE) {
            black_box(run(black_box(&body)));
        }
        return;
    }
    let (ours_total, ours_peak) = peak(ours, &body);
    let (theirs_total, theirs_peak) = peak(theirs, &body);
    assert_eq!(ours_total, theirs_total, "both decode the same length");
    println!(
        "{} encoded bytes, {ours_total} decoded, pieces of {PIECE_BYTES}",
        body.len()
    );
    for (name, run, peak) in [
        ("http1 Gunzip", ours as fn(&[u8]) -> usize, ours_peak),
        ("flate2 MultiGzDecoder", theirs, theirs_peak),
    ] {
        let time = best(run, &body);
        println!(
            "  {name:<22} best {:>8.1} us  peak heap {peak} bytes",
            time.as_secs_f64() * 1e6
        );
    }
}
