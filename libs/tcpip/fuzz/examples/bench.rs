#![expect(
    clippy::cast_precision_loss,
    reason = "the report prints means and rates as floats"
)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

use tcpip::Config;
use tcpip_fuzz::link::LinkConfig;
use tcpip_fuzz::ours::Ours;
use tcpip_fuzz::smol::{Tuning, fork, vanilla};
use tcpip_fuzz::{Client, Link, Outcome, Server, Task, run};

struct Counting;

static LIVE: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);
const HEADER: usize = 16;

fn header(layout: Layout) -> Option<(Layout, usize)> {
    let offset = HEADER.max(layout.align());
    let size = layout.size().checked_add(offset)?;
    Some((
        Layout::from_size_align(size, layout.align().max(HEADER)).ok()?,
        offset,
    ))
}

#[expect(
    unsafe_code,
    reason = "a global allocator that tags each block with whether the client stack made it, for the memory rows"
)]
// SAFETY: each block is a `System` block `offset` bytes larger than asked, with a one-byte tag at its start; the caller gets the block past the tag.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let Some((outer, offset)) = header(layout) else {
            return std::ptr::null_mut();
        };
        // SAFETY: `outer` has a non-zero size.
        let base = unsafe { System.alloc(outer) };
        if base.is_null() {
            return base;
        }
        let client = tcpip_fuzz::in_client();
        // SAFETY: `base` holds at least `offset` bytes.
        unsafe { base.write(u8::from(client)) };
        if client {
            let live = LIVE.fetch_add(layout.size(), Ordering::Relaxed) + layout.size();
            PEAK.fetch_max(live, Ordering::Relaxed);
        }
        // SAFETY: `offset` is within the block.
        unsafe { base.add(offset) }
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        let Some((outer, offset)) = header(layout) else {
            return;
        };
        // SAFETY: `pointer` is `offset` bytes into a block from `alloc` with this layout.
        let base = unsafe { pointer.sub(offset) };
        // SAFETY: the tag byte was written by `alloc`.
        if unsafe { base.read() } == 1 {
            LIVE.fetch_sub(layout.size(), Ordering::Relaxed);
        }
        // SAFETY: `base` came from `System.alloc(outer)`.
        unsafe { System.dealloc(base, outer) }
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        let Some((outer, offset)) = header(layout) else {
            return std::ptr::null_mut();
        };
        let Some(outer_size) = size.checked_add(offset) else {
            return std::ptr::null_mut();
        };
        // SAFETY: `pointer` is `offset` bytes into a block from `alloc` with this layout.
        let base = unsafe { pointer.sub(offset) };
        // SAFETY: the tag byte was written by `alloc`.
        let client = unsafe { base.read() } == 1;
        // SAFETY: `base` came from `System.alloc(outer)`, and `outer_size` is non-zero.
        let moved = unsafe { System.realloc(base, outer, outer_size) };
        if moved.is_null() {
            return moved;
        }
        if client {
            let live = LIVE.load(Ordering::Relaxed);
            let during = if moved == base {
                live - layout.size() + size.max(layout.size())
            } else {
                live + size
            };
            PEAK.fetch_max(during, Ordering::Relaxed);
            LIVE.fetch_add(size, Ordering::Relaxed);
            LIVE.fetch_sub(layout.size(), Ordering::Relaxed);
        }
        // SAFETY: `offset` is within the block.
        unsafe { moved.add(offset) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Who {
    Ours(u32),
    Vanilla,
    Fork,
}

const WHO: [Who; 5] = [
    Who::Ours(128 * 1024),
    Who::Ours(64 * 1024),
    Who::Ours(512 * 1024),
    Who::Vanilla,
    Who::Fork,
];

fn label(who: Who) -> String {
    match who {
        Who::Ours(window) => format!("ours {}K", window / 1024),
        Who::Vanilla => "smoltcp 0.13.1 (Nym native)".into(),
        Who::Fork => "Nym fork (wasm)".into(),
    }
}

fn client(who: Who, task: &Task, seed: u64) -> Client {
    match who {
        Who::Ours(window) => {
            let config = Config {
                recv_window_bytes: window,
                ..Config::new()
            };
            Client::Ours(Box::new(Ours::new(task, config, 1280, seed)))
        }
        Who::Vanilla => Client::Vanilla(Box::new(vanilla::Host::client(
            task,
            Tuning::NYM_NATIVE,
            seed,
        ))),
        Who::Fork => Client::Fork(Box::new(fork::Host::client(task, Tuning::NYM_WASM, seed))),
    }
}

fn once(who: Who, task: Task, link: LinkConfig) -> (Outcome, usize) {
    let mut server = Server::Vanilla(Box::new(vanilla::Host::server(
        task,
        Tuning::NYM_NATIVE,
        link.seed,
    )));
    let base = LIVE.load(Ordering::Relaxed);
    PEAK.store(base, Ordering::Relaxed);
    let mut client = tcpip_fuzz::as_client(|| client(who, &task, link.seed ^ 0x55));
    let mut link = Link::new(link);
    let outcome = run(task, &mut client, &mut server, &mut link);
    let peak = PEAK.load(Ordering::Relaxed).saturating_sub(base);
    tcpip_fuzz::as_client(|| drop(client));
    (outcome, peak)
}

struct Row {
    client_packets: Vec<u64>,
    total_packets: Vec<u64>,
    done_ms: Vec<u64>,
    unfinished: u64,
    time: Duration,
    packets: u64,
    peak: usize,
}

fn median(values: &mut [u64]) -> u64 {
    values.sort_unstable();
    values.get(values.len() / 2).copied().unwrap_or(0)
}

fn mean(values: &[u64]) -> f64 {
    values.iter().sum::<u64>() as f64 / values.len().max(1) as f64
}

fn row(who: Who, bytes: usize, link: LinkConfig, seeds: u64) -> Row {
    let mut row = Row {
        client_packets: Vec::new(),
        total_packets: Vec::new(),
        done_ms: Vec::new(),
        unfinished: 0,
        time: Duration::ZERO,
        packets: 0,
        peak: 0,
    };
    for seed in 0..seeds {
        let task = Task::Download { bytes, seed };
        let (outcome, peak) = once(who, task, LinkConfig { seed, ..link });
        if outcome.done_ms.is_none() || !outcome.exact {
            if std::env::var_os("BENCH_DEBUG").is_some() {
                println!("{who:?} seed {seed}: {outcome:?}");
            }
            row.unfinished += 1;
            continue;
        }
        row.client_packets.push(outcome.client_packets);
        row.total_packets
            .push(outcome.client_packets + outcome.server_packets);
        row.done_ms.push(outcome.done_ms.unwrap_or(0));
        row.time += outcome.client_time;
        row.packets += outcome.client_packets + outcome.server_packets - outcome.client_lost;
        row.peak = row.peak.max(peak);
    }
    row
}

fn print(label: &str, who: Who, row: &mut Row) {
    let per_packet = row.time.as_nanos() as f64 / row.packets.max(1) as f64;
    println!(
        "{label:<38} {:<28} client packets mean {:>7.1}  all packets mean {:>7.1}  median done {:>6} ms  unfinished {:>3}  client CPU {:>6.0} ns/packet  peak heap {:>8} B",
        crate::label(who),
        mean(&row.client_packets),
        mean(&row.total_packets),
        median(&mut row.done_ms),
        row.unfinished,
        per_packet,
        row.peak
    );
}

fn idle_memory() {
    for who in WHO {
        let task = Task::Download { bytes: 0, seed: 0 };
        let base = LIVE.load(Ordering::Relaxed);
        let client = tcpip_fuzz::as_client(|| client(who, &task, 1));
        let live = LIVE.load(Ordering::Relaxed).saturating_sub(base);
        tcpip_fuzz::as_client(|| drop(client));
        println!(
            "{:<38} {:<28} heap after connect {live:>8} B",
            "one stream, connecting",
            label(who)
        );
    }
}

fn main() {
    let seeds: u64 = std::env::args()
        .nth(1)
        .map_or(200, |value| value.parse().expect("seeds"));
    idle_memory();
    let spec = LinkConfig {
        rtt_ms: 1_000,
        jitter_ms: 0,
        loss_per_mille: 20,
        pace_ms: 0,
        seed: 0,
    };
    let mixnet = LinkConfig {
        rtt_ms: 1_000,
        jitter_ms: 400,
        loss_per_mille: 20,
        pace_ms: 10,
        seed: 0,
    };
    let clean = LinkConfig {
        rtt_ms: 1_000,
        jitter_ms: 0,
        loss_per_mille: 0,
        pace_ms: 0,
        seed: 0,
    };
    for (label, link, bytes) in [
        ("100 KiB, 1 s RTT, 2% loss", spec, 100 * 1024),
        ("100 KiB, 1 s RTT +0-400 ms, 2%, paced", mixnet, 100 * 1024),
        ("1 MiB, 1 s RTT, no loss", clean, 1024 * 1024),
    ] {
        for who in WHO {
            let mut row = row(who, bytes, link, seeds);
            print(label, who, &mut row);
        }
    }
}
