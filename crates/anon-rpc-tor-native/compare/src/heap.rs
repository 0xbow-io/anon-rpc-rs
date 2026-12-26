#![expect(
    unsafe_code,
    reason = "a global allocator is the only way to count the heap, and the heap-count feature that builds this module is off unless a measurement asks for it"
)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::backtrace::Backtrace;
use std::cell::Cell;
use std::collections::BTreeMap;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

const TRACED_MIN: usize = 16 * 1024;
const SITES_SHOWN: usize = 24;
const SITE_LEN_MAX: usize = 160;
const CRATES: [&str; 9] = [
    "anon_rpc_tor",
    "tls_stream",
    "poll_loop",
    "channel::",
    "tor_",
    "arti_client",
    "rustls",
    "tokio",
    "anon_rpc_tor_native_compare",
];

static LIVE: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);
static TRACED: Mutex<BTreeMap<usize, (usize, String)>> = Mutex::new(BTreeMap::new());
static AT_PEAK: Mutex<(usize, Vec<(usize, String)>)> = Mutex::new((0, Vec::new()));
const PEAK_STEP: usize = 256 * 1024;

thread_local! {
    static INSIDE: Cell<bool> = const { Cell::new(false) };
}

pub(crate) struct Counting;

#[global_allocator]
static COUNTING: Counting = Counting;

fn guarded(work: impl FnOnce()) {
    let _ = INSIDE.try_with(|inside| {
        if inside.replace(true) {
            return;
        }
        work();
        inside.set(false);
    });
}

fn site() -> String {
    let text = Backtrace::force_capture().to_string();
    text.lines()
        .map(str::trim)
        .filter(|line| !line.starts_with("at ") && !line.contains("::heap::"))
        .map(|line| line.split_once(": ").map_or(line, |(_, symbol)| symbol))
        .find(|symbol| CRATES.iter().any(|name| symbol.contains(name)))
        .map_or_else(
            || String::from("other"),
            |symbol| {
                let skip = symbol.chars().count().saturating_sub(SITE_LEN_MAX);
                symbol.chars().skip(skip).collect()
            },
        )
}

fn traced_in(address: usize, size: usize) {
    if size < TRACED_MIN {
        return;
    }
    guarded(|| {
        let site = site();
        if let Ok(mut traced) = TRACED.lock() {
            traced.insert(address, (size, site));
            let live = LIVE.load(Ordering::Relaxed);
            if let Ok(mut at_peak) = AT_PEAK.lock()
                && live > at_peak.0 + PEAK_STEP
            {
                *at_peak = (live, traced.values().cloned().collect());
            }
        }
    });
}

fn traced_out(address: usize, size: usize) {
    if size < TRACED_MIN {
        return;
    }
    guarded(|| {
        if let Ok(mut traced) = TRACED.lock() {
            traced.remove(&address);
        }
    });
}

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: the caller's layout passes through to the system allocator unchanged.
        let pointer = unsafe { System.alloc(layout) };
        if !pointer.is_null() {
            let live = LIVE.fetch_add(layout.size(), Ordering::Relaxed) + layout.size();
            PEAK.fetch_max(live, Ordering::Relaxed);
            traced_in(pointer.addr(), layout.size());
        }
        pointer
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        // SAFETY: the caller's layout passes through to the system allocator unchanged.
        let pointer = unsafe { System.alloc_zeroed(layout) };
        if !pointer.is_null() {
            let live = LIVE.fetch_add(layout.size(), Ordering::Relaxed) + layout.size();
            PEAK.fetch_max(live, Ordering::Relaxed);
            traced_in(pointer.addr(), layout.size());
        }
        pointer
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        traced_out(pointer.addr(), layout.size());
        LIVE.fetch_sub(layout.size(), Ordering::Relaxed);
        // SAFETY: the pointer came from this allocator with this layout, as the caller promises.
        unsafe { System.dealloc(pointer, layout) };
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let old_address = pointer.addr();
        // SAFETY: the pointer, layout and size pass through as the caller promised them.
        let moved = unsafe { System.realloc(pointer, layout, new_size) };
        if !moved.is_null() {
            traced_out(old_address, layout.size());
            LIVE.fetch_sub(layout.size(), Ordering::Relaxed);
            let live = LIVE.fetch_add(new_size, Ordering::Relaxed) + new_size;
            PEAK.fetch_max(live, Ordering::Relaxed);
            traced_in(moved.addr(), new_size);
        }
        moved
    }
}

pub(crate) fn report(phase: &str) {
    guarded(|| {
        let live = LIVE.load(Ordering::Relaxed);
        let Ok(traced) = TRACED.lock() else {
            return;
        };
        let mut by_site: BTreeMap<&str, (usize, usize)> = BTreeMap::new();
        for (size, site) in traced.values() {
            let entry = by_site.entry(site.as_str()).or_default();
            entry.0 += size;
            entry.1 += 1;
        }
        let traced_bytes: usize = by_site.values().map(|(bytes, _)| bytes).sum();
        let peak = PEAK.load(Ordering::Relaxed);
        eprintln!("heap {phase} live_bytes={live} peak_bytes={peak} traced_bytes={traced_bytes}");
        let mut sites: Vec<_> = by_site.into_iter().collect();
        sites.sort_by_key(|(_, (bytes, _))| std::cmp::Reverse(*bytes));
        for (site, (bytes, count)) in sites.into_iter().take(SITES_SHOWN) {
            eprintln!("heap {phase} site bytes={bytes} count={count} {site}");
        }
        if let Ok(at_peak) = AT_PEAK.lock() {
            let mut by_site: BTreeMap<&str, usize> = BTreeMap::new();
            for (size, site) in &at_peak.1 {
                *by_site.entry(site.as_str()).or_default() += size;
            }
            for (site, bytes) in by_site {
                eprintln!(
                    "heap {phase} at-peak live={} bytes={bytes} {site}",
                    at_peak.0
                );
            }
        }
    });
}
