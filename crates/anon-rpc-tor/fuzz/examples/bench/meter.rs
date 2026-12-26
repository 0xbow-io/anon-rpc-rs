#![expect(
    clippy::disallowed_types,
    clippy::disallowed_methods,
    reason = "a benchmark reads the clock, and its allocator counts across threads"
)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::hint::black_box;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

static ALLOCATIONS: AtomicU64 = AtomicU64::new(0);
static LIVE_BYTES: AtomicU64 = AtomicU64::new(0);
static PEAK_BYTES: AtomicU64 = AtomicU64::new(0);

struct Counting;

fn grew(bytes: u64) {
    let live = LIVE_BYTES.fetch_add(bytes, Ordering::Relaxed) + bytes;
    PEAK_BYTES.fetch_max(live, Ordering::Relaxed);
}

#[expect(
    unsafe_code,
    reason = "a global allocator is an unsafe trait; each method forwards to System"
)]
// SAFETY: every method forwards its arguments unchanged to `System`, which upholds
// `GlobalAlloc`'s contract; the counters only add and subtract.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
        grew(layout.size() as u64);
        // SAFETY: the caller's contract for `alloc` is `System`'s.
        unsafe { System.alloc(layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
        grew(layout.size() as u64);
        // SAFETY: the caller's contract for `alloc_zeroed` is `System`'s.
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        LIVE_BYTES.fetch_sub(layout.size() as u64, Ordering::Relaxed);
        // SAFETY: `ptr` came from this allocator, so from `System`, with `layout`.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
        LIVE_BYTES.fetch_sub(layout.size() as u64, Ordering::Relaxed);
        grew(new_size as u64);
        // SAFETY: `ptr` came from `System`, and the caller's contract is `System`'s.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static GLOBAL: Counting = Counting;

pub struct Stat {
    pub median_ns: f64,
    pub spread: f64,
    pub allocs_per_op: f64,
    pub peak_bytes: u64,
}

pub struct Meter {
    pub samples: usize,
    pub sample_ns: u128,
    pub filter: Option<String>,
    pub count: Option<(String, u64)>,
}

#[expect(
    clippy::cast_precision_loss,
    reason = "a mean of a timing needs no more than f64"
)]
fn per_call_ns(run: &mut dyn FnMut(), calls: u64) -> f64 {
    let start = Instant::now();
    for _ in 0..calls {
        run();
    }
    start.elapsed().as_nanos() as f64 / calls as f64
}

fn calibrate(run: &mut dyn FnMut(), sample_ns: u128) -> u64 {
    let mut calls = 1u64;
    loop {
        let start = Instant::now();
        for _ in 0..calls {
            run();
        }
        if start.elapsed().as_nanos() * 4 >= sample_ns || calls >= 1 << 30 {
            return (calls * 4).max(1);
        }
        calls *= 2;
    }
}

fn heap(run: &mut dyn FnMut()) -> (u64, u64) {
    let allocations = ALLOCATIONS.load(Ordering::Relaxed);
    let live = LIVE_BYTES.load(Ordering::Relaxed);
    PEAK_BYTES.store(live, Ordering::Relaxed);
    run();
    (
        ALLOCATIONS.load(Ordering::Relaxed) - allocations,
        PEAK_BYTES.load(Ordering::Relaxed) - live,
    )
}

#[expect(
    clippy::cast_precision_loss,
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    reason = "a quantile's index is a small non-negative count"
)]
fn median(values: &mut [f64]) -> (f64, f64) {
    values.sort_by(f64::total_cmp);
    let at = |q: f64| values[((values.len() - 1) as f64 * q).round() as usize];
    let mid = at(0.5);
    (mid, (at(0.75) - at(0.25)) / mid)
}

impl Meter {
    pub fn wants(&self, name: &str) -> bool {
        self.filter.as_deref().is_none_or(|f| name.contains(f))
    }

    #[expect(clippy::cast_precision_loss, reason = "op counts are small")]
    pub fn compare(&self, name: &str, ops: u64, runs: &mut [(&str, &mut dyn FnMut())]) {
        if !self.wants(name) {
            return;
        }
        if let Some((label, calls)) = &self.count {
            for (_, run) in runs.iter_mut().filter(|(run_label, _)| run_label == label) {
                for _ in 0..*calls {
                    run();
                }
            }
            return;
        }
        let calls: Vec<u64> = runs
            .iter_mut()
            .map(|(_, run)| calibrate(*run, self.sample_ns))
            .collect();
        let mut times = vec![Vec::with_capacity(self.samples); runs.len()];
        for _ in 0..self.samples {
            for ((_, run), (calls, times)) in runs.iter_mut().zip(calls.iter().zip(&mut times)) {
                times.push(per_call_ns(*run, *calls) / ops as f64);
            }
        }
        for ((label, run), times) in runs.iter_mut().zip(&mut times) {
            let (allocs, peak) = heap(*run);
            let (median_ns, spread) = median(times);
            report(
                name,
                label,
                ops,
                &Stat {
                    median_ns,
                    spread,
                    allocs_per_op: allocs as f64 / ops as f64,
                    peak_bytes: peak,
                },
            );
        }
    }
}

fn report(name: &str, label: &str, ops: u64, stat: &Stat) {
    println!(
        "{name:<34} {label:<8} {:>12.1} ns/op  iqr {:>5.1}%  allocs/op {:>7.2}  peak {:>8} B  ({ops} op/call)",
        stat.median_ns,
        stat.spread * 100.0,
        stat.allocs_per_op,
        stat.peak_bytes,
    );
}

pub fn keep<T>(value: T) -> T {
    black_box(value)
}

#[cfg(kani)]
#[expect(unsafe_code, reason = "the proofs call the allocator's unsafe methods")]
mod proofs {
    use super::{Counting, GlobalAlloc, Layout, heap};

    const SIZE_MAX: usize = 16;

    fn layout() -> Layout {
        let (size, shift): (usize, u32) = (kani::any(), kani::any());
        kani::assume(size >= 1 && size <= SIZE_MAX && shift <= 4);
        Layout::from_size_align(size, 1 << shift).expect("a small layout is valid")
    }

    #[kani::proof]
    fn an_allocation_holds_its_layout_and_peaks_at_its_size() {
        let layout = layout();
        let (at, zeroed): (usize, bool) = (kani::any(), kani::any());
        kani::assume(at < layout.size());
        let (allocations, peak) = heap(&mut || {
            let ptr = if zeroed {
                // SAFETY: the layout's size is nonzero.
                unsafe { Counting.alloc_zeroed(layout) }
            } else {
                // SAFETY: the layout's size is nonzero.
                unsafe { Counting.alloc(layout) }
            };
            if ptr.is_null() {
                return;
            }
            assert!(ptr.addr() % layout.align() == 0);
            // SAFETY: `at` is below the size allocated at `ptr`.
            let slot = unsafe { ptr.add(at) };
            if zeroed {
                // SAFETY: `slot` lies inside the live allocation, which `alloc_zeroed` initialized.
                assert!(unsafe { slot.read() } == 0);
            }
            // SAFETY: `slot` lies inside the live allocation.
            unsafe { slot.write(0xa5) };
            // SAFETY: `slot` lies inside the live allocation and was just written.
            assert!(unsafe { slot.read() } == 0xa5);
            // SAFETY: `ptr` came from `alloc` or `alloc_zeroed` with `layout`.
            unsafe { Counting.dealloc(ptr, layout) };
        });
        assert!(allocations == 1 && peak == layout.size() as u64);
        kani::cover!(zeroed);
    }

    #[kani::proof]
    #[kani::unwind(18)]
    fn a_reallocation_keeps_its_octets_and_peaks_at_its_growth() {
        let layout = layout();
        let (new_size, at, last): (usize, usize, usize) = (kani::any(), kani::any(), kani::any());
        kani::assume(new_size >= 1 && new_size <= SIZE_MAX);
        kani::assume(at < layout.size() && at < new_size && last < new_size);
        // SAFETY: the layout's size is nonzero.
        let ptr = unsafe { Counting.alloc(layout) };
        kani::assume(!ptr.is_null());
        let octet: u8 = kani::any();
        // SAFETY: `at` is below the size allocated at `ptr`.
        let slot = unsafe { ptr.add(at) };
        // SAFETY: `slot` lies inside the live allocation.
        unsafe { slot.write(octet) };
        let mut moved = std::ptr::null_mut();
        let (allocations, peak) = heap(&mut || {
            // SAFETY: `ptr` came from `alloc` with `layout`, and the new size is nonzero.
            moved = unsafe { Counting.realloc(ptr, layout, new_size) };
        });
        assert!(allocations == 1 && peak == new_size.saturating_sub(layout.size()) as u64);
        kani::assume(!moved.is_null());
        // SAFETY: `at` is below the new size of the allocation at `moved`.
        let kept = unsafe { moved.add(at) };
        // SAFETY: `kept` lies inside the live allocation, and `realloc` kept the common prefix.
        assert!(unsafe { kept.read() } == octet);
        // SAFETY: `last` is below the new size of the allocation at `moved`.
        let end = unsafe { moved.add(last) };
        // SAFETY: `end` lies inside the live allocation.
        unsafe { end.write(0xa5) };
        // SAFETY: the new size is nonzero and the alignment is the old, valid one.
        let grown = unsafe { Layout::from_size_align_unchecked(new_size, layout.align()) };
        // SAFETY: `moved` came from `realloc` with `grown`'s size and alignment.
        unsafe { Counting.dealloc(moved, grown) };
        kani::cover!(new_size > layout.size());
        kani::cover!(new_size < layout.size());
    }
}
