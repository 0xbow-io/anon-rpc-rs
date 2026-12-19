use std::alloc::{GlobalAlloc, Layout, System};
use std::hint::black_box;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

struct Counting;

static CURRENT: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);

// SAFETY: every call forwards to the system allocator with the caller's layout and pointer, and
// only adds atomic counters around it.
#[expect(unsafe_code, reason = "a global allocator is an unsafe trait")]
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let now = CURRENT.fetch_add(layout.size(), Ordering::Relaxed) + layout.size();
        PEAK.fetch_max(now, Ordering::Relaxed);
        // SAFETY: the caller's contract for `alloc` is the system allocator's.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        CURRENT.fetch_sub(layout.size(), Ordering::Relaxed);
        // SAFETY: `ptr` came from `alloc` above with this layout.
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

type Op = Box<dyn FnMut()>;
type KmacFn = fn(&[u8], &[u8], &[u8], &mut [u8]);

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [imp, op, iters] = args.as_slice() else {
        panic!("usage: keccak-ops <impl> <op> <iters>");
    };
    let iters: usize = iters.parse().expect("iters is a number");
    let mut run = select(imp, op).unwrap_or_else(|| panic!("no op {op} for {imp}"));
    PEAK.store(CURRENT.load(Ordering::Relaxed), Ordering::Relaxed);
    let base = CURRENT.load(Ordering::Relaxed);
    let start = Instant::now();
    for _ in 0..iters {
        run();
    }
    let elapsed = start.elapsed().as_nanos();
    println!("heap_peak_bytes {}", PEAK.load(Ordering::Relaxed) - base);
    if iters > 0 {
        println!("wall_ns_per_op {}", elapsed / iters as u128);
    }
}

fn select(imp: &str, op: &str) -> Option<Op> {
    match imp {
        "ours" => ours(op),
        "tiny" => tiny(op),
        "p3" => p3(op),
        _ => None,
    }
}

fn message(len: usize) -> Vec<u8> {
    (0..len)
        .map(|i| u8::try_from((i * 151 + 17) % 256).expect("below 256"))
        .collect()
}

fn digest_op(len: usize, f: fn(&[u8]) -> [u8; 32]) -> Op {
    let msg = message(len);
    Box::new(move || {
        black_box(f(black_box(&msg)));
    })
}

fn keccak256_len(op: &str) -> Option<usize> {
    op.strip_prefix("keccak256-")?.parse().ok()
}

fn kmac_op(op: &str) -> Option<(u16, usize)> {
    let (level, key_len) = op.strip_prefix("kmac")?.split_once('-')?;
    Some((level.parse().ok()?, key_len.parse().ok()?))
}

fn ours(op: &str) -> Option<Op> {
    use keccak_kmac as k;
    if let Some(len) = keccak256_len(op) {
        return Some(digest_op(len, k::keccak256));
    }
    if let Some((level, key_len)) = kmac_op(op) {
        let (key, msg) = (message(key_len), message(64));
        let kmac: KmacFn = match level {
            128 => k::kmac128,
            256 => k::kmac256,
            _ => return None,
        };
        return Some(Box::new(move || {
            let mut out = [0u8; 32];
            kmac(black_box(&key), black_box(&msg), b"", &mut out);
            black_box(out);
        }));
    }
    Some(match op {
        "kmacnew256" => {
            let key = message(32);
            Box::new(move || {
                black_box(k::Kmac256::new(black_box(&key), b""));
            })
        }
        "perm" => {
            let mut s = [0u64; 25];
            Box::new(move || k::keccak_f1600(black_box(&mut s)))
        }
        "perm-x2" => {
            let (mut a, mut b) = ([0u64; 25], [1u64; 25]);
            Box::new(move || k::x2::keccak_f1600_x2(black_box(&mut a), black_box(&mut b)))
        }
        _ => return None,
    })
}

fn tiny(op: &str) -> Option<Op> {
    use tiny_keccak::{Hasher as _, Keccak, Kmac};
    if let Some(len) = keccak256_len(op) {
        return Some(digest_op(len, |m| {
            let mut out = [0u8; 32];
            let mut hasher = Keccak::v256();
            hasher.update(m);
            hasher.finalize(&mut out);
            out
        }));
    }
    if let Some((level, key_len)) = kmac_op(op) {
        let (key, msg) = (message(key_len), message(64));
        let new: fn(&[u8], &[u8]) -> Kmac = match level {
            128 => Kmac::v128,
            256 => Kmac::v256,
            _ => return None,
        };
        return Some(Box::new(move || {
            let mut out = [0u8; 32];
            let mut kmac = new(black_box(&key), b"");
            kmac.update(black_box(&msg));
            kmac.finalize(&mut out);
            black_box(out);
        }));
    }
    Some(match op {
        "kmacnew256" => {
            let key = message(32);
            Box::new(move || {
                black_box(Kmac::v256(black_box(&key), b""));
            })
        }
        "perm" => {
            let mut s = [0u64; 25];
            Box::new(move || tiny_keccak::keccakf(black_box(&mut s)))
        }
        _ => return None,
    })
}

#[cfg(any(
    all(target_arch = "aarch64", target_feature = "sha3"),
    all(target_arch = "wasm32", target_feature = "simd128")
))]
fn p3(op: &str) -> Option<Op> {
    use p3_symmetric::Permutation as _;
    Some(match op {
        "perm-x2" => {
            let mut s = [[0u64, 1u64]; 25];
            Box::new(move || p3_keccak::KeccakF.permute_mut(black_box(&mut s)))
        }
        _ => return None,
    })
}

#[cfg(not(any(
    all(target_arch = "aarch64", target_feature = "sha3"),
    all(target_arch = "wasm32", target_feature = "simd128")
)))]
fn p3(_op: &str) -> Option<Op> {
    None
}
