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

const MATRIX_ENTRIES: u8 = 3;
const N: usize = 256;
const Q: u16 = 3329;
const SHAKE128_RATE: usize = 168;

type Op = Box<dyn FnMut()>;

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
        "sha3" => rustcrypto(op),
        "keccak" => keccak_crate(op),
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

fn xof_op(f: impl Fn(&[u8], &mut [u8]) + 'static) -> Op {
    let msg = message(64);
    Box::new(move || {
        let mut out = [0u8; 64];
        f(black_box(&msg), &mut out);
        black_box(out);
    })
}

fn keccak256_len(op: &str) -> Option<usize> {
    op.strip_prefix("keccak256-")?.parse().ok()
}

fn rejection_fill(coeffs: &mut [u16; N], filled: &mut usize, block: &[u8; SHAKE128_RATE]) {
    for b in block.as_chunks::<3>().0 {
        let d1 = u16::from(b[0]) | ((u16::from(b[1]) & 0x0f) << 8);
        let d2 = (u16::from(b[1]) >> 4) | (u16::from(b[2]) << 4);
        for d in [d1, d2] {
            if d < Q && *filled < N {
                coeffs[*filled] = d;
                *filled += 1;
            }
        }
    }
}

fn rho() -> [u8; 32] {
    message(32).try_into().expect("32 bytes")
}

fn matrix_op(mut entry: impl FnMut(&[u8; 34], &mut [u16; N]) + 'static) -> Op {
    let rho = rho();
    Box::new(move || {
        let mut coeffs = [0u16; N];
        for i in 0..MATRIX_ENTRIES {
            for j in 0..MATRIX_ENTRIES {
                let mut seed = [0u8; 34];
                seed[..32].copy_from_slice(&rho);
                seed[32] = j;
                seed[33] = i;
                entry(black_box(&seed), &mut coeffs);
                black_box(&coeffs);
            }
        }
    })
}

fn sample_with(mut squeeze: impl FnMut(&mut [u8; SHAKE128_RATE]), coeffs: &mut [u16; N]) {
    let mut filled = 0;
    let mut block = [0u8; SHAKE128_RATE];
    while filled < N {
        squeeze(&mut block);
        rejection_fill(coeffs, &mut filled, &block);
    }
}

fn kmac_inputs() -> ([u8; 32], Vec<u8>) {
    (message(32).try_into().expect("32 bytes"), message(64))
}

fn ours(op: &str) -> Option<Op> {
    use keccak_kmac as k;
    if let Some(len) = keccak256_len(op) {
        return Some(digest_op(len, k::keccak256));
    }
    if let Some(len) = op
        .strip_prefix("sha3-256-")
        .and_then(|len| len.parse().ok())
    {
        return Some(digest_op(len, k::sha3_256));
    }
    Some(match op {
        "perm" => {
            let mut s = [0u64; 25];
            Box::new(move || k::keccak_f1600(black_box(&mut s)))
        }
        "perm-portable" => {
            let mut s = [0u64; 25];
            Box::new(move || k::keccak_f1600_portable(black_box(&mut s)))
        }
        "perm-x2" => {
            let (mut a, mut b) = ([0u64; 25], [1u64; 25]);
            Box::new(move || k::x2::keccak_f1600_x2(black_box(&mut a), black_box(&mut b)))
        }
        "perm-x4" => {
            let mut s = [[0u64; 25], [1; 25], [2; 25], [3; 25]];
            Box::new(move || k::x4::keccak_f1600_x4(black_box(&mut s)))
        }
        "shake128-matrix" => matrix_op(|seed, coeffs| {
            let mut xof = k::Shake128::new();
            xof.update(seed);
            let mut reader = xof.finalize();
            sample_with(|block| reader.squeeze_block(block), coeffs);
        }),
        "shake128-matrix-x2" => matrix_x2_op(),
        "shake256-64" => xof_op(k::shake256),
        "cshake256" => xof_op(|msg, out| k::cshake256(msg, b"", b"customization", out)),
        "kmacxof256" => {
            let (key, _) = kmac_inputs();
            xof_op(move |msg, out| k::kmacxof256(&key, msg, b"", out))
        }
        "kmac256" => {
            let (key, msg) = kmac_inputs();
            Box::new(move || {
                let mut out = [0u8; 32];
                k::kmac256(black_box(&key), black_box(&msg), b"", &mut out);
                black_box(out);
            })
        }
        _ => return None,
    })
}

fn matrix_x2_op() -> Op {
    use keccak_kmac as k;
    let rho = rho();
    Box::new(move || {
        let mut coeffs = [[0u16; N]; 2];
        let mut seeds = [[0u8; 34]; 9];
        for (index, seed) in seeds.iter_mut().enumerate() {
            let index = u8::try_from(index).expect("below 9");
            seed[..32].copy_from_slice(&rho);
            seed[32] = index % MATRIX_ENTRIES;
            seed[33] = index / MATRIX_ENTRIES;
        }
        for pair in seeds.chunks(2) {
            if let [a, b] = pair {
                let mut xof = k::x2::SpongeX2::<SHAKE128_RATE>::absorb_final(
                    [black_box(a), black_box(b)],
                    k::Domain::SHAKE,
                );
                let mut filled = [0usize; 2];
                let mut blocks = [[0u8; SHAKE128_RATE]; 2];
                while filled[0] < N || filled[1] < N {
                    let [b0, b1] = &mut blocks;
                    xof.squeeze_blocks(b0, b1);
                    let [c0, c1] = &mut coeffs;
                    rejection_fill(c0, &mut filled[0], b0);
                    rejection_fill(c1, &mut filled[1], b1);
                }
            } else {
                let mut xof = k::Shake128::new();
                xof.update(black_box(&pair[0]));
                let mut reader = xof.finalize();
                sample_with(|block| reader.squeeze_block(block), &mut coeffs[0]);
            }
            black_box(&coeffs);
        }
    })
}

fn rustcrypto(op: &str) -> Option<Op> {
    use sha3::Digest as _;
    use shake::{ExtendableOutput as _, Update as _, XofReader as _};
    if let Some(len) = keccak256_len(op) {
        return Some(digest_op(len, |m| sha3::Keccak256::digest(m).into()));
    }
    Some(match op {
        "shake128-matrix" => matrix_op(|seed, coeffs| {
            let mut xof = shake::Shake128::default();
            xof.update(seed);
            let mut reader = xof.finalize_xof();
            sample_with(|block| reader.read(block), coeffs);
        }),
        _ => return None,
    })
}

fn keccak_crate(op: &str) -> Option<Op> {
    Some(match op {
        "perm" => {
            let mut s = [0u64; 25];
            let backend = keccak::Keccak::new();
            Box::new(move || backend.with_f1600(|f| f(black_box(&mut s))))
        }
        _ => return None,
    })
}
