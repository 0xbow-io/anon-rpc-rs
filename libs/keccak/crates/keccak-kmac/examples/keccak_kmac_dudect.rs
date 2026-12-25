use std::fmt::Write as _;
use std::hint::black_box;
use std::time::Instant;

use keccak_kmac::{
    State, keccak_f1600, keccak_f1600_portable, kmac256, sha3_512, shake256, x2, x4,
};

const THRESHOLD: f64 = 4.5;
const POOL: usize = 64;
const DEFAULT_SAMPLES: usize = 5_000_000;
const PRF_OUT: usize = 128;
const PRF_SEED: usize = 33;
const KEY: usize = 32;
const MESSAGE: [u8; 64] = [0x5a; 64];

struct SplitMix(u64);

impl SplitMix {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn array<const N: usize>(&mut self) -> [u8; N] {
        let mut out = [0u8; N];
        for chunk in out.chunks_mut(8) {
            let v = self.next().to_le_bytes();
            chunk.copy_from_slice(&v[..chunk.len()]);
        }
        out
    }

    fn state(&mut self) -> State {
        core::array::from_fn(|_| self.next())
    }
}

#[inline(never)]
fn probe_kmac256(key: &[u8; KEY], out: &mut [u8; 32]) {
    kmac256(key, &MESSAGE, b"", out);
}

#[inline(never)]
fn probe_shake256(seed: &[u8; PRF_SEED], out: &mut [u8; PRF_OUT]) {
    shake256(seed, out);
}

#[inline(never)]
fn probe_sha3_512(seed: &[u8; PRF_SEED]) -> [u8; 64] {
    sha3_512(seed)
}

#[inline(never)]
fn probe_f1600(state: &mut State) {
    keccak_f1600(state);
}

#[inline(never)]
fn probe_f1600_portable(state: &mut State) {
    keccak_f1600_portable(state);
}

#[inline(never)]
fn probe_f1600_x2(a: &mut State, b: &mut State) {
    x2::keccak_f1600_x2(a, b);
}

#[inline(never)]
fn probe_f1600_x4(states: &mut [State; 4]) {
    x4::keccak_f1600_x4(states);
}

fn count(n: usize) -> f64 {
    f64::from(u32::try_from(n).expect("sample counts fit in u32"))
}

fn welch_t(a: &[f64], b: &[f64]) -> f64 {
    if a.len() < 2 || b.len() < 2 {
        return 0.0;
    }
    let stats = |x: &[f64]| {
        let n = count(x.len());
        let mean = x.iter().sum::<f64>() / n;
        let var = x.iter().map(|v| (v - mean).powi(2)).sum::<f64>() / (n - 1.0);
        (n, mean, var)
    };
    let (na, ma, va) = stats(a);
    let (nb, mb, vb) = stats(b);
    (ma - mb) / (va / na + vb / nb).sqrt()
}

fn run(name: &str, samples: usize, rng: &mut SplitMix, mut op: impl FnMut(usize, usize)) -> f64 {
    #[expect(
        clippy::disallowed_methods,
        reason = "the sample count the person running the test chose"
    )]
    let mut times = [
        Vec::with_capacity(samples / 2),
        Vec::with_capacity(samples / 2),
    ];
    for i in 0..samples.min(1000) {
        op(i % 2, i % POOL);
    }
    for _ in 0..samples {
        let r = rng.next();
        let class = usize::from(r & 1 == 1);
        let index = usize::try_from((r >> 8) % POOL as u64).expect("below POOL");
        #[expect(clippy::disallowed_methods, reason = "dudect times the operation")]
        let start = Instant::now();
        op(class, index);
        let elapsed = u32::try_from(start.elapsed().as_nanos()).unwrap_or(u32::MAX);
        times[class].push(f64::from(elapsed));
    }
    let mut pooled: Vec<f64> = times[0].iter().chain(times[1].iter()).copied().collect();
    pooled.sort_by(f64::total_cmp);
    let mut worst = welch_t(&times[0], &times[1]);
    let mut line = format!("{name:<44} raw t = {worst:>7.2}");
    for pct in [50, 75, 90, 99] {
        let cut = pooled[(pooled.len() - 1) * pct / 100];
        let a: Vec<f64> = times[0].iter().copied().filter(|&t| t <= cut).collect();
        let b: Vec<f64> = times[1].iter().copied().filter(|&t| t <= cut).collect();
        let t = welch_t(&a, &b);
        let _ = write!(line, "  p{pct} t = {t:>7.2}");
        if t.abs() > worst.abs() {
            worst = t;
        }
    }
    let verdict = if worst.abs() > THRESHOLD {
        "LEAK?"
    } else {
        "ok"
    };
    println!("{line}  max |t| = {:.2} {verdict}", worst.abs());
    worst.abs()
}

fn classes<T: Clone>(fixed: T, mut random: impl FnMut() -> T) -> [Vec<T>; 2] {
    [vec![fixed; POOL], (0..POOL).map(|_| random()).collect()]
}

fn hash_tests(samples: usize, rng: &mut SplitMix) -> f64 {
    let keys = classes(rng.array::<KEY>(), || rng.array());
    let mut worst = run("kmac256: fixed vs random key", samples, rng, |c, i| {
        let mut out = [0u8; 32];
        probe_kmac256(black_box(&keys[c][i]), &mut out);
        black_box(out);
    });
    let seeds = classes(rng.array::<PRF_SEED>(), || rng.array());
    worst = worst.max(run(
        "shake256 PRF: fixed vs random seed",
        samples,
        rng,
        |c, i| {
            let mut out = [0u8; PRF_OUT];
            probe_shake256(black_box(&seeds[c][i]), &mut out);
            black_box(out);
        },
    ));
    worst.max(run(
        "sha3-512 G: fixed vs random seed",
        samples,
        rng,
        |c, i| {
            black_box(probe_sha3_512(black_box(&seeds[c][i])));
        },
    ))
}

fn permutation_tests(samples: usize, rng: &mut SplitMix) -> f64 {
    let states = classes(rng.state(), || rng.state());
    let mut worst = run(
        "keccak-f1600: fixed vs random state",
        samples,
        rng,
        |c, i| {
            let mut s = states[c][i];
            probe_f1600(black_box(&mut s));
            black_box(s);
        },
    );
    worst = worst.max(run(
        "keccak-f1600 portable: fixed vs random",
        samples,
        rng,
        |c, i| {
            let mut s = states[c][i];
            probe_f1600_portable(black_box(&mut s));
            black_box(s);
        },
    ));
    worst = worst.max(run(
        "keccak-f1600 x2: fixed vs random states",
        samples,
        rng,
        |c, i| {
            let (mut a, mut b) = (states[c][i], states[c][(i + 1) % POOL]);
            probe_f1600_x2(black_box(&mut a), black_box(&mut b));
            black_box((a, b));
        },
    ));
    worst.max(run(
        "keccak-f1600 x4: fixed vs random states",
        samples,
        rng,
        |c, i| {
            let mut four: [State; 4] = core::array::from_fn(|k| states[c][(i + k) % POOL]);
            probe_f1600_x4(black_box(&mut four));
            black_box(four);
        },
    ))
}

fn control(samples: usize, rng: &mut SplitMix) {
    let a = vec![7u8; 1 << 14];
    let same = a.clone();
    let mut differs = a.clone();
    differs[0] ^= 1;
    let t = run(
        "control: early-exit == (must show a leak)",
        samples,
        rng,
        |c, _| {
            let other = if c == 0 { &same } else { &differs };
            black_box(black_box(&a) == black_box(other));
        },
    );
    if t <= THRESHOLD {
        println!("the control did not detect its leak, so this run cannot detect one either");
        std::process::exit(2);
    }
}

fn main() {
    let samples: usize = std::env::args()
        .nth(1)
        .and_then(|a| a.parse().ok())
        .unwrap_or(DEFAULT_SAMPLES);
    let mut rng = SplitMix(0x6475_6465_6374);
    println!("{samples} samples per test, threshold |t| > {THRESHOLD}");
    let worst = hash_tests(samples, &mut rng).max(permutation_tests(samples, &mut rng));
    control(samples / 4, &mut rng);
    println!("max |t| over the Keccak tests: {worst:.2}");
    if worst > THRESHOLD {
        std::process::exit(1);
    }
}
