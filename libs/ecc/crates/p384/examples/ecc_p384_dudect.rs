use std::fmt::Write as _;
use std::hint::black_box;
use std::time::Instant;

use ecc_p384::{FIELD_BYTES, Scalar, SecretKey, hybrid};

const THRESHOLD: f64 = 4.5;
const POOL: usize = 64;
const DEFAULT_SAMPLES: usize = 200_000;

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

    fn secret(&mut self) -> SecretKey {
        SecretKey::from_bytes(&self.array()).expect("a random scalar is below n")
    }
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

#[expect(
    clippy::disallowed_methods,
    reason = "the example times each call and holds the sample count it was started with"
)]
fn run(name: &str, samples: usize, rng: &mut SplitMix, mut op: impl FnMut(usize, usize)) -> f64 {
    let mut times = [
        Vec::with_capacity(samples / 2),
        Vec::with_capacity(samples / 2),
    ];
    for i in 0..samples.min(200) {
        op(i % 2, i % POOL);
    }
    for _ in 0..samples {
        let r = rng.next();
        let class = usize::from(r & 1 == 1);
        let index = usize::try_from((r >> 8) % POOL as u64).expect("an index below POOL");
        let start = Instant::now();
        op(class, index);
        let elapsed = u32::try_from(start.elapsed().as_nanos()).unwrap_or(u32::MAX);
        times[class].push(f64::from(elapsed));
    }
    let mut pooled: Vec<f64> = times[0].iter().chain(times[1].iter()).copied().collect();
    pooled.sort_by(f64::total_cmp);
    let mut worst = welch_t(&times[0], &times[1]);
    let mut line = format!("{name:<48} raw t = {worst:>7.2}");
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

fn one() -> [u8; FIELD_BYTES] {
    let mut out = [0u8; FIELD_BYTES];
    out[FIELD_BYTES - 1] = 1;
    out
}

fn scalar_tests(samples: usize, rng: &mut SplitMix) -> f64 {
    let fixed = SecretKey::from_bytes(&one()).expect("1 is a private key");
    let random: Vec<SecretKey> = (0..POOL).map(|_| rng.secret()).collect();
    let pick = |c: usize, i: usize| if c == 0 { &fixed } else { &random[i] };
    let mut worst = run(
        "key generation (fixed base): d = 1 vs random",
        samples,
        rng,
        |c, i| {
            black_box(black_box(pick(c, i)).public_key());
        },
    );
    let peer = rng.secret().public_key();
    worst = worst.max(run(
        "ECDH (variable base): d = 1 vs random",
        samples,
        rng,
        |c, i| {
            black_box(black_box(pick(c, i)).diffie_hellman(black_box(&peer)).ok());
        },
    ));
    let element = peer.point().to_uncompressed();
    let scalars: Vec<Scalar> = random.iter().map(|key| *key.scalar()).collect();
    worst = worst.max(run(
        "hybrid Exp (variable base): x = 1 vs random",
        samples,
        rng,
        |c, i| {
            let x = if c == 0 { fixed.scalar() } else { &scalars[i] };
            black_box(hybrid::exp(black_box(&element), black_box(x)).ok());
        },
    ));
    let others: Vec<[u8; hybrid::NELEM]> = (0..2)
        .map(|_| rng.secret().public_key().point().to_uncompressed())
        .collect();
    let batch = [element, hybrid::GENERATOR, others[0], others[1]];
    worst.max(run(
        "hybrid Exp, batch of 4: x = 1 vs random",
        samples,
        rng,
        |c, i| {
            let x = if c == 0 { fixed.scalar() } else { &scalars[i] };
            black_box(exp_batch_of_four(black_box(&batch), black_box(x)).map(Result::ok));
        },
    ))
}

#[inline(never)]
fn exp_batch_of_four(
    elements: &[[u8; hybrid::NELEM]; 4],
    x: &Scalar,
) -> [Result<[u8; hybrid::NELEM], ecc_p384::Error>; 4] {
    hybrid::exp_batch(elements, x)
}

fn random_scalar_test(samples: usize, rng: &mut SplitMix) -> f64 {
    let seeds = |rng: &mut SplitMix, rejected: usize| -> Vec<[u8; 3 * hybrid::NSEED]> {
        (0..POOL)
            .map(|_| {
                let mut seed: [u8; 3 * hybrid::NSEED] = rng.array();
                seed[..rejected * hybrid::NSEED].fill(0xff);
                seed
            })
            .collect()
    };
    let first = seeds(rng, 0);
    let third = seeds(rng, 2);
    run(
        "RandomScalar: first vs third window valid",
        samples,
        rng,
        |c, i| {
            let seed = if c == 0 { &first[i] } else { &third[i] };
            black_box(hybrid::random_scalar(black_box(seed)).ok());
        },
    )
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
    let mut rng = SplitMix(0x7038_3834_6463_7420);
    println!("{samples} samples per test, threshold |t| > {THRESHOLD}");
    let mut worst = scalar_tests(samples, &mut rng);
    worst = worst.max(random_scalar_test(samples * 4, &mut rng));
    control(samples * 4, &mut rng);
    println!("max |t| over the P-384 tests: {worst:.2}");
    if worst > THRESHOLD {
        std::process::exit(1);
    }
}
