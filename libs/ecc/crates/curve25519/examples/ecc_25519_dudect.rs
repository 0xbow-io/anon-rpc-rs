use std::fmt::Write as _;
use std::hint::black_box;
use std::time::Instant;

use ecc_25519::EdwardsPoint;
use ed25519::SigningKey;

const THRESHOLD: f64 = 4.5;
const POOL: usize = 64;
const DEFAULT_SAMPLES: usize = 200_000;
const BATCH_POINTS: usize = 4;
const NULL_CLASS_T_MAX: f64 = 10.0;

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
        reason = "the sample count the run was started with"
    )]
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
        #[expect(clippy::disallowed_methods, reason = "dudect times the operation")]
        let start = Instant::now();
        op(class, index);
        let elapsed = u32::try_from(start.elapsed().as_nanos()).unwrap_or(u32::MAX);
        times[class].push(f64::from(elapsed));
    }
    let mut pooled: Vec<f64> = times[0].iter().chain(times[1].iter()).copied().collect();
    pooled.sort_by(f64::total_cmp);
    let mut worst = welch_t(&times[0], &times[1]);
    let mut line = format!("{name:<52} raw t = {worst:>7.2}");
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

fn scalar_tests(samples: usize, rng: &mut SplitMix) -> f64 {
    let inputs: [[[u8; 32]; POOL]; 2] = [[[0; 32]; POOL], core::array::from_fn(|_| rng.array())];
    let pick = |c: usize, i: usize| &inputs[c][i];
    let peer = x25519::x25519_base(&rng.array());
    let mut worst = run("X25519: k = 0 vs random", samples, rng, |c, i| {
        black_box(x25519::x25519(black_box(pick(c, i)), black_box(&peer)));
    });
    worst = worst.max(run("X25519 base: k = 0 vs random", samples, rng, |c, i| {
        black_box(x25519::x25519_base(black_box(pick(c, i))));
    }));
    let point = EdwardsPoint::BASE.mul(&rng.array());
    worst = worst.max(run(
        "Edwards multiplication: k = 0 vs random",
        samples,
        rng,
        |c, i| {
            black_box(black_box(&point).mul(black_box(&x25519::clamp(pick(c, i)))));
        },
    ));
    worst = worst.max(run(
        "Ed25519 key generation: seed 0 vs random",
        samples,
        rng,
        |c, i| {
            black_box(SigningKey::from_seed(black_box(pick(c, i))));
        },
    ));
    let keys: [[SigningKey; POOL]; 2] =
        core::array::from_fn(|c| core::array::from_fn(|i| SigningKey::from_seed(pick(c, i))));
    let message = rng.array::<32>();
    worst = worst.max(run(
        "Ed25519 signing: seed 0 vs random",
        samples,
        rng,
        |c, i| {
            black_box(black_box(&keys[c][i]).sign(black_box(&message)).ok());
        },
    ));
    let signatures: [[[u8; 64]; POOL]; 2] =
        [[[0; 64]; POOL], core::array::from_fn(|_| rng.array())];
    let public = *keys[1][0].public_key();
    worst.max(run(
        "Ed25519 secret verification: signature 0 vs random",
        samples,
        rng,
        |c, i| {
            black_box(
                ed25519::verify_strict_secret(
                    black_box(&public),
                    black_box(&message),
                    black_box(&signatures[c][i]),
                )
                .is_ok(),
            );
        },
    ))
}

fn structured_scalars() -> [(&'static str, [u8; 32]); 6] {
    let mut half = [0u8; 32];
    half[16..].fill(0xff);
    [
        ("0", [0; 32]),
        ("0xff..", [0xff; 32]),
        ("0x55..", [0x55; 32]),
        ("0x0f..", [0x0f; 32]),
        ("0x88..", [0x88; 32]),
        ("upper half 0xff", half),
    ]
}

fn fixed_against_random(fixed: [u8; 32], rng: &mut SplitMix) -> [[[u8; 32]; POOL]; 2] {
    [[fixed; POOL], core::array::from_fn(|_| rng.array())]
}

fn x25519_structured_tests(samples: usize, rng: &mut SplitMix) -> f64 {
    let peer = x25519::x25519_base(&rng.array());
    let batch_points: [[u8; 32]; BATCH_POINTS] = core::array::from_fn(|_| rng.array());
    let mut worst: f64 = 0.0;
    for (name, fixed) in structured_scalars() {
        let inputs = fixed_against_random(fixed, rng);
        worst = worst.max(run(
            &format!("X25519: k = {name} vs random"),
            samples,
            rng,
            |c, i| {
                black_box(x25519::x25519(black_box(&inputs[c][i]), black_box(&peer)));
            },
        ));
        worst = worst.max(run(
            &format!("X25519 base: k = {name} vs random"),
            samples,
            rng,
            |c, i| {
                black_box(x25519::x25519_base(black_box(&inputs[c][i])));
            },
        ));
        worst = worst.max(run(
            &format!("X25519 batch of {BATCH_POINTS}: k = {name} vs random"),
            samples,
            rng,
            |c, i| {
                let mut points = batch_points;
                x25519::x25519_batch_in_place(black_box(&inputs[c][i]), &mut points);
                black_box(points);
            },
        ));
    }
    let scalar = rng.array();
    let points = fixed_against_random([0; 32], rng);
    worst.max(run("X25519: u = 0 vs random", samples, rng, |c, i| {
        black_box(x25519::x25519(black_box(&scalar), black_box(&points[c][i])));
    }))
}

fn random_against_random(samples: usize, rng: &mut SplitMix) {
    let inputs: [[[u8; 32]; POOL]; 2] =
        core::array::from_fn(|_| core::array::from_fn(|_| rng.array()));
    let t = run("X25519 base: random vs random", samples, rng, |c, i| {
        black_box(x25519::x25519_base(black_box(&inputs[c][i])));
    });
    if t >= NULL_CLASS_T_MAX {
        println!("two random classes differ by |t| = {t:.2}, so the timer is too noisy to judge");
        std::process::exit(2);
    }
}

fn leaky_controls(samples: usize, rng: &mut SplitMix) {
    let peer = x25519::x25519_base(&rng.array());
    let inputs = fixed_against_random([0; 32], rng);
    let t = run(
        "control: X25519 plus a loop over k[0] (must show a leak)",
        samples,
        rng,
        |c, i| {
            let k = &inputs[c][i];
            black_box(x25519::x25519(black_box(k), black_box(&peer)));
            let mut acc = 0u64;
            for step in 0..u64::from(k[0]) {
                acc = black_box(acc + step);
            }
            black_box(acc);
        },
    );
    let batch_points: [[u8; 32]; BATCH_POINTS] = core::array::from_fn(|_| rng.array());
    let batch_t = run(
        "control: X25519 batch plus a loop over k[0] (must show a leak)",
        samples,
        rng,
        |c, i| {
            let k = &inputs[c][i];
            let mut points = batch_points;
            x25519::x25519_batch_in_place(black_box(k), &mut points);
            black_box(points);
            let mut acc = 0u64;
            for step in 0..BATCH_POINTS as u64 * u64::from(k[0]) {
                acc = black_box(acc + step);
            }
            black_box(acc);
        },
    );
    if t <= THRESHOLD || batch_t <= THRESHOLD {
        println!("an X25519 control did not detect its leak, so this run cannot detect one either");
        std::process::exit(2);
    }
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
    let mut rng = SplitMix(0x3235_3531_3964_7420);
    println!("{samples} samples per test, threshold |t| > {THRESHOLD}");
    let worst = scalar_tests(samples, &mut rng).max(x25519_structured_tests(samples, &mut rng));
    random_against_random(samples, &mut rng);
    control(samples * 4, &mut rng);
    leaky_controls(samples * 4, &mut rng);
    println!("max |t| over the Curve25519 tests: {worst:.2}");
    if worst > THRESHOLD {
        std::process::exit(1);
    }
}
