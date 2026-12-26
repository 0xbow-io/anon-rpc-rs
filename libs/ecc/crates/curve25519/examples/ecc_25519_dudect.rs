use std::fmt::Write as _;
use std::hint::black_box;
use std::time::Instant;

use ecc_25519::EdwardsPoint;
use ecc_field::dit;
use ed25519::SigningKey;

const THRESHOLD: f64 = 4.5;
const POOL: usize = 64;
const DEFAULT_SAMPLES: usize = 200_000;
const BATCH_POINTS: usize = 4;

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
    let gap = ma - mb;
    let spread = (va / na + vb / nb).sqrt();
    if spread == 0.0 {
        return if gap == 0.0 {
            0.0
        } else {
            gap.signum() * f64::INFINITY
        };
    }
    gap / spread
}

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Real,
    Null,
    Control,
    Shown,
}

struct Tally {
    real: f64,
    null: f64,
    only: Vec<String>,
    shown: bool,
}

#[repr(C, align(128))]
struct Slot<const N: usize>([u8; N]);

fn select_into<const N: usize>(slot: &mut [u8; N], zero: &[u8; N], one: &[u8; N], mask: u8) {
    for ((s, &a), &b) in slot.iter_mut().zip(zero).zip(one) {
        *s = a ^ ((a ^ b) & mask);
    }
}

fn verdict(name: &str, kind: Kind, times: &[Vec<f64>; 2]) -> f64 {
    let mut pooled: Vec<f64> = times[0].iter().chain(times[1].iter()).copied().collect();
    pooled.sort_by(f64::total_cmp);
    let mut worst = welch_t(&times[0], &times[1]);
    let mut line = format!("{name:<56} raw t = {worst:>7.2}");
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
    let flagged = worst.abs() > THRESHOLD;
    let mark = match (kind, flagged) {
        (Kind::Real, true) => "LEAK?",
        (Kind::Null, true) => "NULL FLAGGED",
        (Kind::Control, false) => "CONTROL MISSED",
        (Kind::Shown, true) => "differs, not counted",
        _ => "ok",
    };
    println!("{line}  max |t| = {:.2} {mark}", worst.abs());
    worst.abs()
}

#[expect(clippy::disallowed_methods, reason = "the samples this example chose")]
fn measure<const N: usize, T>(
    samples: usize,
    rng: &mut SplitMix,
    classes: &[Vec<[u8; N]>; 2],
    prepare: &mut impl FnMut(&[u8; N]) -> T,
    op: &mut impl FnMut(&mut T),
) -> [Vec<f64>; 2] {
    let mut slot = Box::new(Slot([0u8; N]));
    let mut times = [
        Vec::with_capacity(samples / 2 + 1),
        Vec::with_capacity(samples / 2 + 1),
    ];
    for warm in 0..samples.min(1000) {
        let mask = black_box(0u8.wrapping_sub(u8::from(warm % 2 == 1)));
        select_into(
            &mut slot.0,
            &classes[0][warm % POOL],
            &classes[1][warm % POOL],
            mask,
        );
        op(&mut black_box(prepare(black_box(&slot.0))));
    }
    for _ in 0..samples {
        let r = rng.next();
        let class = usize::from(r & 1 == 1);
        let index = usize::try_from((r >> 8) % POOL as u64).expect("an index below POOL");
        let mask = black_box(0u8.wrapping_sub(u8::from(class == 1)));
        select_into(&mut slot.0, &classes[0][index], &classes[1][index], mask);
        let mut input = black_box(prepare(black_box(&slot.0)));
        #[expect(clippy::disallowed_methods, reason = "dudect times the operation")]
        let start = Instant::now();
        op(&mut input);
        let elapsed = u32::try_from(start.elapsed().as_nanos()).unwrap_or(u32::MAX);
        drop(black_box(input));
        times[class].push(f64::from(elapsed));
    }
    times
}

impl Tally {
    fn new(only: Vec<String>) -> Self {
        Self {
            real: 0.0,
            null: 0.0,
            only,
            shown: false,
        }
    }

    fn wanted(&self, name: &str) -> bool {
        self.only.is_empty() || self.only.iter().any(|s| name.contains(s.as_str()))
    }

    fn run<const N: usize, T>(
        &mut self,
        name: &str,
        samples: usize,
        rng: &mut SplitMix,
        classes: &[Vec<[u8; N]>; 2],
        mut prepare: impl FnMut(&[u8; N]) -> T,
        mut op: impl FnMut(&mut T),
    ) {
        if !self.wanted(name) {
            return;
        }
        let times = measure(samples, rng, classes, &mut prepare, &mut op);
        if self.shown {
            verdict(name, Kind::Shown, &times);
            return;
        }
        let t = verdict(name, Kind::Real, &times);
        self.real = self.real.max(t);
    }

    fn nulls<const N: usize, T>(
        &mut self,
        name: &str,
        samples: usize,
        rng: &mut SplitMix,
        pool: &[[u8; N]],
        mut prepare: impl FnMut(&[u8; N]) -> T,
        mut op: impl FnMut(&mut T),
    ) {
        if !self.wanted(name) {
            return;
        }
        let varied = pool.to_vec();
        let repeated = vec![pool[0]; POOL];
        for (label, values) in [("repeated", repeated), ("varied", varied)] {
            let classes = [values.clone(), values];
            let times = measure(samples, rng, &classes, &mut prepare, &mut op);
            let t = verdict(&format!("null, {label}: {name}"), Kind::Null, &times);
            self.null = self.null.max(t);
        }
    }

    fn control<const N: usize, T>(
        name: &str,
        samples: usize,
        rng: &mut SplitMix,
        classes: &[Vec<[u8; N]>; 2],
        mut prepare: impl FnMut(&[u8; N]) -> T,
        mut op: impl FnMut(&mut T),
    ) {
        let times = measure(samples, rng, classes, &mut prepare, &mut op);
        if verdict(name, Kind::Control, &times) <= THRESHOLD {
            println!("the control did not detect its leak, so this run cannot detect one either");
            std::process::exit(2);
        }
    }

    fn finish(&self, what: &str) {
        println!(
            "max |t| over the {what} tests: {:.2}; over the null checks: {:.2}",
            self.real, self.null
        );
        if self.null > THRESHOLD {
            println!("a null check flagged, so this run can't tell a leak from the harness");
            std::process::exit(3);
        }
        if self.real > THRESHOLD {
            std::process::exit(1);
        }
    }
}

fn random_pool(rng: &mut SplitMix) -> Vec<[u8; 32]> {
    (0..POOL).map(|_| rng.array()).collect()
}

fn fixed_against_random(fixed: [u8; 32], rng: &mut SplitMix) -> [Vec<[u8; 32]>; 2] {
    [vec![fixed; POOL], random_pool(rng)]
}

fn scalar_tests(tally: &mut Tally, samples: usize, rng: &mut SplitMix) {
    let inputs = fixed_against_random([0; 32], rng);
    let peer = x25519::x25519_base(&rng.array());
    let dh = |k: &mut [u8; 32]| {
        black_box(x25519::x25519(black_box(&*k), black_box(&peer)));
    };
    tally.run("X25519: k = 0 vs random", samples, rng, &inputs, |k| *k, dh);
    tally.nulls("X25519", samples, rng, &inputs[1], |k| *k, dh);
    let base = |k: &mut [u8; 32]| {
        black_box(x25519::x25519_base(black_box(&*k)));
    };
    tally.run(
        "X25519 base: k = 0 vs random",
        samples,
        rng,
        &inputs,
        |k| *k,
        base,
    );
    tally.nulls("X25519 base", samples, rng, &inputs[1], |k| *k, base);
    let point = EdwardsPoint::BASE.mul(&rng.array());
    let name = "Edwards multiplication: k = 0 vs random";
    tally.run(name, samples, rng, &inputs, x25519::clamp, |k| {
        black_box(black_box(&point).mul(black_box(&*k)));
    });
}

fn ed25519_tests(tally: &mut Tally, samples: usize, rng: &mut SplitMix) {
    let inputs = fixed_against_random([0; 32], rng);
    let name = "Ed25519 key generation: seed 0 vs random";
    tally.run(
        name,
        samples,
        rng,
        &inputs,
        |s| *s,
        |s| {
            black_box(SigningKey::from_seed(black_box(&*s)));
        },
    );
    let message = rng.array::<32>();
    let sign = |key: &mut SigningKey| {
        black_box(black_box(&*key).sign(black_box(&message)).ok());
    };
    let name = "Ed25519 signing: seed 0 vs random";
    tally.run(name, samples, rng, &inputs, SigningKey::from_seed, sign);
    tally.nulls(
        "Ed25519 signing",
        samples,
        rng,
        &inputs[1],
        SigningKey::from_seed,
        sign,
    );
    let signatures: [Vec<[u8; 64]>; 2] = [
        vec![[0; 64]; POOL],
        (0..POOL).map(|_| rng.array()).collect(),
    ];
    let public = *SigningKey::from_seed(&inputs[1][0]).public_key();
    tally.run(
        "Ed25519 secret verification: signature 0 vs random",
        samples,
        rng,
        &signatures,
        |s| *s,
        |s| {
            black_box(
                ed25519::verify_strict_secret(
                    black_box(&public),
                    black_box(&message),
                    black_box(&*s),
                )
                .is_ok(),
            );
        },
    );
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

fn x25519_structured_tests(tally: &mut Tally, samples: usize, rng: &mut SplitMix) {
    let peer = x25519::x25519_base(&rng.array());
    let batch_points: [[u8; 32]; BATCH_POINTS] = core::array::from_fn(|_| rng.array());
    for (name, fixed) in structured_scalars() {
        let inputs = fixed_against_random(fixed, rng);
        let label = format!("X25519: k = {name} vs random");
        tally.run(
            &label,
            samples,
            rng,
            &inputs,
            |k| *k,
            |k| {
                black_box(x25519::x25519(black_box(&*k), black_box(&peer)));
            },
        );
        let label = format!("X25519 base: k = {name} vs random");
        tally.run(
            &label,
            samples,
            rng,
            &inputs,
            |k| *k,
            |k| {
                black_box(x25519::x25519_base(black_box(&*k)));
            },
        );
        let label = format!("X25519 batch of {BATCH_POINTS}: k = {name} vs random");
        tally.run(
            &label,
            samples,
            rng,
            &inputs,
            |k| *k,
            |k| {
                let mut points = batch_points;
                x25519::x25519_batch_in_place(black_box(&*k), &mut points);
                black_box(points);
            },
        );
    }
    let scalar = rng.array();
    let points = fixed_against_random([0; 32], rng);
    tally.run(
        "X25519: u = 0 vs random",
        samples,
        rng,
        &points,
        |u| *u,
        |u| {
            black_box(x25519::x25519(black_box(&scalar), black_box(&*u)));
        },
    );
}

fn leaky_controls(samples: usize, rng: &mut SplitMix) {
    let peer = x25519::x25519_base(&rng.array());
    let inputs = fixed_against_random([0; 32], rng);
    Tally::control(
        "control: X25519 plus a loop over k[0] (must show a leak)",
        samples,
        rng,
        &inputs,
        |k| *k,
        |k| {
            black_box(x25519::x25519(black_box(&*k), black_box(&peer)));
            let mut acc = 0u64;
            for step in 0..u64::from(k[0]) {
                acc = black_box(acc + step);
            }
            black_box(acc);
        },
    );
    let batch_points: [[u8; 32]; BATCH_POINTS] = core::array::from_fn(|_| rng.array());
    Tally::control(
        "control: X25519 batch plus a loop over k[0] (must show a leak)",
        samples,
        rng,
        &inputs,
        |k| *k,
        |k| {
            let mut points = batch_points;
            x25519::x25519_batch_in_place(black_box(&*k), &mut points);
            black_box(points);
            let mut acc = 0u64;
            for step in 0..BATCH_POINTS as u64 * u64::from(k[0]) {
                acc = black_box(acc + step);
            }
            black_box(acc);
        },
    );
}

fn control(samples: usize, rng: &mut SplitMix) {
    let a = [7u8; 1 << 12];
    let mut differs = a;
    differs[0] ^= 1;
    let pair = |other: &[u8; 1 << 12]| {
        let mut out = [0u8; 1 << 13];
        out[..1 << 12].copy_from_slice(&a);
        out[1 << 12..].copy_from_slice(other);
        out
    };
    let classes = [vec![pair(&a); POOL], vec![pair(&differs); POOL]];
    Tally::control(
        "control: early-exit == (must show a leak)",
        samples,
        rng,
        &classes,
        |p| *p,
        |p| {
            let (x, y) = p.split_at(1 << 12);
            black_box(black_box(x) == black_box(y));
        },
    );
}

fn main() {
    let mut args = std::env::args().skip(1);
    let samples: usize = args
        .next()
        .and_then(|a| a.parse().ok())
        .unwrap_or(DEFAULT_SAMPLES);
    let seed: u64 = args
        .next()
        .and_then(|a| a.parse().ok())
        .unwrap_or(0x3235_3531_3964_7420);
    let dit = args.next().is_none_or(|a| a != "nodit");
    let _dit = dit.then(dit::Guard::set);
    let mut rng = SplitMix(seed);
    println!(
        "{samples} samples per test, seed {seed}, threshold |t| > {THRESHOLD}, DIT held: {dit}"
    );
    let mut tally = Tally::new(args.collect());
    scalar_tests(&mut tally, samples, &mut rng);
    ed25519_tests(&mut tally, samples, &mut rng);
    x25519_structured_tests(&mut tally, samples, &mut rng);
    control(samples, &mut rng);
    leaky_controls(samples, &mut rng);
    tally.finish("Curve25519");
}
