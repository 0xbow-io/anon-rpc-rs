use std::fmt::Write as _;
use std::hint::black_box;
use std::time::Instant;

use ecc_ecdsa::Nonces;
use ecc_field::dit;
use ecc_p256::hybrid::{self, NSEED};
use ecc_p256::{FIELD_BYTES, SecretKey, ecdsa};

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

fn one() -> [u8; FIELD_BYTES] {
    let mut out = [0u8; FIELD_BYTES];
    out[FIELD_BYTES - 1] = 1;
    out
}

const N: [u8; FIELD_BYTES] = [
    0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xbc, 0xe6, 0xfa, 0xad, 0xa7, 0x17, 0x9e, 0x84, 0xf3, 0xb9, 0xca, 0xc2, 0xfc, 0x63, 0x25, 0x51,
];

fn key(bytes: &[u8; FIELD_BYTES]) -> SecretKey {
    SecretKey::from_bytes(bytes).expect("a private key")
}

fn multiplication_tests(tally: &mut Tally, samples: usize, rng: &mut SplitMix) {
    let random: Vec<[u8; FIELD_BYTES]> = (0..POOL).map(|_| rng.secret().to_bytes()).collect();
    let keys = [vec![one(); POOL], random.clone()];
    let generate = |d: &mut [u8; FIELD_BYTES]| {
        black_box(
            SecretKey::from_bytes(black_box(&*d))
                .ok()
                .map(|k| k.public_key()),
        );
    };
    let name = "key generation (fixed base): d = 1 vs random";
    tally.run(name, samples, rng, &keys, |d| *d, generate);
    tally.nulls(
        "key generation (fixed base)",
        samples,
        rng,
        &random,
        |d| *d,
        generate,
    );
    let peer = rng.secret().public_key();
    let peer_point = peer.point().projective();
    let multiply = |d: &mut SecretKey| {
        black_box(black_box(&peer_point).mul(black_box(d.scalar())));
    };
    let name = "variable-base multiplication: d = 1 vs random";
    tally.run(name, samples, rng, &keys, key, multiply);
    tally.nulls(
        "variable-base multiplication",
        samples,
        rng,
        &random,
        key,
        multiply,
    );
    tally.run("ECDH: d = 1 vs random", samples, rng, &keys, key, |d| {
        black_box(black_box(&*d).diffie_hellman(black_box(&peer)).ok());
    });
    let element = peer.point().to_uncompressed();
    tally.run(
        "hybrid Exp(g, x): x = 1 vs random",
        samples,
        rng,
        &keys,
        key,
        |d| {
            black_box(hybrid::exp(black_box(&hybrid::GENERATOR), black_box(d.scalar())).ok());
        },
    );
    tally.run(
        "hybrid Exp(p, x): x = 1 vs random",
        samples,
        rng,
        &keys,
        key,
        |d| {
            black_box(hybrid::exp(black_box(&element), black_box(d.scalar())).ok());
        },
    );
}

fn random_scalar_test(tally: &mut Tally, samples: usize, rng: &mut SplitMix) {
    let seeds: [Vec<[u8; NSEED]>; 2] = [
        (0..POOL).map(|_| rng.array()).collect(),
        (0..POOL)
            .map(|_| {
                let mut seed: [u8; NSEED] = rng.array();
                seed[..FIELD_BYTES].copy_from_slice(&N);
                seed[FIELD_BYTES..2 * FIELD_BYTES].copy_from_slice(&N);
                seed
            })
            .collect(),
    ];
    tally.run(
        "hybrid RandomScalar: first window vs third",
        samples,
        rng,
        &seeds,
        |s| *s,
        |seed| {
            black_box(hybrid::random_scalar(black_box(&*seed)).ok());
        },
    );
}

fn signing_tests(tally: &mut Tally, samples: usize, rng: &mut SplitMix) {
    let random: Vec<[u8; FIELD_BYTES]> = (0..POOL).map(|_| rng.secret().to_bytes()).collect();
    let keys = [vec![one(); POOL], random.clone()];
    let digest: [u8; FIELD_BYTES] = rng.array();
    tally.run(
        "RFC 6979 nonce, fixed h1: x = 1 vs random",
        samples,
        rng,
        &keys,
        |x| *x,
        |x| {
            let _dit = dit::Guard::set();
            let mut nonces = Nonces::new(black_box(&*x), black_box(&digest));
            black_box(nonces.candidate());
        },
    );
    let fixed_key = random[0];
    let digests = [vec![one(); POOL], (0..POOL).map(|_| rng.array()).collect()];
    tally.run(
        "RFC 6979 nonce, fixed x: h1 = 1 vs random",
        samples,
        rng,
        &digests,
        |h| *h,
        |h| {
            let _dit = dit::Guard::set();
            let mut nonces = Nonces::new(black_box(&fixed_key), black_box(&*h));
            black_box(nonces.candidate());
        },
    );
    let sign = |d: &mut SecretKey| {
        black_box(ecdsa::sign_prehash(black_box(&*d), black_box(&digest)).ok());
    };
    tally.run(
        "ECDSA signing: d = 1 vs random",
        samples,
        rng,
        &keys,
        key,
        sign,
    );
    tally.nulls("ECDSA signing", samples, rng, &random, key, sign);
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
        .unwrap_or(0x7032_3536_6463_7420);
    let dit = args.next().is_none_or(|a| a != "nodit");
    let _dit = dit.then(dit::Guard::set);
    let mut rng = SplitMix(seed);
    println!(
        "{samples} samples per test, seed {seed}, threshold |t| > {THRESHOLD}, DIT held: {dit}"
    );
    let mut tally = Tally::new(args.collect());
    multiplication_tests(&mut tally, samples, &mut rng);
    random_scalar_test(&mut tally, samples, &mut rng);
    signing_tests(&mut tally, samples, &mut rng);
    control(samples, &mut rng);
    tally.finish("P-256");
}
