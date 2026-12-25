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

fn one() -> [u8; FIELD_BYTES] {
    let mut out = [0u8; FIELD_BYTES];
    out[FIELD_BYTES - 1] = 1;
    out
}

const N: [u8; FIELD_BYTES] = [
    0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xbc, 0xe6, 0xfa, 0xad, 0xa7, 0x17, 0x9e, 0x84, 0xf3, 0xb9, 0xca, 0xc2, 0xfc, 0x63, 0x25, 0x51,
];

fn scalar_tests(samples: usize, rng: &mut SplitMix) -> f64 {
    let keys: [Vec<SecretKey>; 2] = [
        (0..POOL)
            .map(|_| SecretKey::from_bytes(&one()).expect("1 is a private key"))
            .collect(),
        (0..POOL).map(|_| rng.secret()).collect(),
    ];
    let mut worst = run(
        "key generation (fixed base): d = 1 vs random",
        samples,
        rng,
        |c, i| {
            black_box(black_box(&keys[c][i]).public_key());
        },
    );
    let peer = rng.secret().public_key();
    let peer_point = peer.point().projective();
    worst = worst.max(run(
        "variable-base multiplication: d = 1 vs random",
        samples,
        rng,
        |c, i| {
            black_box(black_box(&peer_point).mul(black_box(keys[c][i].scalar())));
        },
    ));
    worst = worst.max(run("ECDH: d = 1 vs random", samples, rng, |c, i| {
        black_box(black_box(&keys[c][i]).diffie_hellman(black_box(&peer)).ok());
    }));
    let element = peer.point().to_uncompressed();
    worst = worst.max(run(
        "hybrid Exp(g, x): x = 1 vs random",
        samples,
        rng,
        |c, i| {
            black_box(
                hybrid::exp(
                    black_box(&hybrid::GENERATOR),
                    black_box(keys[c][i].scalar()),
                )
                .ok(),
            );
        },
    ));
    worst = worst.max(run(
        "hybrid Exp(p, x): x = 1 vs random",
        samples,
        rng,
        |c, i| {
            black_box(hybrid::exp(black_box(&element), black_box(keys[c][i].scalar())).ok());
        },
    ));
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
    worst = worst.max(run(
        "hybrid RandomScalar: first window vs third",
        samples,
        rng,
        |c, i| {
            black_box(hybrid::random_scalar(black_box(&seeds[c][i])).ok());
        },
    ));
    worst.max(signing_tests(samples, rng, &keys))
}

fn signing_tests(samples: usize, rng: &mut SplitMix, keys: &[Vec<SecretKey>; 2]) -> f64 {
    let digest: [u8; FIELD_BYTES] = rng.array();
    let key_bytes: [Vec<[u8; FIELD_BYTES]>; 2] = [
        keys[0].iter().map(SecretKey::to_bytes).collect(),
        keys[1].iter().map(SecretKey::to_bytes).collect(),
    ];
    let mut worst = run(
        "RFC 6979 nonce, fixed h1: x = 1 vs random",
        samples,
        rng,
        |c, i| {
            let _dit = dit::Guard::set();
            let mut nonces = Nonces::new(black_box(&key_bytes[c][i]), black_box(&digest));
            black_box(nonces.candidate());
        },
    );
    let fixed_key = key_bytes[1][0];
    let digests: [Vec<[u8; FIELD_BYTES]>; 2] =
        [vec![one(); POOL], (0..POOL).map(|_| rng.array()).collect()];
    worst = worst.max(run(
        "RFC 6979 nonce, fixed x: h1 = 1 vs random",
        samples,
        rng,
        |c, i| {
            let _dit = dit::Guard::set();
            let mut nonces = Nonces::new(black_box(&fixed_key), black_box(&digests[c][i]));
            black_box(nonces.candidate());
        },
    ));
    worst.max(run(
        "ECDSA signing: d = 1 vs random",
        samples,
        rng,
        |c, i| {
            black_box(ecdsa::sign_prehash(black_box(&keys[c][i]), black_box(&digest)).ok());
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
    let mut rng = SplitMix(0x7032_3536_6463_7420);
    println!("{samples} samples per test, threshold |t| > {THRESHOLD}");
    let worst = scalar_tests(samples, &mut rng);
    control(samples * 4, &mut rng);
    println!("max |t| over the P-256 tests: {worst:.2}");
    if worst > THRESHOLD {
        std::process::exit(1);
    }
}
