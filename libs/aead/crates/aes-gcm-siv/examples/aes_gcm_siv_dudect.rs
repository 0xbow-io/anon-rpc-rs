use std::fmt::Write as _;
use std::hint::black_box;
use std::time::Instant;

use aes_gcm_siv::{Aes256GcmSiv, TAG_BYTES};

const THRESHOLD: f64 = 4.5;
const POOL: usize = 64;
const DEFAULT_SAMPLES: usize = 2_000_000;
const MESSAGE_BYTES: usize = 256;
const AAD_BYTES: usize = 13;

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

fn run<T>(
    name: &str,
    samples: usize,
    rng: &mut SplitMix,
    mut prepare: impl FnMut(usize, usize) -> T,
    mut op: impl FnMut(&mut T),
) -> f64 {
    let mut times = [Vec::new(), Vec::new()];
    for i in 0..samples.min(200) {
        op(&mut prepare(i % 2, i % POOL));
    }
    for _ in 0..samples {
        let r = rng.next();
        let class = usize::from(r & 1 == 1);
        let index = usize::try_from((r >> 8) % POOL as u64).expect("an index below POOL");
        let mut input = black_box(prepare(class, index));
        #[expect(clippy::disallowed_methods, reason = "dudect times the operation")]
        let start = Instant::now();
        op(&mut input);
        let elapsed = u32::try_from(start.elapsed().as_nanos()).unwrap_or(u32::MAX);
        times[class].push(f64::from(elapsed));
    }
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
    let verdict = if worst.abs() > THRESHOLD {
        "LEAK?"
    } else {
        "ok"
    };
    println!("{line}  max |t| = {:.2} {verdict}", worst.abs());
    worst.abs()
}

fn seal_tests(samples: usize, rng: &mut SplitMix) -> f64 {
    let keys: [Vec<[u8; 32]>; 2] = [
        vec![[0; 32]; POOL],
        (0..POOL).map(|_| rng.array()).collect(),
    ];
    let texts: [Vec<[u8; MESSAGE_BYTES]>; 2] = [
        vec![[0; MESSAGE_BYTES]; POOL],
        (0..POOL).map(|_| rng.array()).collect(),
    ];
    let nonce: [u8; 12] = rng.array();
    let aad: [u8; AAD_BYTES] = rng.array();
    let mut worst = 0f64;
    for (name, portable) in [("detected", false), ("portable", true)] {
        worst = worst.max(run(
            &format!("AES-256-GCM-SIV {name} seal: zero vs random key and text"),
            samples,
            rng,
            |c, i| (keys[c][i], texts[c][i]),
            |(key, text)| {
                let cipher = if portable {
                    Aes256GcmSiv::new_portable(black_box(key))
                } else {
                    Aes256GcmSiv::new(black_box(key))
                };
                black_box(cipher.seal_in_place_detached(&nonce, &aad, black_box(text))).ok();
            },
        ));
    }
    worst
}

fn open_tests(samples: usize, rng: &mut SplitMix) -> f64 {
    let key: [u8; 32] = rng.array();
    let nonce: [u8; 12] = rng.array();
    let aad: [u8; AAD_BYTES] = rng.array();
    let mut sealed: [u8; MESSAGE_BYTES] = rng.array();
    let cipher = Aes256GcmSiv::new(&key);
    let tag = cipher
        .seal_in_place_detached(&nonce, &aad, &mut sealed)
        .expect("a short message seals");
    let wrong = |at: usize| {
        let mut t = tag;
        t[at] ^= 1;
        t
    };
    let tags: [[u8; TAG_BYTES]; 2] = [wrong(0), wrong(TAG_BYTES - 1)];
    run(
        "AES-256-GCM-SIV open: tag wrong in octet 0 vs 15",
        samples,
        rng,
        |c, _| (sealed, tags[c]),
        |(buffer, tag)| {
            black_box(cipher.open_in_place_detached(&nonce, &aad, buffer, tag)).ok();
        },
    )
}

fn main() {
    let samples: usize = std::env::args()
        .nth(1)
        .and_then(|a| a.parse().ok())
        .unwrap_or(DEFAULT_SAMPLES);
    let mut rng = SplitMix(0x6165_732d_7369_7621);
    println!("{samples} samples per test, threshold |t| > {THRESHOLD}");
    let worst = seal_tests(samples, &mut rng).max(open_tests(samples, &mut rng));
    println!("max |t| over the tests: {worst:.2}");
    if worst > THRESHOLD {
        std::process::exit(1);
    }
}
