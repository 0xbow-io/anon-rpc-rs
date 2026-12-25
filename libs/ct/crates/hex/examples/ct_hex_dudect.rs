use std::fmt::Write as _;
use std::hint::black_box;
use std::time::Instant;

use ct_hex::{Alphabet, Case};

const THRESHOLD: f64 = 4.5;
const POOL: usize = 64;
const DEFAULT_SAMPLES: usize = 5_000_000;
const DEFAULT_SEED: u64 = 0x6374_2d68_6578_6474;
const LONG_BYTES: usize = 2048;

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

#[expect(clippy::disallowed_methods, reason = "the samples this example chose")]
fn run<T>(
    name: &str,
    samples: usize,
    rng: &mut SplitMix,
    mut prepare: impl FnMut(usize, usize) -> T,
    mut op: impl FnMut(&mut T),
) -> f64 {
    let mut times = [
        Vec::with_capacity(samples / 2),
        Vec::with_capacity(samples / 2),
    ];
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

const LOWER: &[u8; 16] = b"0123456789abcdef";
const UPPER: &[u8; 16] = b"0123456789ABCDEF";

fn digits<const N: usize>(rng: &mut SplitMix, alphabet: &[u8; 16]) -> [u8; N] {
    let mut out = [0u8; N];
    for digit in &mut out {
        *digit = alphabet[usize::try_from(rng.next() % 16).expect("below 16")];
    }
    out
}

fn refused_at_ends<const N: usize>(rng: &mut SplitMix) -> [Vec<[u8; N]>; 2] {
    let refused = |rng: &mut SplitMix, at: usize| {
        let mut d: [u8; N] = digits(rng, LOWER);
        d[at] = b'g';
        d
    };
    [
        (0..POOL).map(|_| refused(rng, 0)).collect(),
        (0..POOL).map(|_| refused(rng, N - 1)).collect(),
    ]
}

fn decode_tests(samples: usize, rng: &mut SplitMix) -> f64 {
    let secrets: [Vec<[u8; 64]>; 2] = [
        black_box(vec![[b'0'; 64]; POOL]),
        (0..POOL).map(|_| digits(rng, LOWER)).collect(),
    ];
    let mut worst = run(
        "ct_decode, 64 digits: zeros vs random",
        samples,
        rng,
        |c, i| (secrets[c][i], [0u8; 32]),
        |(d, out)| {
            black_box(ct_hex::ct_decode_to_slice(black_box(&*d), out, Alphabet::Either).ok());
        },
    );
    let cases: [Vec<[u8; 64]>; 2] = [
        (0..POOL).map(|_| digits(rng, LOWER)).collect(),
        (0..POOL).map(|_| digits(rng, UPPER)).collect(),
    ];
    worst = worst.max(run(
        "ct_decode, 64 digits: lowercase vs uppercase",
        samples,
        rng,
        |c, i| (cases[c][i], [0u8; 32]),
        |(d, out)| {
            black_box(ct_hex::ct_decode_to_slice(black_box(&*d), out, Alphabet::Either).ok());
        },
    ));
    let verdicts: [Vec<[u8; 64]>; 2] = [
        (0..POOL).map(|_| digits(rng, LOWER)).collect(),
        refused_at_ends::<64>(rng)[1].clone(),
    ];
    worst = worst.max(run(
        "ct_decode, 64 digits: accepted vs refused",
        samples,
        rng,
        |c, i| (verdicts[c][i], [0u8; 32]),
        |(d, out)| {
            black_box(ct_hex::ct_decode_to_slice(black_box(&*d), out, Alphabet::Either).ok());
        },
    ));
    let ends = refused_at_ends::<64>(rng);
    worst = worst.max(run(
        "ct_decode, 64 digits: refused at 0 vs 63",
        samples,
        rng,
        |c, i| (ends[c][i], [0u8; 32]),
        |(d, out)| {
            black_box(ct_hex::ct_decode_to_slice(black_box(&*d), out, Alphabet::Lower).ok());
        },
    ));
    let long: [Vec<[u8; 2 * LONG_BYTES]>; 2] = [
        black_box(vec![[b'0'; 2 * LONG_BYTES]; POOL]),
        (0..POOL).map(|_| digits(rng, LOWER)).collect(),
    ];
    worst.max(run(
        "ct_decode, 4096 digits: zeros vs random",
        samples,
        rng,
        |c, i| (c, i),
        |&mut (c, i)| {
            let mut out = [0u8; LONG_BYTES];
            black_box(
                ct_hex::ct_decode_to_slice(black_box(&long[c][i]), &mut out, Alphabet::Either).ok(),
            );
            black_box(out);
        },
    ))
}

fn encode_tests(samples: usize, rng: &mut SplitMix) -> f64 {
    let secrets: [Vec<[u8; 32]>; 2] = [
        black_box(vec![[0; 32]; POOL]),
        (0..POOL).map(|_| rng.array()).collect(),
    ];
    let mut worst = run(
        "ct_encode, 32 bytes: zeros vs random",
        samples,
        rng,
        |c, i| (secrets[c][i], [0u8; 64]),
        |(b, out)| {
            black_box(ct_hex::ct_encode_to_slice(black_box(&*b), out, Case::Lower).ok());
        },
    );
    let digits_or_letters: [Vec<[u8; 32]>; 2] = [
        black_box(vec![[0x99; 32]; POOL]),
        black_box(vec![[0xff; 32]; POOL]),
    ];
    worst = worst.max(run(
        "ct_encode, 32 bytes: digits 9 vs letters f",
        samples,
        rng,
        |c, i| (digits_or_letters[c][i], [0u8; 64]),
        |(b, out)| {
            black_box(ct_hex::ct_encode_to_slice(black_box(&*b), out, Case::Lower).ok());
        },
    ));
    let long: [Vec<[u8; LONG_BYTES]>; 2] = [
        black_box(vec![[0; LONG_BYTES]; POOL]),
        (0..POOL).map(|_| rng.array()).collect(),
    ];
    worst.max(run(
        "ct_encode, 2048 bytes: zeros vs random",
        samples,
        rng,
        |c, i| (long[c][i], [0u8; 2 * LONG_BYTES]),
        |(b, out)| {
            black_box(ct_hex::ct_encode_to_slice(black_box(&*b), out, Case::Lower).ok());
        },
    ))
}

fn early_exit_decode(digits: &[u8], out: &mut [u8]) -> Option<()> {
    let (pairs, _) = digits.as_chunks::<2>();
    for (&[high, low], byte) in pairs.iter().zip(out.iter_mut()) {
        let high = char::from(high).to_digit(16)?;
        let low = char::from(low).to_digit(16)?;
        *byte = u8::try_from(high << 4 | low).ok()?;
    }
    Some(())
}

fn control(samples: usize, rng: &mut SplitMix) {
    let ends = refused_at_ends::<{ 2 * LONG_BYTES }>(rng);
    let t = run(
        "control: early-exit decode (must show a leak)",
        samples,
        rng,
        |c, i| (c, i),
        |&mut (c, i)| {
            let mut out = [0u8; LONG_BYTES];
            black_box(early_exit_decode(black_box(&ends[c][i]), &mut out));
            black_box(out);
        },
    );
    if t <= THRESHOLD {
        println!("the control did not detect its leak, so this run cannot detect one either");
        std::process::exit(2);
    }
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
        .unwrap_or(DEFAULT_SEED);
    let mut rng = SplitMix(seed);
    println!("{samples} samples per test, seed {seed}, threshold |t| > {THRESHOLD}");
    let mut worst = decode_tests(samples, &mut rng);
    worst = worst.max(encode_tests(samples, &mut rng));
    control(samples, &mut rng);
    println!("max |t| over the ct-hex tests: {worst:.2}");
    if worst > THRESHOLD {
        std::process::exit(1);
    }
}
