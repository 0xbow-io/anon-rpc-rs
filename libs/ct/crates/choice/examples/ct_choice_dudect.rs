use std::fmt::Write as _;
use std::hint::black_box;
use std::time::Instant;

use ct_choice::{Choice, CtEq, CtOrd, CtSelect};
use ct_wipe::Wipe;

const THRESHOLD: f64 = 4.5;
const POOL: usize = 64;
const DEFAULT_SAMPLES: usize = 5_000_000;
const DEFAULT_SEED: u64 = 0x6374_2d64_7564_6563;
const LONG_BYTES: usize = 4096;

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

fn word_pairs(rng: &mut SplitMix) -> [Vec<(u64, u64)>; 2] {
    [
        (0..POOL)
            .map(|_| {
                let a = rng.next();
                (a, a)
            })
            .collect(),
        (0..POOL).map(|_| (rng.next(), rng.next())).collect(),
    ]
}

fn array_pairs<const N: usize>(rng: &mut SplitMix) -> [Vec<([u8; N], [u8; N])>; 2] {
    let pair = |rng: &mut SplitMix, at: usize| {
        let a: [u8; N] = rng.array();
        let mut b = a;
        b[at] ^= 1;
        (a, b)
    };
    [
        (0..POOL).map(|_| pair(rng, 0)).collect(),
        (0..POOL).map(|_| pair(rng, N - 1)).collect(),
    ]
}

fn comparison_tests(samples: usize, rng: &mut SplitMix) -> f64 {
    let words = word_pairs(rng);
    let mut worst = run(
        "u64 ct_eq: equal vs different",
        samples,
        rng,
        |c, i| words[c][i],
        |(a, b)| {
            black_box(black_box(*a).ct_eq(&black_box(*b)));
        },
    );
    let ordered: [Vec<(u64, u64)>; 2] = [
        words[1]
            .iter()
            .map(|&(a, b)| (a.min(b), a.max(b)))
            .collect(),
        words[1]
            .iter()
            .map(|&(a, b)| (a.max(b), a.min(b)))
            .collect(),
    ];
    worst = worst.max(run(
        "u64 ct_lt: a < b vs a > b",
        samples,
        rng,
        |c, i| ordered[c][i],
        |(a, b)| {
            black_box(black_box(*a).ct_lt(&black_box(*b)));
        },
    ));
    let short = array_pairs::<32>(rng);
    worst = worst.max(run(
        "[u8; 32] ct_eq: differ in octet 0 vs 31",
        samples,
        rng,
        |c, i| short[c][i],
        |(a, b)| {
            black_box(black_box(&*a).ct_eq(black_box(&*b)));
        },
    ));
    let long = array_pairs::<LONG_BYTES>(rng);
    worst.max(run(
        "[u8] ct_eq, 4096 octets: differ in octet 0 vs 4095",
        samples,
        rng,
        |c, i| (c, i),
        |&mut (c, i)| {
            let (a, b) = &long[c][i];
            black_box(black_box(a.as_slice()).ct_eq(black_box(b.as_slice())));
        },
    ))
}

fn selection_tests(samples: usize, rng: &mut SplitMix) -> f64 {
    let operands: Vec<([u64; 4], [u64; 4])> = (0..POOL)
        .map(|_| {
            let a = [rng.next(), rng.next(), rng.next(), rng.next()];
            let b = [rng.next(), rng.next(), rng.next(), rng.next()];
            (a, b)
        })
        .collect();
    let choices = [Choice::FALSE, Choice::TRUE];
    let worst = run(
        "[u64; 4] ct_select: false vs true",
        samples,
        rng,
        |c, i| (operands[i], choices[c]),
        |((a, b), choice)| {
            black_box(<[u64; 4]>::ct_select(
                black_box(a),
                black_box(b),
                black_box(*choice),
            ));
        },
    );
    worst.max(run(
        "[u64; 4] ct_swap: false vs true",
        samples,
        rng,
        |c, i| (operands[i], choices[c]),
        |((a, b), choice)| {
            <[u64; 4]>::ct_swap(black_box(a), black_box(b), black_box(*choice));
            black_box((a, b));
        },
    ))
}

fn wipe_tests(samples: usize, rng: &mut SplitMix) -> f64 {
    let buffers: [Vec<[u8; LONG_BYTES]>; 2] = [
        black_box(vec![[0; LONG_BYTES]; POOL]),
        (0..POOL).map(|_| rng.array()).collect(),
    ];
    let mut worst = run(
        "[u8; 4096] wipe: zeros vs random",
        samples,
        rng,
        |c, i| buffers[c][i],
        |buffer| {
            buffer.wipe();
            black_box(buffer);
        },
    );
    let states: [Vec<[u32; 16]>; 2] = [
        black_box(vec![[0; 16]; POOL]),
        (0..POOL)
            .map(|_| core::array::from_fn(|_| u32::try_from(rng.next() >> 32).expect("32 bits")))
            .collect(),
    ];
    worst = worst.max(run(
        "[u32; 16] wipe: zeros vs random",
        samples,
        rng,
        |c, i| states[c][i],
        |state| {
            state.wipe();
            black_box(state);
        },
    ));
    worst
}

fn control(samples: usize, rng: &mut SplitMix) {
    let long = array_pairs::<LONG_BYTES>(rng);
    let t = run(
        "control: early-exit == (must show a leak)",
        samples,
        rng,
        |c, i| (c, i),
        |&mut (c, i)| {
            let (a, b) = &long[c][i];
            black_box(black_box(a.as_slice()) == black_box(b.as_slice()));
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
    let mut worst = comparison_tests(samples, &mut rng);
    worst = worst.max(selection_tests(samples, &mut rng));
    worst = worst.max(wipe_tests(samples, &mut rng));
    control(samples, &mut rng);
    println!("max |t| over the ct-choice and ct-wipe tests: {worst:.2}");
    if worst > THRESHOLD {
        std::process::exit(1);
    }
}
