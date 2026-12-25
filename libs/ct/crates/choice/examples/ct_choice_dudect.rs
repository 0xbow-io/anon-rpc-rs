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
const LONG_PAIR: usize = 2 * LONG_BYTES;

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

fn join<const N: usize, const M: usize>(a: &[u8; N], b: &[u8; N]) -> [u8; M] {
    let mut out = [0u8; M];
    out[..N].copy_from_slice(a);
    out[N..].copy_from_slice(b);
    out
}

fn halves<const N: usize, const M: usize>(pair: &[u8; M]) -> (&[u8; N], &[u8; N]) {
    let (a, b) = pair.split_at(N);
    (
        a.try_into().expect("the first half"),
        b.try_into().expect("the second half"),
    )
}

fn words(pair: &[u8; 16]) -> (u64, u64) {
    let (a, b) = halves::<8, 16>(pair);
    (u64::from_le_bytes(*a), u64::from_le_bytes(*b))
}

fn pool<const N: usize>(mut make: impl FnMut() -> [u8; N]) -> Vec<[u8; N]> {
    (0..POOL).map(|_| make()).collect()
}

fn differing_at<const N: usize, const M: usize>(rng: &mut SplitMix, at: usize) -> [u8; M] {
    let a: [u8; N] = rng.array();
    let mut b = a;
    b[at] ^= 1;
    join(&a, &b)
}

fn word_tests(tally: &mut Tally, samples: usize, rng: &mut SplitMix) {
    let equal = pool(|| {
        let a = rng.next().to_le_bytes();
        join(&a, &a)
    });
    let different = pool(|| join(&rng.next().to_le_bytes(), &rng.next().to_le_bytes()));
    let eq = |(a, b): &mut (u64, u64)| {
        black_box(black_box(*a).ct_eq(&black_box(*b)));
    };
    tally.run(
        "u64 ct_eq: equal vs different",
        samples,
        rng,
        &[equal, different.clone()],
        words,
        eq,
    );
    let order = |up: bool| {
        different
            .iter()
            .map(|pair| {
                let (a, b) = words(pair);
                let (lo, hi) = (a.min(b), a.max(b));
                let (x, y) = if up { (lo, hi) } else { (hi, lo) };
                join(&x.to_le_bytes(), &y.to_le_bytes())
            })
            .collect::<Vec<_>>()
    };
    tally.run(
        "u64 ct_lt: a < b vs a > b",
        samples,
        rng,
        &[order(true), order(false)],
        words,
        |(a, b)| {
            black_box(black_box(*a).ct_lt(&black_box(*b)));
        },
    );
}

fn slice_eq(pair: &mut [u8; LONG_PAIR]) {
    let (a, b) = halves::<LONG_BYTES, LONG_PAIR>(pair);
    black_box(black_box(a.as_slice()).ct_eq(black_box(b.as_slice())));
}

fn comparison_tests(tally: &mut Tally, samples: usize, rng: &mut SplitMix) {
    word_tests(tally, samples, rng);
    let short = [
        pool(|| differing_at::<32, 64>(rng, 0)),
        pool(|| differing_at::<32, 64>(rng, 31)),
    ];
    tally.run(
        "[u8; 32] ct_eq: differ in octet 0 vs 31",
        samples,
        rng,
        &short,
        |pair| *pair,
        |pair| {
            let (a, b) = halves::<32, 64>(pair);
            black_box(black_box(a).ct_eq(black_box(b)));
        },
    );
    let long = [
        pool(|| differing_at::<LONG_BYTES, LONG_PAIR>(rng, 0)),
        pool(|| differing_at::<LONG_BYTES, LONG_PAIR>(rng, LONG_BYTES - 1)),
    ];
    tally.run(
        "[u8] ct_eq, 4096 octets: differ in octet 0 vs 4095",
        samples,
        rng,
        &long,
        |pair| *pair,
        slice_eq,
    );
    tally.nulls(
        "[u8] ct_eq, 4096 octets",
        samples,
        rng,
        &long[1],
        |pair| *pair,
        slice_eq,
    );
}

fn operands(input: &[u8; 65]) -> ([u64; 4], [u64; 4], Choice) {
    let lane = |k: usize| {
        let mut w = [0u8; 8];
        w.copy_from_slice(&input[8 * k..8 * k + 8]);
        u64::from_le_bytes(w)
    };
    let choice = if input[64] == 1 {
        Choice::TRUE
    } else {
        Choice::FALSE
    };
    (
        core::array::from_fn(lane),
        core::array::from_fn(|k| lane(k + 4)),
        choice,
    )
}

fn selection_tests(tally: &mut Tally, samples: usize, rng: &mut SplitMix) {
    let values: Vec<[u8; 64]> = pool(|| rng.array());
    let with = |choice: u8| {
        values
            .iter()
            .map(|v| {
                let mut out = [choice; 65];
                out[..64].copy_from_slice(v);
                out
            })
            .collect::<Vec<_>>()
    };
    let classes = [with(0), with(1)];
    tally.run(
        "[u64; 4] ct_select: false vs true",
        samples,
        rng,
        &classes,
        operands,
        |(a, b, choice)| {
            black_box(<[u64; 4]>::ct_select(
                black_box(a),
                black_box(b),
                black_box(*choice),
            ));
        },
    );
    tally.run(
        "[u64; 4] ct_swap: false vs true",
        samples,
        rng,
        &classes,
        operands,
        |(a, b, choice)| {
            <[u64; 4]>::ct_swap(black_box(a), black_box(b), black_box(*choice));
            black_box((a, b));
        },
    );
}

fn wipe_long(buffer: &mut [u8; LONG_BYTES]) {
    buffer.wipe();
    black_box(buffer);
}

fn wipe_tests(tally: &mut Tally, samples: usize, rng: &mut SplitMix) {
    let random: Vec<[u8; LONG_BYTES]> = pool(|| rng.array());
    tally.run(
        "[u8; 4096] wipe: zeros vs random",
        samples,
        rng,
        &[vec![[0; LONG_BYTES]; POOL], random.clone()],
        |b| *b,
        wipe_long,
    );
    tally.nulls("[u8; 4096] wipe", samples, rng, &random, |b| *b, wipe_long);
    let states = [vec![[0; 64]; POOL], pool(|| rng.array())];
    tally.run(
        "[u32; 16] wipe: zeros vs random",
        samples,
        rng,
        &states,
        |b: &[u8; 64]| -> [u32; 16] {
            core::array::from_fn(|k| {
                u32::from_le_bytes([b[4 * k], b[4 * k + 1], b[4 * k + 2], b[4 * k + 3]])
            })
        },
        |state| {
            state.wipe();
            black_box(state);
        },
    );
}

fn control(samples: usize, rng: &mut SplitMix) {
    let long = [
        pool(|| differing_at::<LONG_BYTES, LONG_PAIR>(rng, 0)),
        pool(|| differing_at::<LONG_BYTES, LONG_PAIR>(rng, LONG_BYTES - 1)),
    ];
    Tally::control(
        "control: early-exit == (must show a leak)",
        samples,
        rng,
        &long,
        |pair| *pair,
        |pair| {
            let (a, b) = halves::<LONG_BYTES, LONG_PAIR>(pair);
            black_box(black_box(a.as_slice()) == black_box(b.as_slice()));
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
        .unwrap_or(DEFAULT_SEED);
    let dit = args.next().is_none_or(|a| a != "nodit");
    let _dit = dit.then(ecc_field::dit::Guard::set);
    let mut rng = SplitMix(seed);
    println!(
        "{samples} samples per test, seed {seed}, threshold |t| > {THRESHOLD}, DIT held: {dit}"
    );
    let mut tally = Tally::new(args.collect());
    comparison_tests(&mut tally, samples, &mut rng);
    selection_tests(&mut tally, samples, &mut rng);
    wipe_tests(&mut tally, samples, &mut rng);
    control(samples, &mut rng);
    tally.finish("ct-choice and ct-wipe");
}
