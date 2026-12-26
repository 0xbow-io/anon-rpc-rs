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

const LOWER: &[u8; 16] = b"0123456789abcdef";
const UPPER: &[u8; 16] = b"0123456789ABCDEF";
const LONG_DIGITS: usize = 2 * LONG_BYTES;

fn digits<const N: usize>(rng: &mut SplitMix, alphabet: &[u8; 16]) -> [u8; N] {
    let mut out = [0u8; N];
    for digit in &mut out {
        *digit = alphabet[usize::try_from(rng.next() % 16).expect("below 16")];
    }
    out
}

fn pool<const N: usize>(mut make: impl FnMut() -> [u8; N]) -> Vec<[u8; N]> {
    (0..POOL).map(|_| make()).collect()
}

fn refused_at<const N: usize>(rng: &mut SplitMix, at: usize) -> [u8; N] {
    let mut d: [u8; N] = digits(rng, LOWER);
    d[at] = b'g';
    d
}

fn decode_64(d: &mut [u8; 64]) {
    let mut out = [0u8; 32];
    black_box(ct_hex::ct_decode_to_slice(black_box(&*d), &mut out, Alphabet::Either).ok());
    black_box(out);
}

fn decode_long(d: &mut [u8; LONG_DIGITS]) {
    let mut out = [0u8; LONG_BYTES];
    black_box(ct_hex::ct_decode_to_slice(black_box(&*d), &mut out, Alphabet::Either).ok());
    black_box(out);
}

fn decode_tests(tally: &mut Tally, samples: usize, rng: &mut SplitMix) {
    let lower: Vec<[u8; 64]> = pool(|| digits(rng, LOWER));
    let secrets = [vec![[b'0'; 64]; POOL], lower.clone()];
    tally.run(
        "ct_decode, 64 digits: zeros vs random",
        samples,
        rng,
        &secrets,
        |d| *d,
        decode_64,
    );
    let cases = [lower.clone(), pool(|| digits(rng, UPPER))];
    let name = "ct_decode, 64 digits: lowercase vs uppercase";
    tally.run(name, samples, rng, &cases, |d| *d, decode_64);
    tally.nulls(
        "ct_decode, 64 digits",
        samples,
        rng,
        &lower,
        |d| *d,
        decode_64,
    );
    let verdicts = [lower.clone(), pool(|| refused_at::<64>(rng, 63))];
    let name = "ct_decode, 64 digits: accepted vs refused";
    tally.run(name, samples, rng, &verdicts, |d| *d, decode_64);
    let ends = [
        pool(|| refused_at::<64>(rng, 0)),
        pool(|| refused_at::<64>(rng, 63)),
    ];
    tally.run(
        "ct_decode, 64 digits: refused at 0 vs 63",
        samples,
        rng,
        &ends,
        |d| *d,
        |d| {
            let mut out = [0u8; 32];
            black_box(ct_hex::ct_decode_to_slice(black_box(&*d), &mut out, Alphabet::Lower).ok());
            black_box(out);
        },
    );
    let random: Vec<[u8; LONG_DIGITS]> = pool(|| digits(rng, LOWER));
    let long = [vec![[b'0'; LONG_DIGITS]; POOL], random.clone()];
    let name = "ct_decode, 4096 digits: zeros vs random";
    tally.run(name, samples, rng, &long, |d| *d, decode_long);
    tally.nulls(
        "ct_decode, 4096 digits",
        samples,
        rng,
        &random,
        |d| *d,
        decode_long,
    );
}

fn encode_32(b: &mut [u8; 32]) {
    let mut out = [0u8; 64];
    black_box(ct_hex::ct_encode_to_slice(black_box(&*b), &mut out, Case::Lower).ok());
    black_box(out);
}

fn encode_tests(tally: &mut Tally, samples: usize, rng: &mut SplitMix) {
    let secrets = [vec![[0; 32]; POOL], pool(|| rng.array())];
    tally.run(
        "ct_encode, 32 bytes: zeros vs random",
        samples,
        rng,
        &secrets,
        |b| *b,
        encode_32,
    );
    let digits_or_letters = [vec![[0x99; 32]; POOL], vec![[0xff; 32]; POOL]];
    let name = "ct_encode, 32 bytes: digits 9 vs letters f";
    tally.run(name, samples, rng, &digits_or_letters, |b| *b, encode_32);
    let long = [vec![[0; LONG_BYTES]; POOL], pool(|| rng.array())];
    tally.run(
        "ct_encode, 2048 bytes: zeros vs random",
        samples,
        rng,
        &long,
        |b| *b,
        |b| {
            let mut out = [0u8; LONG_DIGITS];
            black_box(ct_hex::ct_encode_to_slice(black_box(&*b), &mut out, Case::Lower).ok());
            black_box(out);
        },
    );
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
    let ends = [
        pool(|| refused_at::<LONG_DIGITS>(rng, 0)),
        pool(|| refused_at::<LONG_DIGITS>(rng, LONG_DIGITS - 1)),
    ];
    Tally::control(
        "control: early-exit decode (must show a leak)",
        samples,
        rng,
        &ends,
        |d| *d,
        |d| {
            let mut out = [0u8; LONG_BYTES];
            black_box(early_exit_decode(black_box(&*d), &mut out));
            black_box(out);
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
    let mut rng = SplitMix(seed);
    println!("{samples} samples per test, seed {seed}, threshold |t| > {THRESHOLD}, DIT held");
    let mut tally = Tally::new(args.collect());
    {
        let _dit = ecc_field::dit::Guard::set();
        decode_tests(&mut tally, samples, &mut rng);
        encode_tests(&mut tally, samples, &mut rng);
        control(samples, &mut rng);
    }
    println!("the same tests with DIT off, shown and not counted:");
    tally.shown = true;
    decode_tests(&mut tally, samples, &mut rng);
    encode_tests(&mut tally, samples, &mut rng);
    tally.finish("ct-hex");
}
