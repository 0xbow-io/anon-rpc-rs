use std::fmt::Write as _;
use std::hint::black_box;
use std::time::Instant;

pub const THRESHOLD: f64 = 4.5;
pub const POOL: usize = 64;
const WARMUP: usize = 1_000;
const PLANTED_LEN: usize = 32;
const CROPS_PERCENT: [usize; 4] = [50, 75, 90, 99];

pub struct SplitMix(pub u64);

impl SplitMix {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub fn array<const N: usize>(&mut self) -> [u8; N] {
        let mut out = [0u8; N];
        for chunk in out.chunks_mut(8) {
            let word = self.next().to_le_bytes();
            chunk.copy_from_slice(&word[..chunk.len()]);
        }
        out
    }

    fn index(&mut self) -> (usize, usize) {
        let r = self.next();
        let class = usize::from(r & 1 == 1);
        let index = usize::try_from((r >> 8) % POOL as u64).expect("below POOL");
        (class, index)
    }
}

pub fn classes<T: Clone>(fixed: T, mut random: impl FnMut() -> T) -> [Vec<T>; 2] {
    [vec![fixed; POOL], (0..POOL).map(|_| random()).collect()]
}

#[derive(Clone, Copy)]
pub struct Budget {
    pub samples: usize,
    pub reps: usize,
}

pub struct Timing {
    pub max_t: f64,
}

fn count(n: usize) -> f64 {
    f64::from(u32::try_from(n).expect("sample counts fit in u32"))
}

fn mean(x: &[f64]) -> f64 {
    x.iter().sum::<f64>() / count(x.len())
}

fn welch_t(a: &[f64], b: &[f64]) -> f64 {
    if a.len() < 2 || b.len() < 2 {
        return 0.0;
    }
    let stats = |x: &[f64]| {
        let n = count(x.len());
        let m = mean(x);
        let var = x.iter().map(|v| (v - m).powi(2)).sum::<f64>() / (n - 1.0);
        (n, m, var)
    };
    let (na, ma, va) = stats(a);
    let (nb, mb, vb) = stats(b);
    let spread = (va / na + vb / nb).sqrt();
    if spread == 0.0 {
        return 0.0;
    }
    (ma - mb) / spread
}

#[expect(
    clippy::disallowed_methods,
    reason = "dudect times the operation, and the sample count sizes the two lists"
)]
pub fn measure<S: Copy>(
    name: &str,
    budget: Budget,
    rng: &mut SplitMix,
    mut prepare: impl FnMut(usize, usize) -> S,
    mut op: impl FnMut(S),
) -> Timing {
    let Budget { samples, reps } = budget;
    let mut times = [
        Vec::with_capacity(samples / 2 + 1),
        Vec::with_capacity(samples / 2 + 1),
    ];
    for i in 0..samples.min(WARMUP) {
        op(prepare(i % 2, i % POOL));
    }
    for _ in 0..samples {
        let (class, index) = rng.index();
        let state = prepare(class, index);
        let start = Instant::now();
        for _ in 0..reps {
            op(state);
        }
        let elapsed = u32::try_from(start.elapsed().as_nanos()).unwrap_or(u32::MAX);
        times[class].push(f64::from(elapsed));
    }
    report(name, &times)
}

fn report(name: &str, times: &[Vec<f64>; 2]) -> Timing {
    let mut pooled: Vec<f64> = times[0].iter().chain(times[1].iter()).copied().collect();
    pooled.sort_by(f64::total_cmp);
    let mut worst = welch_t(&times[0], &times[1]);
    let mut line = format!("{name:<58} raw t = {worst:>8.2}");
    for pct in CROPS_PERCENT {
        let cut = pooled[(pooled.len() - 1) * pct / 100];
        let a: Vec<f64> = times[0].iter().copied().filter(|&t| t <= cut).collect();
        let b: Vec<f64> = times[1].iter().copied().filter(|&t| t <= cut).collect();
        let t = welch_t(&a, &b);
        let _ = write!(line, "  p{pct} {t:>8.2}");
        if t.abs() > worst.abs() {
            worst = t;
        }
    }
    let median_cut = pooled[(pooled.len() - 1) / 2];
    let verdict = if worst.abs() > THRESHOLD {
        "LEAK"
    } else {
        "ok"
    };
    println!(
        "{line}  max |t| {:>8.2} {verdict}  median {median_cut:.0} ns",
        worst.abs()
    );
    Timing { max_t: worst.abs() }
}

#[inline(never)]
pub fn planted_eq(a: &[u8], b: &[u8]) -> bool {
    let (a, b) = (
        &a[..a.len().min(PLANTED_LEN)],
        &b[..b.len().min(PLANTED_LEN)],
    );
    if a.len() != b.len() {
        return false;
    }
    for (x, y) in a.iter().zip(b) {
        if black_box(*x) != black_box(*y) {
            return false;
        }
    }
    true
}

pub struct Tally {
    pub undetected: Vec<String>,
    pub leaks: Vec<String>,
    pub rows: Vec<String>,
}

impl Tally {
    pub fn new() -> Self {
        Self {
            undetected: Vec::new(),
            leaks: Vec::new(),
            rows: Vec::new(),
        }
    }

    pub fn record(&mut self, name: &str, planted: &Timing, real: &Timing) {
        let load = load_average();
        let verdict = if planted.max_t <= THRESHOLD {
            self.undetected.push(name.to_owned());
            "inconclusive: planted leak not flagged"
        } else if real.max_t > THRESHOLD {
            self.leaks.push(name.to_owned());
            "LEAK"
        } else {
            "pass"
        };
        self.rows.push(format!(
            "{name:<26} planted |t| {:>9.2}  real |t| {:>6.2}  load {load}  {verdict}",
            planted.max_t, real.max_t
        ));
    }
}

pub fn pair<I: Copy, O>(
    tally: &mut Tally,
    rng: &mut SplitMix,
    budget: Budget,
    names: [&str; 3],
    inputs: &[Vec<I>; 2],
    run: impl Fn(&I) -> O,
    leak: impl Fn(&I, &O) -> bool,
) {
    assert!(inputs.iter().all(|class| class.len() == POOL));
    let planted = measure(
        names[1],
        budget,
        rng,
        |c, i| black_box(inputs[c][i]),
        |input| {
            let out = run(&input);
            black_box(leak(&input, &out));
            black_box(out);
        },
    );
    let real = measure(
        names[2],
        budget,
        rng,
        |c, i| black_box(inputs[c][i]),
        |input| {
            black_box(run(&input));
        },
    );
    tally.record(names[0], &planted, &real);
}

pub fn load_average() -> String {
    if let Ok(text) = std::fs::read_to_string("/proc/loadavg") {
        return text
            .split_whitespace()
            .take(3)
            .collect::<Vec<_>>()
            .join(" ");
    }
    std::process::Command::new("sysctl")
        .args(["-n", "vm.loadavg"])
        .output()
        .ok()
        .and_then(|out| String::from_utf8(out.stdout).ok())
        .map_or_else(
            || "unknown".to_owned(),
            |text| text.trim().trim_matches(['{', '}', ' ']).to_owned(),
        )
}
