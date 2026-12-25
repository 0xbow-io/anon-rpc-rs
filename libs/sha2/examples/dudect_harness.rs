use std::fmt::Write as _;
use std::hint::black_box;
use std::time::Instant;

pub const THRESHOLD: f64 = 4.5;
pub const POOL: usize = 64;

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

#[derive(Clone)]
#[repr(align(128))]
struct Aligned<T>(T);

#[expect(clippy::disallowed_methods, reason = "the samples this example chose")]
pub fn run<T: Clone>(
    name: &str,
    samples: usize,
    rng: &mut SplitMix,
    inputs: &[Vec<T>; 2],
    mut op: impl FnMut(&T),
) -> f64 {
    let inputs = inputs
        .each_ref()
        .map(|class| class.iter().cloned().map(Aligned).collect::<Vec<_>>());
    let mut slot = inputs[0][0].clone();
    let mut times = [
        Vec::with_capacity(samples / 2),
        Vec::with_capacity(samples / 2),
    ];
    for i in 0..samples.min(1000) {
        slot.clone_from(&inputs[i % 2][i % POOL]);
        op(black_box(&slot.0));
    }
    for _ in 0..samples {
        let r = rng.next();
        let class = usize::from(r & 1 == 1);
        let index = usize::try_from((r >> 8) % POOL as u64).expect("below POOL");
        slot.clone_from(&inputs[class][index]);
        let input = black_box(&slot.0);
        #[expect(clippy::disallowed_methods, reason = "dudect times the operation")]
        let start = Instant::now();
        op(input);
        let elapsed = u32::try_from(start.elapsed().as_nanos()).unwrap_or(u32::MAX);
        times[class].push(f64::from(elapsed));
    }
    let mut pooled: Vec<f64> = times[0].iter().chain(times[1].iter()).copied().collect();
    pooled.sort_by(f64::total_cmp);
    let mut worst = welch_t(&times[0], &times[1]);
    let mut line = format!("{name:<44} raw t = {worst:>7.2}");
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

pub fn classes<T: Clone>(fixed: T, mut random: impl FnMut() -> T) -> [Vec<T>; 2] {
    [vec![fixed; POOL], (0..POOL).map(|_| random()).collect()]
}

pub fn control(samples: usize, rng: &mut SplitMix) {
    let a = vec![7u8; 1 << 14];
    let same = a.clone();
    let mut differs = a.clone();
    differs[0] ^= 1;
    let t = run(
        "control: early-exit == (must show a leak)",
        samples,
        rng,
        &[vec![same; POOL], vec![differs; POOL]],
        |other| {
            black_box(black_box(&a) == black_box(other));
        },
    );
    if t <= THRESHOLD {
        println!("the control did not detect its leak, so this run cannot detect one either");
        std::process::exit(2);
    }
}
