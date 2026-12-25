use std::fmt::Write as _;
use std::hint::black_box;
use std::time::Instant;

use ml_kem::mlkem768::{self as mlkem, DecapsulationKey};
use ml_kem::mlkem1024;

const THRESHOLD: f64 = 4.5;
const POOL: usize = 64;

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

const DK768: usize = mlkem::DECAPSULATION_KEY_LEN;
const CT768: usize = mlkem::CIPHERTEXT_LEN;
const DK1024: usize = mlkem1024::DECAPSULATION_KEY_LEN;
const CT1024: usize = mlkem1024::CIPHERTEXT_LEN;

fn pair<const A: usize, const B: usize, const N: usize>(a: &[u8; A], b: &[u8; B]) -> [u8; N] {
    let mut out = [0u8; N];
    out[..A].copy_from_slice(a);
    out[A..].copy_from_slice(b);
    out
}

fn key768(b: &[u8; DK768 + CT768]) -> (DecapsulationKey, mlkem::Ciphertext) {
    let (dk, ct) = b.split_at(DK768);
    let dk = DecapsulationKey::from_bytes(dk.try_into().expect("a key")).expect("a valid key");
    (dk, ct.try_into().expect("a ciphertext"))
}

fn key1024(b: &[u8; DK1024 + CT1024]) -> (mlkem1024::DecapsulationKey, mlkem1024::Ciphertext) {
    let (dk, ct) = b.split_at(DK1024);
    let dk = mlkem1024::DecapsulationKey::from_bytes(dk.try_into().expect("a key"))
        .expect("a valid key");
    (dk, ct.try_into().expect("a ciphertext"))
}

fn decaps_tests(tally: &mut Tally, samples: usize, rng: &mut SplitMix) {
    let dk = DecapsulationKey::from_seed(&rng.array());
    let ek = dk.encapsulation_key();
    let fixed_cts = vec![ek.encapsulate_derand(&rng.array()).0; POOL];
    let random_cts: Vec<mlkem::Ciphertext> = (0..POOL)
        .map(|_| ek.encapsulate_derand(&rng.array()).0)
        .collect();
    let decaps = |ct: &mut mlkem::Ciphertext| {
        black_box(dk.decapsulate(black_box(&*ct)));
    };
    let classes = [fixed_cts, random_cts.clone()];
    let name = "decaps: fixed vs random valid ciphertext";
    tally.run(name, samples, rng, &classes, |c| *c, decaps);
    tally.nulls("decaps", samples, rng, &random_cts, |c| *c, decaps);
    let invalid_cts: Vec<mlkem::Ciphertext> = (0..POOL).map(|_| rng.array()).collect();
    let classes = [random_cts, invalid_cts];
    let name = "decaps: valid vs rejected ciphertext";
    tally.run(name, samples, rng, &classes, |c| *c, decaps);
    let key_and_ct = |rng: &mut SplitMix| -> [u8; DK768 + CT768] {
        let k = DecapsulationKey::from_seed(&rng.array());
        let ct = k.encapsulation_key().encapsulate_derand(&rng.array()).0;
        pair(&k.to_bytes(), &ct)
    };
    let fixed = key_and_ct(rng);
    let random: Vec<[u8; DK768 + CT768]> = (0..POOL).map(|_| key_and_ct(rng)).collect();
    let name = "decaps: fixed vs random secret key";
    tally.run(
        name,
        samples,
        rng,
        &[vec![fixed; POOL], random],
        key768,
        |(k, ct)| {
            black_box(k.decapsulate(black_box(&*ct)));
        },
    );
}

fn decaps_1024_tests(tally: &mut Tally, samples: usize, rng: &mut SplitMix) {
    let dk = mlkem1024::DecapsulationKey::from_seed(&rng.array());
    let ek = dk.encapsulation_key();
    let fixed_cts = vec![ek.encapsulate_derand(&rng.array()).0; POOL];
    let random_cts: Vec<mlkem1024::Ciphertext> = (0..POOL)
        .map(|_| ek.encapsulate_derand(&rng.array()).0)
        .collect();
    let decaps = |ct: &mut mlkem1024::Ciphertext| {
        black_box(dk.decapsulate(black_box(&*ct)));
    };
    let classes = [fixed_cts, random_cts.clone()];
    let name = "1024 decaps: fixed vs random valid ciphertext";
    tally.run(name, samples, rng, &classes, |c| *c, decaps);
    let invalid_cts: Vec<mlkem1024::Ciphertext> = (0..POOL).map(|_| rng.array()).collect();
    let classes = [random_cts, invalid_cts];
    let name = "1024 decaps: valid vs rejected ciphertext";
    tally.run(name, samples, rng, &classes, |c| *c, decaps);
    let key_and_ct = |rng: &mut SplitMix| -> [u8; DK1024 + CT1024] {
        let k = mlkem1024::DecapsulationKey::from_seed(&rng.array());
        let ct = k.encapsulation_key().encapsulate_derand(&rng.array()).0;
        pair(&k.to_bytes(), &ct)
    };
    let fixed = key_and_ct(rng);
    let random: Vec<[u8; DK1024 + CT1024]> = (0..POOL).map(|_| key_and_ct(rng)).collect();
    let name = "1024 decaps: fixed vs random secret key";
    tally.run(
        name,
        samples,
        rng,
        &[vec![fixed; POOL], random],
        key1024,
        |(k, ct)| {
            black_box(k.decapsulate(black_box(&*ct)));
        },
    );
}

const ONE_RHO_STREAM: u64 = 0x7268_6f00;
const Q: u32 = 3329;
const POLY_BYTES: usize = 384;
const RECIPE_LEN: usize = 66;

fn decode12(b: &[u8]) -> [u32; 256] {
    core::array::from_fn(|n| {
        let t = &b[3 * (n / 2)..];
        let (x0, x1, x2) = (u32::from(t[0]), u32::from(t[1]), u32::from(t[2]));
        let v = if n % 2 == 0 {
            x0 | ((x1 & 0xf) << 8)
        } else {
            (x1 >> 4) | (x2 << 4)
        };
        v % Q
    })
}

fn encode12(c: &[u32; 256], out: &mut [u8]) {
    for (pair, o) in c.as_chunks::<2>().0.iter().zip(out.as_chunks_mut::<3>().0) {
        o.copy_from_slice(&(pair[0] | (pair[1] << 12)).to_le_bytes()[..3]);
    }
}

fn shift(c: &mut [u32; 256], steps: usize, negate: bool) {
    let gammas: [u32; 128] = core::array::from_fn(|i| {
        let bitrev7 = u8::try_from(i).expect("i < 128").reverse_bits() >> 1;
        (0..=2 * u32::from(bitrev7)).fold(1, |acc, _| acc * 17 % Q)
    });
    for _ in 0..steps {
        for (pair, gamma) in c.as_chunks_mut::<2>().0.iter_mut().zip(gammas) {
            let a0 = pair[0];
            pair[0] = pair[1] * gamma % Q;
            pair[1] = a0;
        }
    }
    if negate {
        for v in c.iter_mut() {
            *v = (Q - *v) % Q;
        }
    }
}

fn one_rho_key<const DK: usize>(base: &[u8; DK], k: usize, recipe: &Recipe) -> [u8; DK] {
    assert!(DK == 2 * POLY_BYTES * k + 96 && recipe.variant < 512);
    let mut dk = *base;
    for poly in dk[..2 * POLY_BYTES * k].as_chunks_mut::<POLY_BYTES>().0 {
        let mut c = decode12(poly);
        shift(&mut c, recipe.variant % 256, recipe.variant >= 256);
        encode12(&c, poly);
    }
    let ek_end = 2 * POLY_BYTES * k + 32;
    let h = ml_kem::keccak::sha3_256(&dk[POLY_BYTES * k..ek_end]);
    dk[ek_end..ek_end + 32].copy_from_slice(&h);
    dk[ek_end + 32..].copy_from_slice(&recipe.z);
    dk
}

struct Recipe {
    variant: usize,
    z: [u8; 32],
    m: [u8; 32],
}

impl Recipe {
    fn draw(rng: &mut SplitMix) -> [u8; RECIPE_LEN] {
        let variant = u16::try_from(rng.next() % 512).expect("below 512");
        let mut out: [u8; RECIPE_LEN] = rng.array();
        out[..2].copy_from_slice(&variant.to_le_bytes());
        out
    }

    fn read(b: &[u8; RECIPE_LEN]) -> Self {
        let mut z = [0u8; 32];
        let mut m = [0u8; 32];
        z.copy_from_slice(&b[2..34]);
        m.copy_from_slice(&b[34..]);
        Self {
            variant: usize::from(u16::from_le_bytes([b[0], b[1]])),
            z,
            m,
        }
    }
}

fn one_rho_768(tally: &mut Tally, samples: usize, rng: &mut SplitMix) {
    let base = DecapsulationKey::from_seed(&rng.array()).to_bytes();
    let build = |rng: &mut SplitMix| -> [u8; DK768 + CT768] {
        let recipe = Recipe::read(&Recipe::draw(rng));
        let k = DecapsulationKey::from_bytes(&one_rho_key(&base, 3, &recipe))
            .expect("the hash is recomputed");
        let (ct, ss) = k.encapsulation_key().encapsulate_derand(&recipe.m);
        assert!(
            k.decapsulate(&ct).as_bytes() == ss.as_bytes(),
            "a genuine key pair"
        );
        pair(&k.to_bytes(), &ct)
    };
    let fixed = build(rng);
    let random: Vec<[u8; DK768 + CT768]> = (0..POOL).map(|_| build(rng)).collect();
    let decaps = |(k, ct): &mut (DecapsulationKey, mlkem::Ciphertext)| {
        black_box(k.decapsulate(black_box(&*ct)));
    };
    let classes = [vec![fixed; POOL], random.clone()];
    let name = "decaps: fixed vs random secret (one rho)";
    tally.run(name, samples, rng, &classes, key768, decaps);
    tally.nulls("decaps (one rho)", samples, rng, &random, key768, decaps);
}

fn one_rho_1024(tally: &mut Tally, samples: usize, rng: &mut SplitMix) {
    let base = mlkem1024::DecapsulationKey::from_seed(&rng.array()).to_bytes();
    let build = |rng: &mut SplitMix| -> [u8; DK1024 + CT1024] {
        let recipe = Recipe::read(&Recipe::draw(rng));
        let k = mlkem1024::DecapsulationKey::from_bytes(&one_rho_key(&base, 4, &recipe))
            .expect("the hash is recomputed");
        let (ct, ss) = k.encapsulation_key().encapsulate_derand(&recipe.m);
        assert!(
            k.decapsulate(&ct).as_bytes() == ss.as_bytes(),
            "a genuine key pair"
        );
        pair(&k.to_bytes(), &ct)
    };
    let fixed = build(rng);
    let random: Vec<[u8; DK1024 + CT1024]> = (0..POOL).map(|_| build(rng)).collect();
    let decaps = |(k, ct): &mut (mlkem1024::DecapsulationKey, mlkem1024::Ciphertext)| {
        black_box(k.decapsulate(black_box(&*ct)));
    };
    let classes = [vec![fixed; POOL], random.clone()];
    let name = "1024 decaps: fixed vs random secret (one rho)";
    tally.run(name, samples, rng, &classes, key1024, decaps);
    tally.nulls(
        "1024 decaps (one rho)",
        samples,
        rng,
        &random,
        key1024,
        decaps,
    );
}

fn expansion_tests(tally: &mut Tally, samples: usize, rng: &mut SplitMix) {
    let base = DecapsulationKey::from_seed(&rng.array()).to_bytes();
    let random_dks: Vec<[u8; DK768]> = (0..POOL)
        .map(|_| {
            let mut dk = base;
            let other = DecapsulationKey::from_seed(&rng.array()).to_bytes();
            dk[..1152].copy_from_slice(&other[..1152]);
            dk[2368..].copy_from_slice(&rng.array::<32>());
            dk
        })
        .collect();
    tally.run(
        "expand: fixed vs random secret (from_bytes)",
        samples,
        rng,
        &[vec![base; POOL], random_dks],
        |b| *b,
        |bytes| {
            black_box(DecapsulationKey::from_bytes(black_box(&*bytes)).ok());
        },
    );
    let d: [u8; 32] = rng.array();
    let seed_with = |rng: &mut SplitMix| {
        let mut s: [u8; 64] = rng.array();
        s[..32].copy_from_slice(&d);
        s
    };
    let fixed = seed_with(rng);
    let random: Vec<[u8; 64]> = (0..POOL).map(|_| seed_with(rng)).collect();
    tally.run(
        "expand: fixed vs random z (from_seed)",
        samples,
        rng,
        &[vec![fixed; POOL], random],
        |s| *s,
        |seed| {
            black_box(DecapsulationKey::from_seed(black_box(&*seed)));
        },
    );
}

fn control(samples: usize, rng: &mut SplitMix) {
    let a = [7u8; 1 << 12];
    let mut differs = a;
    differs[0] ^= 1;
    let classes = [
        vec![pair::<4096, 4096, 8192>(&a, &a); POOL],
        vec![pair::<4096, 4096, 8192>(&a, &differs); POOL],
    ];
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
        .unwrap_or(1_000_000);
    let seed: u64 = args
        .next()
        .and_then(|a| a.parse().ok())
        .unwrap_or(0x6475_6465_6374);
    let dit = args.next().is_none_or(|a| a != "nodit");
    let _dit = dit.then(ecc_field::dit::Guard::set);
    let mut rng = SplitMix(seed);
    println!(
        "{samples} samples per test, seed {seed}, threshold |t| > {THRESHOLD}, DIT held: {dit}"
    );
    let mut tally = Tally::new(args.collect());
    decaps_tests(&mut tally, samples, &mut rng);
    decaps_1024_tests(&mut tally, samples, &mut rng);
    expansion_tests(&mut tally, samples / 4, &mut rng);
    let mut one_rho = SplitMix(seed ^ ONE_RHO_STREAM);
    one_rho_768(&mut tally, samples, &mut one_rho);
    one_rho_1024(&mut tally, samples, &mut one_rho);
    control(samples / 4, &mut rng);
    tally.finish("ML-KEM");
}
