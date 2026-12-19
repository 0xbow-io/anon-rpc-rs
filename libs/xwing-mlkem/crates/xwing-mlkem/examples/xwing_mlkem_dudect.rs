use std::fmt::Write as _;
use std::hint::black_box;
#[expect(
    clippy::disallowed_types,
    reason = "a static holds the run's arguments"
)]
use std::sync::OnceLock;
use std::time::Instant;

use ml_kem::mlkem768::{self as mlkem, DecapsulationKey};

const THRESHOLD: f64 = 4.5;
const POOL: usize = 64;

#[expect(
    clippy::disallowed_types,
    reason = "a static holds the run's arguments"
)]
static SELECTED: OnceLock<Vec<String>> = OnceLock::new();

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

fn run<T: Clone>(
    name: &str,
    samples: usize,
    rng: &mut SplitMix,
    inputs: [&[T]; 2],
    op: impl FnMut(&T),
) -> f64 {
    let slot = inputs[0][0].clone();
    run_filled(name, samples, rng, inputs, slot, T::clone_from, op)
}

fn run_filled<R, T>(
    name: &str,
    samples: usize,
    rng: &mut SplitMix,
    inputs: [&[R]; 2],
    mut slot: T,
    mut fill: impl FnMut(&mut T, &R),
    mut op: impl FnMut(&T),
) -> f64 {
    let selected = SELECTED.get().map_or(&[][..], Vec::as_slice);
    if !name.starts_with("control:") && !selected.is_empty() && !selected.iter().any(|s| s == name)
    {
        return 0.0;
    }
    assert!(inputs[0].len() == POOL && inputs[1].len() == POOL);
    #[expect(
        clippy::disallowed_methods,
        reason = "the sample count the run was started with"
    )]
    let mut times = [
        Vec::with_capacity(samples / 2),
        Vec::with_capacity(samples / 2),
    ];
    for i in 0..samples.min(1000) {
        fill(&mut slot, &inputs[i % 2][i % POOL]);
        op(black_box(&slot));
    }
    for _ in 0..samples {
        let r = rng.next();
        let class = usize::from(r & 1 == 1);
        let index = usize::try_from((r >> 8) % POOL as u64).unwrap();
        fill(&mut slot, &inputs[class][index]);
        let input = black_box(&slot);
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

fn main() {
    let samples: usize = std::env::args()
        .nth(1)
        .and_then(|a| a.parse().ok())
        .unwrap_or(40_000);
    let seed: u64 = std::env::args()
        .nth(2)
        .and_then(|a| a.parse().ok())
        .unwrap_or(0x6475_6465_6374);
    let selected: Vec<String> = std::env::args()
        .nth(3)
        .map(|a| a.split(',').map(str::to_owned).collect())
        .unwrap_or_default();
    if !selected.is_empty() {
        println!("tests: {}", selected.join(", "));
    }
    SELECTED.set(selected).expect("set once");
    let mut rng = SplitMix(seed);
    println!("{samples} samples per test, seed {seed}, threshold |t| > {THRESHOLD}");

    let mut worst = decaps_tests(samples, &mut rng);
    worst = worst.max(decaps_1024_tests(samples, &mut rng));
    worst = worst.max(expansion_tests(samples / 4, &mut rng));
    worst = worst.max(xwing_tests(samples / 4, &mut rng));
    worst = worst.max(hybrid_tests(samples / 4, &mut rng));
    worst = worst.max(p384_half_tests(samples / 4, &mut rng));
    worst = worst.max(one_rho_tests(samples, &mut SplitMix(seed ^ ONE_RHO_STREAM)));
    control(samples / 4, &mut rng);
    println!("max |t| over the ML-KEM, X-Wing and MLKEM1024-P384 tests: {worst:.2}");
    if worst > THRESHOLD {
        std::process::exit(1);
    }
}

fn decaps_tests(samples: usize, rng: &mut SplitMix) -> f64 {
    let dk = DecapsulationKey::from_seed(&rng.array());
    let ek = dk.encapsulation_key();
    let fixed_cts = vec![ek.encapsulate_derand(&rng.array()).0; POOL];
    let random_cts: Vec<mlkem::Ciphertext> = (0..POOL)
        .map(|_| ek.encapsulate_derand(&rng.array()).0)
        .collect();
    let decaps = |ct: &mlkem::Ciphertext| {
        black_box(dk.decapsulate(black_box(ct)));
    };
    let mut worst = run(
        "decaps: fixed vs random valid ciphertext",
        samples,
        rng,
        [&fixed_cts, &random_cts],
        decaps,
    );

    let random_copy = random_cts.clone();
    worst = worst.max(run(
        "decaps: null (same ciphertexts in both classes)",
        samples,
        rng,
        [&random_cts, &random_copy],
        decaps,
    ));

    let invalid_cts: Vec<mlkem::Ciphertext> = (0..POOL).map(|_| rng.array()).collect();
    worst = worst.max(run(
        "decaps: valid vs rejected ciphertext",
        samples,
        rng,
        [&random_cts, &invalid_cts],
        decaps,
    ));

    let key_and_ct = |k: DecapsulationKey, rng: &mut SplitMix| {
        let ct = k.encapsulation_key().encapsulate_derand(&rng.array()).0;
        (k, ct)
    };
    let fixed = key_and_ct(DecapsulationKey::from_seed(&rng.array()), rng);
    let fixed_keys = vec![fixed; POOL];
    let random_keys: Vec<(DecapsulationKey, mlkem::Ciphertext)> = (0..POOL)
        .map(|_| key_and_ct(DecapsulationKey::from_seed(&rng.array()), rng))
        .collect();
    worst.max(run(
        "decaps: fixed vs random secret key",
        samples,
        rng,
        [&fixed_keys, &random_keys],
        |(k, ct)| {
            black_box(k.decapsulate(black_box(ct)));
        },
    ))
}

fn decaps_1024_tests(samples: usize, rng: &mut SplitMix) -> f64 {
    use ml_kem::mlkem1024;
    let dk = mlkem1024::DecapsulationKey::from_seed(&rng.array());
    let ek = dk.encapsulation_key();
    let fixed_cts = vec![ek.encapsulate_derand(&rng.array()).0; POOL];
    let random_cts: Vec<mlkem1024::Ciphertext> = (0..POOL)
        .map(|_| ek.encapsulate_derand(&rng.array()).0)
        .collect();
    let mut worst = run(
        "1024 decaps: fixed vs random valid ciphertext",
        samples,
        rng,
        [&fixed_cts, &random_cts],
        |ct| {
            black_box(dk.decapsulate(black_box(ct)));
        },
    );
    let invalid_cts: Vec<mlkem1024::Ciphertext> = (0..POOL).map(|_| rng.array()).collect();
    worst = worst.max(run(
        "1024 decaps: valid vs rejected ciphertext",
        samples,
        rng,
        [&random_cts, &invalid_cts],
        |ct| {
            black_box(dk.decapsulate(black_box(ct)));
        },
    ));
    let key_and_ct = |k: mlkem1024::DecapsulationKey, rng: &mut SplitMix| {
        let ct = k.encapsulation_key().encapsulate_derand(&rng.array()).0;
        (k, ct)
    };
    let fixed = key_and_ct(mlkem1024::DecapsulationKey::from_seed(&rng.array()), rng);
    let fixed_keys = vec![fixed; POOL];
    let random_keys: Vec<(mlkem1024::DecapsulationKey, mlkem1024::Ciphertext)> = (0..POOL)
        .map(|_| key_and_ct(mlkem1024::DecapsulationKey::from_seed(&rng.array()), rng))
        .collect();
    worst.max(run(
        "1024 decaps: fixed vs random secret key",
        samples,
        rng,
        [&fixed_keys, &random_keys],
        |(k, ct)| {
            black_box(k.decapsulate(black_box(ct)));
        },
    ))
}

fn hybrid_key(rng: &mut SplitMix) -> xwing_mlkem::mlkem1024_p384::DecapsulationKey {
    loop {
        if let Ok(key) = xwing_mlkem::mlkem1024_p384::DecapsulationKey::from_seed(&rng.array()) {
            break key;
        }
    }
}

fn hybrid_ct(
    ek: &xwing_mlkem::mlkem1024_p384::EncapsulationKey,
    rng: &mut SplitMix,
) -> xwing_mlkem::mlkem1024_p384::Ciphertext {
    loop {
        if let Ok((ct, _)) = ek.encapsulate_derand(&rng.array()) {
            break ct;
        }
    }
}

fn hybrid_tests(samples: usize, rng: &mut SplitMix) -> f64 {
    use xwing_mlkem::mlkem1024_p384 as hybrid;
    let new_key = hybrid_key;
    let encapsulate = hybrid_ct;
    let dk = new_key(rng);
    let ek = dk.encapsulation_key();
    let fixed_cts = vec![encapsulate(&ek, rng); POOL];
    let random_cts: Vec<hybrid::Ciphertext> = (0..POOL).map(|_| encapsulate(&ek, rng)).collect();
    let mut worst = run(
        "hybrid: fixed vs random valid ciphertext",
        samples,
        rng,
        [&fixed_cts, &random_cts],
        |ct| {
            black_box(dk.decapsulate(black_box(ct)).ok());
        },
    );
    let rejected_cts: Vec<hybrid::Ciphertext> = random_cts
        .iter()
        .map(|ct| {
            let mut bad = *ct;
            bad[..1568].copy_from_slice(&rng.array::<1568>());
            bad
        })
        .collect();
    worst = worst.max(run(
        "hybrid: valid vs rejected ML-KEM half",
        samples,
        rng,
        [&random_cts, &rejected_cts],
        |ct| {
            black_box(dk.decapsulate(black_box(ct)).ok());
        },
    ));
    let key_and_ct = |rng: &mut SplitMix| {
        let k = new_key(rng);
        let ct = encapsulate(&k.encapsulation_key(), rng);
        (k, ct)
    };
    let fixed_keys = vec![key_and_ct(rng); POOL];
    let random_keys: Vec<(hybrid::DecapsulationKey, hybrid::Ciphertext)> =
        (0..POOL).map(|_| key_and_ct(rng)).collect();
    worst = worst.max(run(
        "hybrid: fixed vs random secret key",
        samples,
        rng,
        [&fixed_keys, &random_keys],
        |(k, ct)| {
            black_box(k.decapsulate(black_box(ct)).ok());
        },
    ));
    worst.max(hybrid_batch_test(samples / 4, rng))
}

fn hybrid_batch_test(samples: usize, rng: &mut SplitMix) -> f64 {
    use xwing_mlkem::mlkem1024_p384 as hybrid;
    let key_and_cts = |rng: &mut SplitMix| {
        let k = hybrid_key(rng);
        let ek = k.encapsulation_key();
        let cts: [hybrid::Ciphertext; 4] = core::array::from_fn(|_| hybrid_ct(&ek, rng));
        (k, cts)
    };
    let fixed_batches = vec![key_and_cts(rng); POOL];
    let random_batches: Vec<(hybrid::DecapsulationKey, [hybrid::Ciphertext; 4])> =
        (0..POOL).map(|_| key_and_cts(rng)).collect();
    run(
        "hybrid batch of 4: fixed vs random secret key",
        samples,
        rng,
        [&fixed_batches, &random_batches],
        |(k, cts)| {
            let _ = black_box(k.decapsulate_batch(black_box(cts)));
        },
    )
}

fn p384_half_tests(samples: usize, rng: &mut SplitMix) -> f64 {
    use ecc_p384::hybrid::{GENERATOR, exp, random_scalar};
    let scalar = |rng: &mut SplitMix| loop {
        if let Ok(k) = random_scalar(&rng.array::<48>()) {
            break k;
        }
    };
    let element = exp(&GENERATOR, &scalar(rng)).expect("a finite point");
    let mut one = [0u8; 48];
    one[47] = 1;
    let ones = vec![random_scalar(&one).expect("1 is a scalar"); POOL];
    let fixed = vec![scalar(rng); POOL];
    let random: Vec<_> = (0..POOL).map(|_| scalar(rng)).collect();
    let mut worst = 0.0f64;
    for (name, class_zero) in [
        ("p384 half: scalar 1 vs random scalar", &ones),
        ("p384 half: fixed vs random scalar", &fixed),
    ] {
        worst = worst.max(run(name, samples, rng, [class_zero, &random], |k| {
            black_box(exp(black_box(&element), black_box(k)).ok());
        }));
    }
    worst
}

const ONE_RHO_STREAM: u64 = 0x7268_6f00;
const Q: u32 = 3329;
const POLY_BYTES: usize = 384;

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

fn one_rho_key<const DK: usize>(
    base: &[u8; DK],
    k: usize,
    variant: usize,
    z: [u8; 32],
) -> [u8; DK] {
    assert!(DK == 2 * POLY_BYTES * k + 96 && variant < 512);
    let mut dk = *base;
    for poly in dk[..2 * POLY_BYTES * k].as_chunks_mut::<POLY_BYTES>().0 {
        let mut c = decode12(poly);
        shift(&mut c, variant % 256, variant >= 256);
        encode12(&c, poly);
    }
    let ek_end = 2 * POLY_BYTES * k + 32;
    let h = ml_kem::keccak::sha3_256(&dk[POLY_BYTES * k..ek_end]);
    dk[ek_end..ek_end + 32].copy_from_slice(&h);
    dk[ek_end + 32..].copy_from_slice(&z);
    dk
}

fn random_variant(rng: &mut SplitMix) -> usize {
    usize::try_from(rng.next() % 512).expect("below 512")
}

fn one_rho_tests(samples: usize, rng: &mut SplitMix) -> f64 {
    let worst = one_rho_768(samples, rng);
    worst.max(one_rho_1024(samples, rng))
}

fn one_rho_768(samples: usize, rng: &mut SplitMix) -> f64 {
    let base = DecapsulationKey::from_seed(&rng.array()).to_bytes();
    let build = |slot: &mut (DecapsulationKey, mlkem::Ciphertext), recipe: &Recipe| {
        let bytes = one_rho_key(&base, 3, recipe.variant, recipe.z);
        slot.0 = DecapsulationKey::from_bytes(&bytes).expect("the hash is recomputed");
        slot.1 = slot.0.encapsulation_key().encapsulate_derand(&recipe.m).0;
    };
    let recipe = |rng: &mut SplitMix| {
        let recipe = Recipe::draw(rng);
        let k = DecapsulationKey::from_bytes(&one_rho_key(&base, 3, recipe.variant, recipe.z))
            .expect("the hash is recomputed");
        let (ct, ss) = k.encapsulation_key().encapsulate_derand(&recipe.m);
        assert!(
            k.decapsulate(&ct).as_bytes() == ss.as_bytes(),
            "a genuine key pair"
        );
        (recipe, (k, ct))
    };
    let (fixed, slot) = recipe(rng);
    let fixed_keys = vec![fixed; POOL];
    let random_keys: Vec<Recipe> = (0..POOL).map(|_| recipe(rng).0).collect();
    let decaps = |(k, ct): &(DecapsulationKey, mlkem::Ciphertext)| {
        black_box(k.decapsulate(black_box(ct)));
    };
    let worst = run_filled(
        "decaps: fixed vs random secret (one rho)",
        samples,
        rng,
        [&fixed_keys, &random_keys],
        slot.clone(),
        build,
        decaps,
    );
    let random_copy = random_keys.clone();
    worst.max(run_filled(
        "decaps: null (same one-rho keys in both classes)",
        samples,
        rng,
        [&random_keys, &random_copy],
        slot,
        build,
        decaps,
    ))
}

fn one_rho_1024(samples: usize, rng: &mut SplitMix) -> f64 {
    use ml_kem::mlkem1024;
    let base = mlkem1024::DecapsulationKey::from_seed(&rng.array()).to_bytes();
    let build = |slot: &mut (mlkem1024::DecapsulationKey, mlkem1024::Ciphertext),
                 recipe: &Recipe| {
        let bytes = one_rho_key(&base, 4, recipe.variant, recipe.z);
        slot.0 = mlkem1024::DecapsulationKey::from_bytes(&bytes).expect("the hash is recomputed");
        slot.1 = slot.0.encapsulation_key().encapsulate_derand(&recipe.m).0;
    };
    let recipe = |rng: &mut SplitMix| {
        let recipe = Recipe::draw(rng);
        let k = mlkem1024::DecapsulationKey::from_bytes(&one_rho_key(
            &base,
            4,
            recipe.variant,
            recipe.z,
        ))
        .expect("the hash is recomputed");
        let (ct, ss) = k.encapsulation_key().encapsulate_derand(&recipe.m);
        assert!(
            k.decapsulate(&ct).as_bytes() == ss.as_bytes(),
            "a genuine key pair"
        );
        (recipe, (k, ct))
    };
    let (fixed, slot) = recipe(rng);
    let fixed_keys = vec![fixed; POOL];
    let random_keys: Vec<Recipe> = (0..POOL).map(|_| recipe(rng).0).collect();
    run_filled(
        "1024 decaps: fixed vs random secret (one rho)",
        samples,
        rng,
        [&fixed_keys, &random_keys],
        slot,
        build,
        |(k, ct): &(mlkem1024::DecapsulationKey, mlkem1024::Ciphertext)| {
            black_box(k.decapsulate(black_box(ct)));
        },
    )
}

#[derive(Clone, Copy)]
struct Recipe {
    variant: usize,
    z: [u8; 32],
    m: [u8; 32],
}

impl Recipe {
    fn draw(rng: &mut SplitMix) -> Self {
        let variant = random_variant(rng);
        let z = rng.array();
        let m = rng.array();
        Self { variant, z, m }
    }
}

fn expansion_tests(samples: usize, rng: &mut SplitMix) -> f64 {
    let base = DecapsulationKey::from_seed(&rng.array()).to_bytes();
    let fixed_dks = vec![base; POOL];
    let random_dks: Vec<[u8; mlkem::DECAPSULATION_KEY_LEN]> = (0..POOL)
        .map(|_| {
            let mut dk = base;
            let other = DecapsulationKey::from_seed(&rng.array()).to_bytes();
            dk[..1152].copy_from_slice(&other[..1152]);
            dk[2368..].copy_from_slice(&rng.array::<32>());
            dk
        })
        .collect();
    let worst = run(
        "expand: fixed vs random secret (from_bytes)",
        samples,
        rng,
        [&fixed_dks, &random_dks],
        |bytes| {
            black_box(DecapsulationKey::from_bytes(black_box(bytes)).ok());
        },
    );

    let d: [u8; 32] = rng.array();
    let seed_with = |z: [u8; 32]| {
        let mut s = [0u8; 64];
        s[..32].copy_from_slice(&d);
        s[32..].copy_from_slice(&z);
        s
    };
    let fixed_seeds = vec![seed_with(rng.array()); POOL];
    let random_seeds: Vec<[u8; 64]> = (0..POOL).map(|_| seed_with(rng.array())).collect();
    worst.max(run(
        "expand: fixed vs random z (from_seed)",
        samples,
        rng,
        [&fixed_seeds, &random_seeds],
        |seed| {
            black_box(DecapsulationKey::from_seed(black_box(seed)));
        },
    ))
}

fn xwing_tests(samples: usize, rng: &mut SplitMix) -> f64 {
    use xwing_mlkem::xwing;
    let dk = xwing::DecapsulationKey::from_seed(&rng.array());
    let ek = dk.encapsulation_key();
    let fixed_cts = vec![ek.encapsulate_derand(&rng.array()).0; POOL];
    let random_cts: Vec<xwing::Ciphertext> = (0..POOL)
        .map(|_| ek.encapsulate_derand(&rng.array()).0)
        .collect();
    let mut worst = run(
        "xwing: fixed vs random valid ciphertext",
        samples,
        rng,
        [&fixed_cts, &random_cts],
        |ct| {
            black_box(dk.decapsulate(black_box(ct)));
        },
    );
    let invalid_cts: Vec<xwing::Ciphertext> = (0..POOL).map(|_| rng.array()).collect();
    worst = worst.max(run(
        "xwing: valid vs rejected ciphertext",
        samples,
        rng,
        [&random_cts, &invalid_cts],
        |ct| {
            black_box(dk.decapsulate(black_box(ct)));
        },
    ));
    let key_and_ct = |k: xwing::DecapsulationKey, rng: &mut SplitMix| {
        let ct = k.encapsulation_key().encapsulate_derand(&rng.array()).0;
        (k, ct)
    };
    let fixed = key_and_ct(xwing::DecapsulationKey::from_seed(&rng.array()), rng);
    let fixed_keys = vec![fixed; POOL];
    let random_keys: Vec<(xwing::DecapsulationKey, xwing::Ciphertext)> = (0..POOL)
        .map(|_| key_and_ct(xwing::DecapsulationKey::from_seed(&rng.array()), rng))
        .collect();
    worst.max(run(
        "xwing: fixed vs random secret key",
        samples,
        rng,
        [&fixed_keys, &random_keys],
        |(k, ct)| {
            black_box(k.decapsulate(black_box(ct)));
        },
    ))
}

fn control(samples: usize, rng: &mut SplitMix) {
    let a = vec![7u8; 1 << 14];
    let mut differs = a.clone();
    differs[0] ^= 1;
    let t = run(
        "control: early-exit == (must show a leak)",
        samples,
        rng,
        [&vec![a.clone(); POOL], &vec![differs; POOL]],
        |other| {
            black_box(black_box(&a) == black_box(other));
        },
    );
    if t <= THRESHOLD {
        println!("the control did not detect its leak, so this run cannot detect one either");
        std::process::exit(2);
    }
}
