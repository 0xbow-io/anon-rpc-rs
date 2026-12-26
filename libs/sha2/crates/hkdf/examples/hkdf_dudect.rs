use std::hint::black_box;

use hkdf::Hkdf;
use sha2_hmac::Sha256;

#[path = "../../../examples/dudect_harness.rs"]
mod harness;

use harness::{SplitMix, THRESHOLD, classes, control, run};

const DEFAULT_SAMPLES: usize = 5_000_000;
const KEY: usize = 32;
const OKM: usize = 64;
const SALT: &[u8] = b"privacy-pools salt";
const INFO: &[u8] = b"privacy-pools info";

#[inline(never)]
fn probe_hkdf(ikm: &[u8; KEY], okm: &mut [u8; OKM]) {
    Hkdf::<Sha256>::new(Some(SALT), ikm)
        .expand(INFO, okm)
        .expect("below the bound");
}

#[inline(never)]
fn probe_hkdf_from_prk(prk: &[u8; KEY], okm: &mut [u8; OKM]) {
    Hkdf::<Sha256>::from_prk(prk)
        .expect("a HashLen PRK")
        .expand(INFO, okm)
        .expect("below the bound");
}

fn derivation_tests(samples: usize, rng: &mut SplitMix) -> f64 {
    let secrets = classes(rng.array::<KEY>(), || rng.array());
    let worst = run(
        "hkdf-sha256: fixed vs random ikm",
        samples,
        rng,
        &secrets,
        |input| {
            let mut okm = [0u8; OKM];
            probe_hkdf(black_box(input), &mut okm);
            black_box(okm);
        },
    );
    worst.max(run(
        "hkdf-sha256 from_prk: fixed vs random prk",
        samples,
        rng,
        &secrets,
        |input| {
            let mut okm = [0u8; OKM];
            probe_hkdf_from_prk(black_box(input), &mut okm);
            black_box(okm);
        },
    ))
}

fn main() {
    let samples: usize = std::env::args()
        .nth(1)
        .and_then(|a| a.parse().ok())
        .unwrap_or(DEFAULT_SAMPLES);
    let dit = std::env::args().nth(2).is_none_or(|a| a != "nodit");
    let _dit = dit.then(ecc_field::dit::Guard::set);
    let mut rng = SplitMix(0x6475_6465_6374);
    println!("{samples} samples per test, threshold |t| > {THRESHOLD}, DIT held: {dit}");
    let worst = derivation_tests(samples, &mut rng);
    control(samples / 4, &mut rng);
    println!("max |t| over the HKDF tests: {worst:.2}");
    if worst > THRESHOLD {
        std::process::exit(1);
    }
}
