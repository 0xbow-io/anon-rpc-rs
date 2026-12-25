use std::hint::black_box;

use sha2_hmac::{
    Hmac, SHA256_IV, SHA512_IV, Sha256, Sha512, hmac, mgf1, sha256_compress,
    sha256_compress_portable, sha512_compress, sha512_compress_portable,
};

#[path = "../../../examples/dudect_harness.rs"]
mod harness;

use harness::{SplitMix, THRESHOLD, classes, control, run};

const DEFAULT_SAMPLES: usize = 5_000_000;
const KEY: usize = 32;
const LONG_KEY: usize = 100;
const MASK: usize = 223;
const MESSAGE: [u8; 64] = [0x5a; 64];

#[inline(never)]
fn probe_hmac256(key: &[u8; KEY]) -> [u8; 32] {
    hmac::<Sha256>(key, &MESSAGE)
}

#[inline(never)]
fn probe_hmac256_long_key(key: &[u8; LONG_KEY]) -> [u8; 32] {
    hmac::<Sha256>(key, &MESSAGE)
}

#[inline(never)]
fn probe_hmac512(key: &[u8; 64]) -> [u8; 64] {
    hmac::<Sha512>(key, &MESSAGE)
}

#[inline(never)]
fn probe_verify(tag: &[u8; 32]) -> bool {
    let mut mac = Hmac::<Sha256>::new(&[0x0b; KEY]);
    mac.update(&MESSAGE);
    mac.verify(tag).is_ok()
}

#[inline(never)]
fn probe_verify_truncated(tag: &[u8; 16]) -> bool {
    let mut mac = Hmac::<Sha256>::new(&[0x0b; KEY]);
    mac.update(&MESSAGE);
    mac.verify_truncated(tag).is_ok()
}

#[inline(never)]
fn probe_mgf1(seed: &[u8; KEY], mask: &mut [u8; MASK]) {
    mgf1::<Sha256>(seed, mask).expect("below the bound");
}

#[inline(never)]
fn probe_compress256(state: &mut [u32; 8], block: &[[u8; 64]; 1]) {
    sha256_compress(state, block);
}

#[inline(never)]
fn probe_compress256_portable(state: &mut [u32; 8], block: &[[u8; 64]; 1]) {
    sha256_compress_portable(state, block);
}

#[inline(never)]
fn probe_compress512(state: &mut [u64; 8], block: &[[u8; 128]; 1]) {
    sha512_compress(state, block);
}

#[inline(never)]
fn probe_compress512_portable(state: &mut [u64; 8], block: &[[u8; 128]; 1]) {
    sha512_compress_portable(state, block);
}

fn mac_tests(samples: usize, rng: &mut SplitMix) -> f64 {
    let keys = classes(rng.array::<KEY>(), || rng.array());
    let mut worst = run(
        "hmac-sha256: fixed vs random key",
        samples,
        rng,
        &keys,
        |input| {
            black_box(probe_hmac256(black_box(input)));
        },
    );
    let long_keys = classes(rng.array::<LONG_KEY>(), || rng.array());
    worst = worst.max(run(
        "hmac-sha256: fixed vs random 100-byte key",
        samples,
        rng,
        &long_keys,
        |input| {
            black_box(probe_hmac256_long_key(black_box(input)));
        },
    ));
    let one_key = classes(long_keys[0][0], || long_keys[0][0]);
    worst = worst.max(run(
        "hmac-sha256: null, one 100-byte key in both",
        samples,
        rng,
        &one_key,
        |input| {
            black_box(probe_hmac256_long_key(black_box(input)));
        },
    ));
    let keys64 = classes(rng.array::<64>(), || rng.array());
    worst = worst.max(run(
        "hmac-sha512: fixed vs random key",
        samples,
        rng,
        &keys64,
        |input| {
            black_box(probe_hmac512(black_box(input)));
        },
    ));
    let right = hmac::<Sha256>(&[0x0b; KEY], &MESSAGE);
    let tags = classes(right, || rng.array());
    worst = worst.max(run(
        "hmac verify: right vs random tag",
        samples,
        rng,
        &tags,
        |input| {
            black_box(probe_verify(black_box(input)));
        },
    ));
    let mut short = [0u8; 16];
    short.copy_from_slice(&right[..16]);
    let short_tags = classes(short, || rng.array());
    worst.max(run(
        "hmac verify_truncated: right vs random tag",
        samples,
        rng,
        &short_tags,
        |input| {
            black_box(probe_verify_truncated(black_box(input)));
        },
    ))
}

fn mask_tests(samples: usize, rng: &mut SplitMix) -> f64 {
    let secrets = classes(rng.array::<KEY>(), || rng.array());
    run(
        "mgf1-sha256: fixed vs random seed",
        samples,
        rng,
        &secrets,
        |input| {
            let mut mask = [0u8; MASK];
            probe_mgf1(black_box(input), &mut mask);
            black_box(mask);
        },
    )
}

fn compression_tests(samples: usize, rng: &mut SplitMix) -> f64 {
    let blocks = classes([rng.array::<64>()], || [rng.array()]);
    let mut worst = run(
        "sha256 compress: fixed vs random block",
        samples,
        rng,
        &blocks,
        |input| {
            let mut state = SHA256_IV;
            probe_compress256(black_box(&mut state), black_box(input));
            black_box(state);
        },
    );
    worst = worst.max(run(
        "sha256 compress portable: fixed vs random",
        samples,
        rng,
        &blocks,
        |input| {
            let mut state = SHA256_IV;
            probe_compress256_portable(black_box(&mut state), black_box(input));
            black_box(state);
        },
    ));
    let blocks = classes([rng.array::<128>()], || [rng.array()]);
    worst = worst.max(run(
        "sha512 compress: fixed vs random block",
        samples,
        rng,
        &blocks,
        |input| {
            let mut state = SHA512_IV;
            probe_compress512(black_box(&mut state), black_box(input));
            black_box(state);
        },
    ));
    worst.max(run(
        "sha512 compress portable: fixed vs random",
        samples,
        rng,
        &blocks,
        |input| {
            let mut state = SHA512_IV;
            probe_compress512_portable(black_box(&mut state), black_box(input));
            black_box(state);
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
    let worst = mac_tests(samples, &mut rng)
        .max(mask_tests(samples, &mut rng))
        .max(compression_tests(samples, &mut rng));
    control(samples / 4, &mut rng);
    println!("max |t| over the SHA-2 tests: {worst:.2}");
    if worst > THRESHOLD {
        std::process::exit(1);
    }
}
