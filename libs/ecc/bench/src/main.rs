mod counting;
mod ecdsa;
mod rivals;

use std::hint::black_box;
use std::time::Instant;

use ecc_p384::{FieldElement, PublicKey, Scalar, SecretKey, hybrid};
use fiat_crypto::p384_64::{
    fiat_p384_montgomery_domain_field_element as FiatElement, fiat_p384_mul, fiat_p384_square,
};
use p384::elliptic_curve::sec1::{FromSec1Point as _, ToSec1Point as _};

type P384Field = <p384::NistP384 as p384::elliptic_curve::hazmat::FieldArithmetic>::FieldElement;

const POOL: usize = 8;
const FIELD_OPS: [&str; 3] = ["field-mul", "field-square", "field-invert"];
const FIAT_OPS: [&str; 2] = ["field-mul", "field-square"];
const GROUP_OPS: [&str; 7] = [
    "mul-fixed",
    "ecdh",
    "exp",
    "exp-generator",
    "exp-batch-1",
    "exp-batch-16",
    "exp-batch-64",
];
const USAGE: &str = "usage: ops <ours|p384|fiat|theirs> <op> <iterations>";

fn values() -> Vec<[u8; 48]> {
    (0..POOL)
        .map(|i| {
            core::array::from_fn(|j| {
                let byte = (i * 131 + j * 7 + 3) % 251;
                u8::try_from(byte).expect("below 251")
            })
        })
        .map(|mut value: [u8; 48]| {
            value[0] = 0x7f;
            value
        })
        .collect()
}

fn ours_field(op: &str, iterations: u64) -> Option<()> {
    let pool = values();
    let (mut x, _) = FieldElement::from_be_bytes(&pool[0]);
    let (y, _) = FieldElement::from_be_bytes(&pool[1]);
    let y = black_box(y);
    for _ in 0..iterations {
        x = match op {
            "field-mul" => x.mul(&y),
            "field-square" => x.square(),
            "field-invert" => x.invert(),
            _ => return None,
        };
    }
    black_box(x);
    Some(())
}

fn p384_field(op: &str, iterations: u64) -> Option<()> {
    let pool = values();
    let element = |value: &[u8; 48]| {
        let bytes: p384::FieldBytes = value.iter().copied().collect();
        P384Field::from_bytes(&bytes).unwrap()
    };
    let (mut x, y) = (element(&pool[0]), black_box(element(&pool[1])));
    for _ in 0..iterations {
        x = match op {
            "field-mul" => x.multiply(&y),
            "field-square" => x.square(),
            "field-invert" => x.invert().unwrap(),
            _ => return None,
        };
    }
    black_box(x);
    Some(())
}

fn fiat_field(op: &str, iterations: u64) -> Option<()> {
    let mut x = FiatElement([0x1234_5678_9abc_def0, 1, 2, 3, 4, 0x0fff_ffff_ffff_ffff]);
    let y = black_box(FiatElement([5, 6, 7, 8, 9, 0x0eee_eeee_eeee_eeee]));
    let mut out = FiatElement([0; 6]);
    for _ in 0..iterations {
        match op {
            "field-mul" => fiat_p384_mul(&mut out, &x, &y),
            "field-square" => fiat_p384_square(&mut out, &x),
            _ => return None,
        }
        x = FiatElement(out.0);
    }
    black_box(x.0);
    Some(())
}

fn ours_group(op: &str, iterations: u64) -> Option<()> {
    let keys: Vec<SecretKey> = values()
        .iter()
        .map(|value| SecretKey::from_bytes(value).unwrap())
        .collect();
    let publics: Vec<PublicKey> = keys.iter().rev().map(SecretKey::public_key).collect();
    let elements: Vec<[u8; hybrid::NELEM]> = publics
        .iter()
        .map(|key| key.point().to_uncompressed())
        .collect();
    let scalars: Vec<Scalar> = keys.iter().map(|key| *key.scalar()).collect();
    for iteration in 0..iterations {
        let iteration = usize::try_from(iteration).expect("iterations fit usize");
        let i = iteration % POOL;
        match op {
            "mul-fixed" => {
                black_box(black_box(&keys[i]).public_key());
            }
            "ecdh" => {
                black_box(keys[i].diffie_hellman(black_box(&publics[i])).unwrap());
            }
            "exp" => {
                black_box(hybrid::exp(black_box(&elements[i]), &scalars[i]).unwrap());
            }
            "exp-generator" => {
                black_box(hybrid::exp(&hybrid::GENERATOR, &scalars[i]).unwrap());
            }
            "exp-batch-1" => ours_batch::<1>(&elements, &scalars[i], iteration),
            "exp-batch-16" => ours_batch::<16>(&elements, &scalars[i], iteration),
            "exp-batch-64" => ours_batch::<64>(&elements, &scalars[i], iteration),
            _ => return None,
        }
    }
    Some(())
}

fn ours_batch<const B: usize>(elements: &[[u8; hybrid::NELEM]], scalar: &Scalar, start: usize) {
    if !start.is_multiple_of(B) {
        return;
    }
    let batch: [[u8; hybrid::NELEM]; B] = core::array::from_fn(|j| elements[(start + j) % POOL]);
    for result in hybrid::exp_batch(black_box(&batch), scalar) {
        black_box(result.unwrap());
    }
}

fn p384_group(op: &str, iterations: u64) -> Option<()> {
    let keys: Vec<p384::SecretKey> = values()
        .iter()
        .map(|value| p384::SecretKey::from_bytes(&value.iter().copied().collect()).unwrap())
        .collect();
    let publics: Vec<p384::PublicKey> =
        keys.iter().rev().map(p384::SecretKey::public_key).collect();
    let elements: Vec<Vec<u8>> = publics
        .iter()
        .map(|key| key.to_sec1_point(false).as_bytes().to_vec())
        .collect();
    let scalars: Vec<p384::Scalar> = keys.iter().map(|key| *key.to_nonzero_scalar()).collect();
    for iteration in 0..iterations {
        let iteration = usize::try_from(iteration).expect("iterations fit usize");
        let i = iteration % POOL;
        match op {
            "mul-fixed" => {
                black_box(black_box(&keys[i]).public_key());
            }
            "ecdh" => {
                black_box(p384::ecdh::diffie_hellman(
                    keys[i].to_nonzero_scalar(),
                    black_box(&publics[i]).as_affine(),
                ));
            }
            "exp" => {
                black_box(p384_exp(black_box(&elements[i]), &scalars[i]));
            }
            "exp-generator" => {
                let product = (p384::ProjectivePoint::GENERATOR * scalars[i]).to_affine();
                black_box(product.to_sec1_point(false));
            }
            "exp-batch-1" => p384_batch::<1>(&elements, &scalars[i], iteration),
            "exp-batch-16" => p384_batch::<16>(&elements, &scalars[i], iteration),
            "exp-batch-64" => p384_batch::<64>(&elements, &scalars[i], iteration),
            _ => return None,
        }
    }
    Some(())
}

fn p384_batch<const B: usize>(elements: &[Vec<u8>], scalar: &p384::Scalar, start: usize) {
    if !start.is_multiple_of(B) {
        return;
    }
    for j in 0..B {
        black_box(p384_exp(black_box(&elements[(start + j) % POOL]), scalar));
    }
}

fn p384_exp(element: &[u8], scalar: &p384::Scalar) -> p384::Sec1Point {
    let encoded = p384::Sec1Point::from_bytes(element).unwrap();
    let point = p384::AffinePoint::from_sec1_point(&encoded).unwrap();
    (p384::ProjectivePoint::from(point) * scalar)
        .to_affine()
        .to_sec1_point(false)
}

fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [imp, op, iterations] = args.as_slice() else {
        eprintln!("{USAGE}");
        return std::process::ExitCode::FAILURE;
    };
    let Ok(iterations) = iterations.parse::<u64>() else {
        eprintln!("{USAGE}");
        return std::process::ExitCode::FAILURE;
    };
    let start = Instant::now();
    let (ran, allocations, bytes) = counting::count(|| match imp.as_str() {
        "ours" if FIELD_OPS.contains(&op.as_str()) => ours_field(op, iterations),
        "ours" if GROUP_OPS.contains(&op.as_str()) => ours_group(op, iterations),
        "p384" if FIELD_OPS.contains(&op.as_str()) => p384_field(op, iterations),
        "p384" if GROUP_OPS.contains(&op.as_str()) => p384_group(op, iterations),
        "ours" if ecdsa::OPS.contains(&op.as_str()) => ecdsa::ours(op, iterations),
        "theirs" if ecdsa::OPS.contains(&op.as_str()) => ecdsa::theirs(op, iterations),
        "ours" if rivals::UNCLAMPED_OPS.contains(&op.as_str()) => {
            rivals::ours_unclamped(op, iterations)
        }
        "dalek4" => rivals::dalek_unclamped(op, iterations),
        "ours" if op.starts_with("x25519") || op == "edwards-mul" || op.ends_with("-ecdh-full") => {
            rivals::ours(op, iterations)
        }
        "dalek" if rivals::OPS.contains(&op.as_str()) => rivals::dalek(op, iterations),
        #[cfg(not(target_arch = "wasm32"))]
        "ring" if rivals::OPS.contains(&op.as_str()) => rivals::ring(op, iterations),
        #[cfg(not(target_arch = "wasm32"))]
        "awslc" if rivals::OPS.contains(&op.as_str()) => rivals::awslc(op, iterations),
        "fiat" if FIAT_OPS.contains(&op.as_str()) => fiat_field(op, iterations),
        _ => None,
    });
    let elapsed = start.elapsed().as_nanos();
    if ran.is_none() {
        eprintln!("ops: {imp} has no operation {op}");
        return std::process::ExitCode::FAILURE;
    }
    let per_op = |total: u128| total / u128::from(iterations.max(1));
    println!("wall_ns_per_op {}", per_op(elapsed));
    println!("heap_allocations {allocations}");
    println!("heap_bytes {bytes}");
    std::process::ExitCode::SUCCESS
}
