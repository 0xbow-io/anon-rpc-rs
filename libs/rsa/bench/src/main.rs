mod vectors;

use std::hint::black_box;
use std::time::Instant;

#[cfg(not(target_arch = "wasm32"))]
use aws_lc_rs::signature::{self, RsaPublicKeyComponents};
use ecc_field::Modulus;
use rsa::{BoxedUint, Pkcs1v15Sign, Pss};
use rsa_bench_meter::{counting, stack};
use rsa_verify::asn1::{
    AlgorithmIdentifier, AlgorithmParameters, HashAlgorithm, ID_MGF1, ID_RSASSA_PSS, Integer,
    MaskGenAlgorithm, MaskGenParameters, Oid, RsassaPssParams, SimpleParameters,
};
use rsa_verify::{PublicKey, tls, x509};
use sha2::Digest as _;

const USAGE: &str = "usage: ops <ours|aws-lc|ring|rustcrypto> <pss|pkcs1>-<bits> <iterations>
       ops <ours|rustcrypto> unprefixed-<1024|2048> <iterations>
       ops ours <key|modulus|power>-<bits> <iterations>
       ops ours identifiers <iterations>
       ops stack <impl> <op>";
const STACK_RUNS: usize = 3;
const E: [u8; 3] = [0x01, 0x00, 0x01];
const ID_SHA256: Oid<'static> = Oid(&[0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01]);

fn hex(text: &str) -> Vec<u8> {
    ct_hex::decode(text.as_bytes(), ct_hex::Alphabet::Either).expect("the vectors are hex")
}

fn verify(imp: &str, pss: bool, n: &[u8], message: &[u8], signature: &[u8]) -> Option<bool> {
    let verified = match imp {
        "ours" => {
            let key = PublicKey::new(n, &E).expect("the key is valid");
            if pss {
                tls::RSA_PSS_RSAE_SHA256.verify(&key, message, signature)
            } else {
                tls::RSA_PKCS1_SHA256.verify(&key, message, signature)
            }
            .is_ok()
        }
        #[cfg(not(target_arch = "wasm32"))]
        "aws-lc" => {
            let params = if pss {
                &signature::RSA_PSS_2048_8192_SHA256
            } else {
                &signature::RSA_PKCS1_2048_8192_SHA256
            };
            RsaPublicKeyComponents { n, e: &E[..] }
                .verify(params, message, signature)
                .is_ok()
        }
        #[cfg(not(target_arch = "wasm32"))]
        "ring" => {
            let params = if pss {
                &ring::signature::RSA_PSS_2048_8192_SHA256
            } else {
                &ring::signature::RSA_PKCS1_2048_8192_SHA256
            };
            ring::signature::RsaPublicKeyComponents { n, e: &E[..] }
                .verify(params, message, signature)
                .is_ok()
        }
        "rustcrypto" => {
            let key = rsa::PublicKey::new(
                BoxedUint::from_be_slice_vartime(n),
                BoxedUint::from_be_slice_vartime(&E),
            )
            .expect("the key is valid");
            let hashed = sha2::Sha256::digest(message);
            if pss {
                key.verify(Pss::<sha2::Sha256>::new(), &hashed, signature)
            } else {
                key.verify(Pkcs1v15Sign::new::<sha2::Sha256>(), &hashed, signature)
            }
            .is_ok()
        }
        _ => return None,
    };
    Some(verified)
}

fn limbs<const N: usize>(octets: &[u8]) -> [u64; N] {
    let mut out = [0u64; N];
    for (limb, word) in out.iter_mut().zip(octets.rchunks(8)) {
        *limb = word.iter().fold(0, |x, octet| (x << 8) | u64::from(*octet));
    }
    out
}

fn modulus<const N: usize>(n: &[u8]) -> Box<dyn Fn()> {
    let n = limbs::<N>(n);
    Box::new(move || {
        let modulus = Modulus::new_public(black_box(&n));
        assert!(black_box(modulus).is_some(), "the modulus is odd");
    })
}

fn power<const N: usize>(n: &[u8], s: &[u8]) -> Box<dyn Fn()> {
    let modulus = Modulus::new_public(&limbs::<N>(n)).expect("the modulus is odd");
    let (s, e) = (limbs::<N>(s), limbs::<N>(&E));
    Box::new(move || {
        let power = modulus.pow_public(black_box(&s), black_box(&e));
        assert!(black_box(power).is_some(), "the signature is below n");
    })
}

fn identifiers() -> Box<dyn Fn()> {
    let sha256 = HashAlgorithm {
        algorithm: ID_SHA256,
        parameters: SimpleParameters::Null,
    };
    let identifier = AlgorithmIdentifier {
        algorithm: ID_RSASSA_PSS,
        parameters: AlgorithmParameters::RsassaPss(RsassaPssParams {
            hash_algorithm: Some(sha256),
            mask_gen_algorithm: Some(MaskGenAlgorithm {
                algorithm: ID_MGF1,
                parameters: MaskGenParameters::HashAlgorithm(sha256),
            }),
            salt_length: Some(Integer(&[32])),
            trailer_field: None,
        }),
    };
    Box::new(move || {
        let key = x509::key_algorithm(black_box(&identifier)).expect("the key's identifier");
        let signature = x509::signature_algorithm(black_box(&identifier)).expect("the signature's");
        assert_eq!(x509::signature_allowed(&key, &signature), Ok(()));
    })
}

const TOR_DATA_OCTETS: usize = 32;

fn unprefixed(imp: &'static str, bits: usize) -> Option<Box<dyn Fn()>> {
    let vector = vectors::unprefixed(bits, TOR_DATA_OCTETS)?;
    let (n, data, signature) = (hex(vector.n), hex(vector.data), hex(vector.signature));
    let verify: fn(&[u8], &[u8], &[u8]) -> bool = match imp {
        "ours" => |n, data, signature| {
            let key = PublicKey::new(n, &E).expect("the key is valid");
            rsa_verify::verify_pkcs1v15_unprefixed(&key, data, signature).is_ok()
        },
        "rustcrypto" => |n, data, signature| {
            let key = rsa::PublicKey::new(
                BoxedUint::from_be_slice_vartime(n),
                BoxedUint::from_be_slice_vartime(&E),
            )
            .expect("the key is valid");
            key.verify(Pkcs1v15Sign::new_unprefixed(), data, signature)
                .is_ok()
        },
        _ => return None,
    };
    assert!(verify(&n, &data, &signature), "the vector verifies");
    Some(Box::new(move || {
        assert!(verify(
            black_box(&n),
            black_box(&data),
            black_box(&signature)
        ));
    }))
}

fn operation(imp: &'static str, op: &str) -> Option<Box<dyn Fn()>> {
    if imp == "ours" && op == "identifiers" {
        return Some(identifiers());
    }
    if let Some(bits) = op.strip_prefix("unprefixed-") {
        return unprefixed(imp, bits.parse().ok()?);
    }
    let (scheme, bits) = op.split_once('-')?;
    let bits: usize = bits.parse().ok()?;
    let vector = vectors::VECTORS.iter().find(|v| v.bits == bits)?;
    let n = hex(vector.n);
    let (pss, signature) = match scheme {
        "pkcs1" => (false, hex(vector.pkcs1)),
        "pss" | "key" | "modulus" | "power" => (true, hex(vector.pss)),
        _ => return None,
    };
    match (scheme, imp, bits) {
        ("pss" | "pkcs1", _, _) => {}
        ("key", "ours", _) => {
            return Some(Box::new(move || {
                let key = PublicKey::new(black_box(&n), black_box(&E));
                assert!(black_box(key).is_ok(), "the key is valid");
            }));
        }
        ("modulus", "ours", 2048) => return Some(modulus::<32>(&n)),
        ("modulus", "ours", 3072) => return Some(modulus::<48>(&n)),
        ("modulus", "ours", 4096) => return Some(modulus::<64>(&n)),
        ("modulus", "ours", 8192) => return Some(modulus::<128>(&n)),
        ("power", "ours", 2048) => return Some(power::<32>(&n, &signature)),
        ("power", "ours", 3072) => return Some(power::<48>(&n, &signature)),
        ("power", "ours", 4096) => return Some(power::<64>(&n, &signature)),
        ("power", "ours", 8192) => return Some(power::<128>(&n, &signature)),
        _ => return None,
    }
    let message = vectors::message();
    verify(imp, pss, &n, &message, &signature)?;
    Some(Box::new(move || {
        let verified = verify(
            imp,
            pss,
            black_box(&n),
            black_box(&message),
            black_box(&signature),
        );
        assert_eq!(verified, Some(true), "the vector verifies");
    }))
}

fn implementation(name: &str) -> Option<&'static str> {
    ["ours", "aws-lc", "ring", "rustcrypto"]
        .into_iter()
        .find(|imp| *imp == name)
}

fn stack_of(operation: &dyn Fn()) -> usize {
    operation();
    (0..STACK_RUNS)
        .map(|_| stack::written(&mut || operation()))
        .max()
        .expect("at least one run")
}

fn run(args: &[String]) -> Option<()> {
    if let [mode, imp, op] = args
        && mode == "stack"
    {
        let bytes = stack_of(&*operation(implementation(imp)?, op)?);
        println!("stack_bytes {bytes}");
        println!("stack_margin {}", stack::MARGIN);
        return Some(());
    }
    let [imp, op, iterations] = args else {
        return None;
    };
    let iterations: u64 = iterations.parse().ok()?;
    let operation = operation(implementation(imp)?, op)?;
    operation();
    #[expect(clippy::disallowed_methods, reason = "the bench times the operation")]
    let start = Instant::now();
    let ((), allocations, bytes) = counting::count(|| {
        for _ in 0..iterations {
            operation();
        }
    });
    let per_op = start.elapsed().as_nanos() / u128::from(iterations.max(1));
    println!("wall_ns_per_op {per_op}");
    println!("heap_allocations {allocations}");
    println!("heap_bytes {bytes}");
    Some(())
}

fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if run(&args).is_none() {
        eprintln!("{USAGE}");
        return std::process::ExitCode::FAILURE;
    }
    std::process::ExitCode::SUCCESS
}
