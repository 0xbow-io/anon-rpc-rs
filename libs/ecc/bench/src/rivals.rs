use std::hint::black_box;

use crate::{POOL, values};

pub(crate) const UNCLAMPED_OPS: [&str; 6] = [
    "x25519-unclamped",
    "x25519-base-unclamped",
    "x25519-integer",
    "scalar-wide",
    "scalar-reduced",
    "scalar-mul",
];

pub(crate) const OPS: [&str; 10] = [
    "p256-verify",
    "p256-ecdh",
    "p256-ecdh-full",
    "p384-ecdh-full",
    "p384-verify-message",
    "sha256-32",
    "x25519-base",
    "x25519",
    "x25519-full",
    "edwards-mul",
];

fn edwards_points() -> Vec<[u8; 32]> {
    scalars()
        .iter()
        .map(|k| ecc_25519::EdwardsPoint::mul_base(k).compress())
        .collect()
}

#[cfg(not(target_arch = "wasm32"))]
struct Signed {
    public: Vec<u8>,
    message: [u8; 32],
    signature: Vec<u8>,
}

#[cfg(not(target_arch = "wasm32"))]
fn signed_ring() -> Vec<Signed> {
    use ring::rand::SystemRandom;
    use ring::signature::{ECDSA_P256_SHA256_FIXED_SIGNING, EcdsaKeyPair, KeyPair as _};
    let rng = SystemRandom::new();
    values()
        .iter()
        .map(|value| {
            let pkcs8 =
                EcdsaKeyPair::generate_pkcs8(&ECDSA_P256_SHA256_FIXED_SIGNING, &rng).unwrap();
            let pair =
                EcdsaKeyPair::from_pkcs8(&ECDSA_P256_SHA256_FIXED_SIGNING, pkcs8.as_ref(), &rng)
                    .unwrap();
            let message: [u8; 32] = *value.first_chunk().expect("48 octets");
            let signature = pair.sign(&rng, &message).unwrap().as_ref().to_vec();
            Signed {
                public: pair.public_key().as_ref().to_vec(),
                message,
                signature,
            }
        })
        .collect()
}

fn pooled(iterations: u64, mut op: impl FnMut(usize)) {
    for iteration in 0..iterations {
        op(usize::try_from(iteration).expect("iterations fit usize") % POOL);
    }
}

fn scalars() -> Vec<[u8; 32]> {
    values()
        .iter()
        .map(|v| *v.first_chunk().expect("48 octets"))
        .collect()
}

pub(crate) fn ours(op: &str, count: u64) -> Option<()> {
    let keys = scalars();
    let peers: Vec<[u8; 32]> = keys.iter().map(x25519::x25519_base).collect();
    match op {
        "x25519-base" => pooled(count, |i| {
            black_box(x25519::x25519_base(black_box(&keys[i])));
        }),
        "x25519" => pooled(count, |i| {
            black_box(x25519::x25519(black_box(&keys[i]), &peers[POOL - 1 - i]));
        }),
        "x25519-full" => pooled(count, |i| {
            black_box(x25519::x25519_base(black_box(&keys[i])));
            black_box(x25519::x25519(black_box(&keys[i]), &peers[POOL - 1 - i]));
        }),
        "p256-ecdh-full" => {
            let peers: Vec<ecc_p256::PublicKey> = scalars()
                .iter()
                .map(|k| ecc_p256::SecretKey::from_bytes(k).unwrap().public_key())
                .collect();
            pooled(count, |i| {
                let key = ecc_p256::SecretKey::from_bytes(black_box(&keys[i])).unwrap();
                black_box(key.public_key());
                black_box(key.diffie_hellman(&peers[POOL - 1 - i]).unwrap());
            });
        }
        "p384-ecdh-full" => {
            let secrets: Vec<[u8; 48]> = values();
            let peers: Vec<ecc_p384::PublicKey> = secrets
                .iter()
                .map(|k| ecc_p384::SecretKey::from_bytes(k).unwrap().public_key())
                .collect();
            pooled(count, |i| {
                let key = ecc_p384::SecretKey::from_bytes(black_box(&secrets[i])).unwrap();
                black_box(key.public_key());
                black_box(key.diffie_hellman(&peers[POOL - 1 - i]).unwrap());
            });
        }
        "edwards-mul" => {
            let points: Vec<ecc_25519::EdwardsPoint> = edwards_points()
                .iter()
                .map(|p| ecc_25519::EdwardsPoint::decompress(p, false).unwrap())
                .collect();
            pooled(count, |i| {
                black_box(points[POOL - 1 - i].mul(black_box(&keys[i])));
            });
        }
        _ => return None,
    }
    Some(())
}

pub(crate) fn dalek(op: &str, count: u64) -> Option<()> {
    use x25519_dalek::{PublicKey, StaticSecret};
    let keys: Vec<StaticSecret> = scalars().into_iter().map(StaticSecret::from).collect();
    let peers: Vec<PublicKey> = keys.iter().map(PublicKey::from).collect();
    match op {
        "x25519-base" => pooled(count, |i| {
            black_box(PublicKey::from(black_box(&keys[i])));
        }),
        "x25519" => pooled(count, |i| {
            black_box(keys[i].diffie_hellman(&peers[POOL - 1 - i]));
        }),
        "edwards-mul" => {
            use curve25519_dalek::edwards::CompressedEdwardsY;
            let points: Vec<_> = edwards_points()
                .iter()
                .map(|p| CompressedEdwardsY(*p).decompress().unwrap())
                .collect();
            let scalars: Vec<_> = scalars()
                .into_iter()
                .map(curve25519_dalek::Scalar::from_bytes_mod_order)
                .collect();
            pooled(count, |i| {
                black_box(points[POOL - 1 - i] * black_box(&scalars[i]));
            });
        }
        _ => return None,
    }
    Some(())
}

#[cfg(not(target_arch = "wasm32"))]
fn ring_agree(alg: &'static ring::agreement::Algorithm, with_public_key: bool, count: u64) {
    use ring::agreement::{EphemeralPrivateKey, UnparsedPublicKey, agree_ephemeral};
    let rng = ring::rand::SystemRandom::new();
    let peers: Vec<Vec<u8>> = (0..POOL)
        .map(|_| {
            let key = EphemeralPrivateKey::generate(alg, &rng).unwrap();
            key.compute_public_key().unwrap().as_ref().to_vec()
        })
        .collect();
    pooled(count, |i| {
        let key = EphemeralPrivateKey::generate(alg, &rng).unwrap();
        if with_public_key {
            black_box(key.compute_public_key().unwrap());
        }
        agree_ephemeral(key, &UnparsedPublicKey::new(alg, &peers[i]), |k| {
            black_box(k.len())
        })
        .unwrap();
    });
}

#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn ring(op: &str, count: u64) -> Option<()> {
    use ring::signature::{ECDSA_P256_SHA256_FIXED, UnparsedPublicKey};
    match op {
        "p256-verify" => {
            let signed = signed_ring();
            pooled(count, |i| {
                let s = &signed[i];
                UnparsedPublicKey::new(&ECDSA_P256_SHA256_FIXED, &s.public)
                    .verify(black_box(&s.message), &s.signature)
                    .unwrap();
            });
        }
        "sha256-32" => {
            let pool = values();
            pooled(count, |i| {
                let m: &[u8; 32] = pool[i].first_chunk().expect("48 octets");
                black_box(ring::digest::digest(&ring::digest::SHA256, black_box(m)));
            });
        }
        "x25519-full" => ring_agree(&ring::agreement::X25519, true, count),
        "p256-ecdh-full" => ring_agree(&ring::agreement::ECDH_P256, true, count),
        "p256-ecdh" => ring_agree(&ring::agreement::ECDH_P256, false, count),
        "p384-ecdh-full" => ring_agree(&ring::agreement::ECDH_P384, true, count),
        "p384-verify-message" => {
            use ring::rand::SystemRandom;
            use ring::signature::{
                ECDSA_P384_SHA384_FIXED, ECDSA_P384_SHA384_FIXED_SIGNING, EcdsaKeyPair,
                KeyPair as _,
            };
            let rng = SystemRandom::new();
            let signed: Vec<Signed> = values()
                .iter()
                .map(|value| {
                    let pkcs8 =
                        EcdsaKeyPair::generate_pkcs8(&ECDSA_P384_SHA384_FIXED_SIGNING, &rng)
                            .unwrap();
                    let pair = EcdsaKeyPair::from_pkcs8(
                        &ECDSA_P384_SHA384_FIXED_SIGNING,
                        pkcs8.as_ref(),
                        &rng,
                    )
                    .unwrap();
                    let message: [u8; 32] = *value.first_chunk().expect("48 octets");
                    let signature = pair.sign(&rng, &message).unwrap().as_ref().to_vec();
                    Signed {
                        public: pair.public_key().as_ref().to_vec(),
                        message,
                        signature,
                    }
                })
                .collect();
            pooled(count, |i| {
                let s = &signed[i];
                UnparsedPublicKey::new(&ECDSA_P384_SHA384_FIXED, &s.public)
                    .verify(black_box(&s.message), &s.signature)
                    .unwrap();
            });
        }
        _ => return None,
    }
    Some(())
}

#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn awslc(op: &str, count: u64) -> Option<()> {
    use aws_lc_rs::signature::{ECDSA_P256_SHA256_FIXED, UnparsedPublicKey};
    match op {
        "p256-verify" => {
            let signed = signed_ring();
            pooled(count, |i| {
                let s = &signed[i];
                UnparsedPublicKey::new(&ECDSA_P256_SHA256_FIXED, &s.public)
                    .verify(black_box(&s.message), &s.signature)
                    .unwrap();
            });
        }
        "x25519" | "x25519-base" => {
            use aws_lc_rs::agreement::{PrivateKey, UnparsedPublicKey, X25519, agree};
            let keys: Vec<PrivateKey> = scalars()
                .iter()
                .map(|k| PrivateKey::from_private_key(&X25519, k).unwrap())
                .collect();
            let peers: Vec<Vec<u8>> = keys
                .iter()
                .map(|k| k.compute_public_key().unwrap().as_ref().to_vec())
                .collect();
            if op == "x25519-base" {
                let secrets = scalars();
                pooled(count, |i| {
                    let key =
                        PrivateKey::from_private_key(&X25519, black_box(&secrets[i])).unwrap();
                    black_box(key.compute_public_key().unwrap());
                });
            } else {
                pooled(count, |i| {
                    agree(
                        &keys[i],
                        UnparsedPublicKey::new(&X25519, &peers[POOL - 1 - i]),
                        (),
                        |k| {
                            black_box(k.len());
                            Ok(())
                        },
                    )
                    .unwrap();
                });
            }
        }
        "p384-verify-message" => {
            use aws_lc_rs::rand::SystemRandom;
            use aws_lc_rs::signature::{
                ECDSA_P384_SHA384_FIXED, ECDSA_P384_SHA384_FIXED_SIGNING, EcdsaKeyPair,
                KeyPair as _,
            };
            let rng = SystemRandom::new();
            let signed: Vec<Signed> = values()
                .iter()
                .map(|value| {
                    let pair = EcdsaKeyPair::generate(&ECDSA_P384_SHA384_FIXED_SIGNING).unwrap();
                    let message: [u8; 32] = *value.first_chunk().expect("48 octets");
                    let signature = pair.sign(&rng, &message).unwrap().as_ref().to_vec();
                    Signed {
                        public: pair.public_key().as_ref().to_vec(),
                        message,
                        signature,
                    }
                })
                .collect();
            pooled(count, |i| {
                let s = &signed[i];
                UnparsedPublicKey::new(&ECDSA_P384_SHA384_FIXED, &s.public)
                    .verify(black_box(&s.message), &s.signature)
                    .unwrap();
            });
        }
        "sha256-32" => {
            let pool = values();
            pooled(count, |i| {
                let m: &[u8; 32] = pool[i].first_chunk().expect("48 octets");
                black_box(aws_lc_rs::digest::digest(
                    &aws_lc_rs::digest::SHA256,
                    black_box(m),
                ));
            });
        }
        _ => return None,
    }
    Some(())
}

fn wides() -> Vec<[u8; 64]> {
    values()
        .iter()
        .zip(values().iter().rev())
        .map(|(a, b)| {
            let mut wide = [0u8; 64];
            wide[..32].copy_from_slice(&a[..32]);
            wide[32..].copy_from_slice(&b[..32]);
            wide
        })
        .collect()
}

pub(crate) fn ours_unclamped(op: &str, count: u64) -> Option<()> {
    use ecc_25519::scalar;
    let wides = wides();
    let keys: Vec<x25519::Scalar> = wides.iter().map(scalar::from_wide_bytes).collect();
    let peers: Vec<[u8; 32]> = keys.iter().map(x25519::x25519_base_unclamped).collect();
    let integers: Vec<[u8; 32]> = keys.iter().map(x25519::cofactor_integer).collect();
    let raw = scalars();
    match op {
        "x25519-unclamped" => pooled(count, |i| {
            black_box(x25519::x25519_unclamped(black_box(&keys[i]), &peers[POOL - 1 - i]));
        }),
        "x25519-base-unclamped" => pooled(count, |i| {
            black_box(x25519::x25519_base_unclamped(black_box(&keys[i])));
        }),
        "x25519-integer" => pooled(count, |i| {
            black_box(x25519::x25519_integer(black_box(&integers[i]), &peers[POOL - 1 - i]));
        }),
        "scalar-wide" => pooled(count, |i| {
            black_box(scalar::from_wide_bytes(black_box(&wides[i])));
        }),
        "scalar-reduced" => pooled(count, |i| {
            black_box(scalar::from_bytes_reduced(black_box(&raw[i])));
        }),
        "scalar-mul" => {
            let mut acc = keys[0];
            pooled(count, |i| acc = acc.mul(black_box(&keys[i])));
            black_box(acc);
        }
        _ => return None,
    }
    Some(())
}

pub(crate) fn dalek_unclamped(op: &str, count: u64) -> Option<()> {
    use curve25519_dalek_4::constants::X25519_BASEPOINT;
    use curve25519_dalek_4::montgomery::MontgomeryPoint;
    use curve25519_dalek_4::scalar::Scalar;
    let wides = wides();
    let keys: Vec<Scalar> = wides.iter().map(Scalar::from_bytes_mod_order_wide).collect();
    let peers: Vec<MontgomeryPoint> = keys.iter().map(|k| X25519_BASEPOINT * k).collect();
    let raw = scalars();
    match op {
        "x25519-unclamped" => pooled(count, |i| {
            black_box(peers[POOL - 1 - i] * black_box(&keys[i]));
        }),
        "x25519-base-unclamped" => pooled(count, |i| {
            black_box(X25519_BASEPOINT * black_box(&keys[i]));
        }),
        "x25519-base-unclamped-table" => pooled(count, |i| {
            black_box(MontgomeryPoint::mul_base(black_box(&keys[i])));
        }),
        "scalar-wide" => pooled(count, |i| {
            black_box(Scalar::from_bytes_mod_order_wide(black_box(&wides[i])));
        }),
        "scalar-reduced" => pooled(count, |i| {
            black_box(Scalar::from_bytes_mod_order(black_box(raw[i])));
        }),
        "scalar-mul" => {
            let mut acc = keys[0];
            pooled(count, |i| acc *= black_box(&keys[i]));
            black_box(acc);
        }
        _ => return None,
    }
    Some(())
}
