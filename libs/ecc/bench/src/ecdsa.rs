use std::hint::black_box;

use k256::ecdsa::signature::hazmat::{PrehashSigner as _, PrehashVerifier as _};
use p256::ecdsa::signature::hazmat::{PrehashSigner as _, PrehashVerifier as _};
use p256::elliptic_curve::sec1::ToEncodedPoint as _;

use crate::{POOL, values};

pub(crate) const OPS: [&str; 29] = [
    "p256-verify-vartime",
    "p256-verify-full",
    "p256-field-mul",
    "p256-field-invert",
    "p256-scalar-mul",
    "p256-scalar-invert",
    "p256-mul-fixed",
    "p256-ecdh",
    "p256-sec1-decode",
    "p256-sign",
    "p256-sign-unhardened",
    "p256-verify",
    "p256-der-decode",
    "p256-der-encode",
    "p256-nonce",
    "k256-field-mul",
    "k256-field-invert",
    "k256-scalar-mul",
    "k256-scalar-invert",
    "k256-mul-fixed",
    "k256-mul",
    "k256-sec1-decompress",
    "k256-sign",
    "k256-sign-unhardened",
    "k256-verify",
    "k256-recover",
    "k256-recover-secret",
    "p384-verify",
    "p384-verify-vartime",
];

fn short() -> Vec<[u8; 32]> {
    values()
        .iter()
        .map(|value| *value.first_chunk().expect("48 octets"))
        .collect()
}

fn digests() -> Vec<[u8; 32]> {
    short()
        .into_iter()
        .map(|mut value| {
            value.reverse();
            value
        })
        .collect()
}

fn pooled(iterations: u64, mut op: impl FnMut(usize)) {
    for iteration in 0..iterations {
        op(usize::try_from(iteration).expect("iterations fit usize") % POOL);
    }
}

fn chained<T>(iterations: u64, mut x: T, op: impl Fn(&T) -> T) {
    for _ in 0..iterations {
        x = op(&x);
    }
    black_box(x);
}

pub(crate) fn ours(op: &str, iterations: u64) -> Option<()> {
    match op.split_once('-')?.0 {
        "p256" => ours_p256(op, iterations),
        "k256" => ours_k256(op, iterations),
        _ => ours_p384(op, iterations),
    }
}

pub(crate) fn theirs(op: &str, iterations: u64) -> Option<()> {
    match op.split_once('-')?.0 {
        "p256" => theirs_p256(op, iterations),
        "k256" => theirs_k256(op, iterations),
        _ => theirs_p384(op, iterations),
    }
}

fn ours_p256(op: &str, count: u64) -> Option<()> {
    use ecc_p256::ecdsa::{self, Signature};
    use ecc_p256::{FieldElement, ProjectivePoint, PublicKey, Scalar, SecretKey};

    let (pool, digests) = (short(), digests());
    let keys: Vec<SecretKey> = pool
        .iter()
        .map(|value| SecretKey::from_bytes(value).unwrap())
        .collect();
    let publics: Vec<PublicKey> = keys.iter().map(SecretKey::public_key).collect();
    let encoded: Vec<[u8; 65]> = publics
        .iter()
        .map(|key| key.point().to_uncompressed())
        .collect();
    let signatures: Vec<Signature> = keys
        .iter()
        .zip(&digests)
        .map(|(key, digest)| ecdsa::sign_prehash(key, digest).unwrap())
        .collect();
    let raw: Vec<[u8; 64]> = signatures.iter().map(Signature::to_bytes).collect();
    let der: Vec<Vec<u8>> = raw.iter().map(der_of).collect();
    let (x, _) = FieldElement::from_be_bytes(&pool[0]);
    let (y, _) = FieldElement::from_be_bytes(&pool[1]);
    let (first, second) = (*keys[0].scalar(), *keys[1].scalar());
    let (y, second): (FieldElement, Scalar) = black_box((y, second));
    match op {
        "p256-field-mul" => chained(count, x, |x| x.mul(&y)),
        "p256-field-invert" => chained(count, x, FieldElement::invert),
        "p256-scalar-mul" => chained(count, first, |k| k.mul(&second)),
        "p256-scalar-invert" => chained(count, first, Scalar::invert),
        "p256-mul-fixed" => pooled(count, |i| {
            black_box(ProjectivePoint::mul_base(black_box(keys[i].scalar())).to_point());
        }),
        "p256-ecdh" => pooled(count, |i| {
            black_box(
                keys[i]
                    .diffie_hellman(black_box(&publics[POOL - 1 - i]))
                    .unwrap(),
            );
        }),
        "p256-sec1-decode" => pooled(count, |i| {
            black_box(PublicKey::from_sec1(black_box(&encoded[i])).unwrap());
        }),
        "p256-sign" => pooled(count, |i| {
            black_box(ecdsa::sign_prehash(&keys[i], black_box(&digests[i])).unwrap());
        }),
        "p256-sign-unhardened" => pooled(count, |i| {
            black_box(ecdsa::sign_prehash_unhardened(&keys[i], black_box(&digests[i])).unwrap());
        }),
        "p256-verify" => pooled(count, |i| {
            ecdsa::verify_prehash(&publics[i], black_box(&digests[i]), &signatures[i]).unwrap();
        }),
        "p256-verify-vartime" => pooled(count, |i| {
            ecc_p256::vartime::verify_prehash(&publics[i], black_box(&digests[i]), &signatures[i])
                .unwrap();
        }),
        "p256-verify-full" => pooled(count, |i| {
            let key = PublicKey::from_sec1(black_box(&encoded[i])).unwrap();
            let signature = Signature::from_bytes(black_box(&raw[i])).unwrap();
            ecc_p256::vartime::verify_prehash(&key, black_box(&digests[i]), &signature).unwrap();
        }),
        "p256-der-decode" => pooled(count, |i| {
            black_box(ecc_ecdsa::der::decode_signature::<32>(black_box(&der[i])).unwrap());
        }),
        "p256-der-encode" => pooled(count, |i| {
            let mut out = [0u8; 72];
            let (r, s) = black_box(&raw[i]).split_at(32);
            black_box(ecc_ecdsa::der::encode_signature(r, s, &mut out).unwrap());
            black_box(out);
        }),
        "p256-nonce" => pooled(count, |i| {
            let mut nonces = ecc_ecdsa::Nonces::new(&pool[i], black_box(&digests[i]));
            black_box(nonces.candidate());
        }),
        _ => return None,
    }
    Some(())
}

fn der_of(raw: &[u8; 64]) -> Vec<u8> {
    p256::ecdsa::Signature::from_slice(raw)
        .unwrap()
        .to_der()
        .as_bytes()
        .to_vec()
}

fn theirs_p256(op: &str, count: u64) -> Option<()> {
    use p256::ecdsa::{Signature, SigningKey, VerifyingKey};

    let (pool, digests) = (short(), digests());
    let keys: Vec<p256::SecretKey> = pool
        .iter()
        .map(|value| p256::SecretKey::from_bytes(&(*value).into()).unwrap())
        .collect();
    let signers: Vec<SigningKey> = keys.iter().map(SigningKey::from).collect();
    let verifiers: Vec<VerifyingKey> = signers.iter().map(|key| *key.verifying_key()).collect();
    let publics: Vec<p256::PublicKey> = keys.iter().map(p256::SecretKey::public_key).collect();
    let encoded: Vec<Vec<u8>> = publics
        .iter()
        .map(|key| key.to_encoded_point(false).as_bytes().to_vec())
        .collect();
    let scalars: Vec<p256::Scalar> = keys.iter().map(|key| *key.to_nonzero_scalar()).collect();
    let signatures: Vec<Signature> = signers
        .iter()
        .zip(&digests)
        .map(|(key, digest)| key.sign_prehash(digest).unwrap())
        .collect();
    let der: Vec<Vec<u8>> = signatures
        .iter()
        .map(|signature| signature.to_der().as_bytes().to_vec())
        .collect();
    let (first, second) = (scalars[0], black_box(scalars[1]));
    match op {
        "p256-scalar-mul" => chained(count, first, |k| k * &second),
        "p256-scalar-invert" => chained(count, first, |k| k.invert().unwrap()),
        "p256-mul-fixed" => pooled(count, |i| {
            black_box((p256::ProjectivePoint::GENERATOR * black_box(scalars[i])).to_affine());
        }),
        "p256-ecdh" => pooled(count, |i| {
            black_box(p256::ecdh::diffie_hellman(
                keys[i].to_nonzero_scalar(),
                black_box(&publics[POOL - 1 - i]).as_affine(),
            ));
        }),
        "p256-sec1-decode" => pooled(count, |i| {
            black_box(p256::PublicKey::from_sec1_bytes(black_box(&encoded[i])).unwrap());
        }),
        "p256-sign-unhardened" => pooled(count, |i| {
            let signature: Signature = signers[i].sign_prehash(black_box(&digests[i])).unwrap();
            black_box(signature);
        }),
        "p256-verify" => pooled(count, |i| {
            verifiers[i]
                .verify_prehash(black_box(&digests[i]), &signatures[i])
                .unwrap();
        }),
        "p256-der-decode" => pooled(count, |i| {
            black_box(Signature::from_der(black_box(&der[i])).unwrap());
        }),
        "p256-der-encode" => pooled(count, |i| {
            black_box(black_box(&signatures[i]).to_der());
        }),
        _ => return None,
    }
    Some(())
}

fn ours_k256(op: &str, count: u64) -> Option<()> {
    use ecc_k256::ecdsa::{self, RecoveryId, Signature};
    use ecc_k256::{FieldElement, ProjectivePoint, PublicKey, Scalar, SecretKey};

    let (pool, digests) = (short(), digests());
    let keys: Vec<SecretKey> = pool
        .iter()
        .map(|value| SecretKey::from_bytes(value).unwrap())
        .collect();
    let publics: Vec<PublicKey> = keys.iter().map(SecretKey::public_key).collect();
    let encoded: Vec<[u8; 33]> = publics
        .iter()
        .map(|key| key.point().to_compressed())
        .collect();
    let signatures: Vec<(Signature, RecoveryId)> = keys
        .iter()
        .zip(&digests)
        .map(|(key, digest)| ecdsa::sign_prehash(key, digest).unwrap())
        .collect();
    let (x, y) = (*publics[0].point().x(), *publics[1].point().x());
    let (first, second) = (*keys[0].scalar(), *keys[1].scalar());
    let (y, second): (FieldElement, Scalar) = black_box((y, second));
    match op {
        "k256-field-mul" => chained(count, x, |x| x.mul(&y)),
        "k256-field-invert" => chained(count, x, FieldElement::invert),
        "k256-scalar-mul" => chained(count, first, |k| k.mul(&second)),
        "k256-scalar-invert" => chained(count, first, Scalar::invert),
        "k256-mul-fixed" => pooled(count, |i| {
            black_box(ProjectivePoint::mul_base(black_box(keys[i].scalar())).to_point());
        }),
        "k256-mul" => pooled(count, |i| {
            let base = black_box(&publics[POOL - 1 - i]).point().projective();
            black_box(base.mul(keys[i].scalar()).to_point());
        }),
        "k256-sec1-decompress" => pooled(count, |i| {
            black_box(PublicKey::from_sec1(black_box(&encoded[i])).unwrap());
        }),
        "k256-sign" => pooled(count, |i| {
            black_box(ecdsa::sign_prehash(&keys[i], black_box(&digests[i])).unwrap());
        }),
        "k256-sign-unhardened" => pooled(count, |i| {
            black_box(ecdsa::sign_prehash_unhardened(&keys[i], black_box(&digests[i])).unwrap());
        }),
        "k256-verify" => pooled(count, |i| {
            ecdsa::verify_prehash(&publics[i], black_box(&digests[i]), &signatures[i].0).unwrap();
        }),
        "k256-recover" => pooled(count, |i| {
            let (signature, recovery) = &signatures[i];
            black_box(
                ecdsa::recover_prehash(black_box(&digests[i]), signature, *recovery).unwrap(),
            );
        }),
        "k256-recover-secret" => pooled(count, |i| {
            let (signature, recovery) = &signatures[i];
            black_box(
                ecdsa::recover_prehash_secret(black_box(&digests[i]), signature, *recovery)
                    .unwrap(),
            );
        }),
        _ => return None,
    }
    Some(())
}

fn theirs_k256(op: &str, count: u64) -> Option<()> {
    use k256::ecdsa::{RecoveryId, Signature, SigningKey, VerifyingKey};
    use k256::elliptic_curve::sec1::ToSec1Point as _;

    let (pool, digests) = (short(), digests());
    let signers: Vec<SigningKey> = pool
        .iter()
        .map(|value| SigningKey::from_bytes(&(*value).into()).unwrap())
        .collect();
    let verifiers: Vec<VerifyingKey> = signers.iter().map(|key| *key.verifying_key()).collect();
    let scalars: Vec<k256::Scalar> = signers
        .iter()
        .map(|key| **key.as_nonzero_scalar())
        .collect();
    let points: Vec<k256::ProjectivePoint> = verifiers
        .iter()
        .map(|key| k256::ProjectivePoint::from(*key.as_affine()))
        .collect();
    let encoded: Vec<Vec<u8>> = verifiers
        .iter()
        .map(|key| key.as_affine().to_sec1_point(true).as_bytes().to_vec())
        .collect();
    let signatures: Vec<(Signature, RecoveryId)> = signers
        .iter()
        .zip(&digests)
        .map(|(key, digest)| key.sign_prehash_recoverable(digest))
        .collect();
    let (first, second) = (scalars[0], black_box(scalars[1]));
    match op {
        "k256-scalar-mul" => chained(count, first, |k| k * &second),
        "k256-scalar-invert" => chained(count, first, |k| k.invert().unwrap()),
        "k256-mul-fixed" => pooled(count, |i| {
            black_box((k256::ProjectivePoint::GENERATOR * black_box(scalars[i])).to_affine());
        }),
        "k256-mul" => pooled(count, |i| {
            black_box((black_box(points[POOL - 1 - i]) * scalars[i]).to_affine());
        }),
        "k256-sec1-decompress" => pooled(count, |i| {
            black_box(VerifyingKey::from_sec1_bytes(black_box(&encoded[i])).unwrap());
        }),
        "k256-sign-unhardened" => pooled(count, |i| {
            let signature: Signature = signers[i].sign_prehash(black_box(&digests[i])).unwrap();
            black_box(signature);
        }),
        "k256-verify" => pooled(count, |i| {
            verifiers[i]
                .verify_prehash(black_box(&digests[i]), &signatures[i].0)
                .unwrap();
        }),
        "k256-recover" | "k256-recover-secret" => pooled(count, |i| {
            let (signature, recovery) = &signatures[i];
            black_box(
                VerifyingKey::recover_from_prehash(black_box(&digests[i]), signature, *recovery)
                    .unwrap(),
            );
        }),
        _ => return None,
    }
    Some(())
}

fn p384_signatures() -> Vec<(p384::ecdsa::VerifyingKey, [u8; 48], p384::ecdsa::Signature)> {
    use p384::ecdsa::signature::hazmat::PrehashSigner as _;

    values()
        .iter()
        .map(|value| {
            let key = p384::ecdsa::SigningKey::from_slice(value).unwrap();
            let mut digest = *value;
            digest.reverse();
            let signature = key.sign_prehash(&digest).unwrap();
            (*key.verifying_key(), digest, signature)
        })
        .collect()
}

fn ours_p384(op: &str, count: u64) -> Option<()> {
    use ecc_p384::PublicKey;
    use ecc_p384::ecdsa::{self, Signature};

    let cases: Vec<(PublicKey, [u8; 48], Signature)> = p384_signatures()
        .iter()
        .map(|(key, digest, signature)| {
            let key = key.to_encoded_point(false);
            let raw: [u8; 96] = signature.to_bytes()[..].try_into().unwrap();
            (
                PublicKey::from_sec1(key.as_bytes()).unwrap(),
                *digest,
                Signature::from_bytes(&raw).unwrap(),
            )
        })
        .collect();
    match op {
        "p384-verify" => pooled(count, |i| {
            let (key, digest, signature) = &cases[i];
            ecdsa::verify_prehash(key, black_box(digest), signature).unwrap();
        }),
        "p384-verify-vartime" => pooled(count, |i| {
            let (key, digest, signature) = &cases[i];
            ecc_p384::vartime::verify_prehash(key, black_box(digest), signature).unwrap();
        }),
        _ => return None,
    }
    Some(())
}

fn theirs_p384(op: &str, count: u64) -> Option<()> {
    use p384::ecdsa::signature::hazmat::PrehashVerifier as _;

    let cases = p384_signatures();
    (op == "p384-verify").then(|| {
        pooled(count, |i| {
            let (key, digest, signature) = &cases[i];
            key.verify_prehash(black_box(digest), signature).unwrap();
        });
    })
}
