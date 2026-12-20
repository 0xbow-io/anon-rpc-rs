use ecc_k256::ecdsa::{self, RecoveryId, Signature};
use ecc_k256::{FieldElement, PublicKey, SecretKey};
use k256::ecdsa::signature::hazmat::PrehashVerifier as _;
use k256::elliptic_curve::sec1::ToSec1Point as _;

use super::CANARIES;
use super::checks::{fiat_base, incumbent_scalar, ours_bytes, signature_bytes};
use super::input::{Input, N, P, SignatureForm, incumbent_key};
use crate::common::{Counts, outcome};

const FIELD_SUB_SWAPPED: usize = 0;
const SCALAR_DECODE_UNREDUCED: usize = 1;
const COMPRESSED_PARITY_FLIPPED: usize = 2;
const SIGN_SKIPS_LOW_S: usize = 3;
const RECOVER_FLIPS_PARITY: usize = 4;
const VERIFY_ACCEPTS_HIGH_S: usize = 5;
const ACCEPTS_OFF_CURVE: usize = 6;

const _: () = assert!(CANARIES.len() == 7, "every canary has an index above");

pub fn run(input: &Input, counts: &mut Counts) {
    field_sub_swapped(input, counts);
    let theirs = incumbent_scalar(&input.k).map(|k| <[u8; 32]>::from(k.to_bytes()));
    counts.canary(
        SCALAR_DECODE_UNREDUCED,
        input.k >= N,
        &outcome(Some(input.k)),
        &outcome(theirs),
    );
    compressed_parity_flipped(input, counts);
    sign_skips_low_s(input, counts);
    recover_flips_parity(input, counts);
    verify_accepts_high_s(input, counts);
    accepts_off_curve(input, counts);
}

fn field_sub_swapped(input: &Input, counts: &mut Counts) {
    let (a, b) = (&input.a, &input.b);
    if *a >= P || *b >= P {
        return;
    }
    let (oa, _) = FieldElement::from_be_bytes(a);
    let (ob, _) = FieldElement::from_be_bytes(b);
    let theirs = fiat_base(a, b)[1].expect("subtraction always has a result");
    counts.canary(
        FIELD_SUB_SWAPPED,
        a != b,
        &ours_bytes(&ob.sub(&oa)),
        &theirs,
    );
}

fn compressed_parity_flipped(input: &Input, counts: &mut Counts) {
    let encoding = &input.encoding;
    let compressed = encoding.len() == ecc_k256::COMPRESSED_BYTES && matches!(encoding[0], 2 | 3);
    let Some(theirs) = k256::PublicKey::from_sec1_bytes(encoding)
        .ok()
        .filter(|_| compressed)
    else {
        return;
    };
    let mut flipped = encoding.clone();
    flipped[0] ^= 1;
    let planted = PublicKey::from_sec1(&flipped)
        .ok()
        .map(|key| key.point().to_uncompressed().to_vec());
    counts.canary(
        COMPRESSED_PARITY_FLIPPED,
        true,
        &outcome(planted),
        &outcome(Some(theirs.to_sec1_point(false).as_bytes())),
    );
}

fn sign_skips_low_s(input: &Input, counts: &mut Counts) {
    let (Ok(ours), Ok(theirs)) = (
        SecretKey::from_bytes(&input.k),
        k256::ecdsa::SigningKey::from_bytes(&input.k.into()),
    ) else {
        return;
    };
    let (planted, _) =
        ecdsa::sign_prehash_unnormalized(&ours, &input.digest).expect("signing succeeds");
    let (theirs, _) = theirs.sign_prehash_recoverable(&input.digest);
    counts.canary(
        SIGN_SKIPS_LOW_S,
        !planted.is_low_s(),
        &planted.to_bytes(),
        &theirs.to_bytes(),
    );
}

fn recover_flips_parity(input: &Input, counts: &mut Counts) {
    let bytes = signature_bytes(input);
    let (Ok(ours), Ok(theirs)) = (
        Signature::from_bytes(&bytes),
        k256::ecdsa::Signature::from_slice(&bytes),
    ) else {
        return;
    };
    let id = k256::ecdsa::RecoveryId::from_byte(input.recovery).expect("below 4");
    let Ok(theirs) = k256::ecdsa::VerifyingKey::recover_from_prehash(&input.digest, &theirs, id)
    else {
        return;
    };
    let flipped = RecoveryId::from_byte(input.recovery ^ 1).expect("an identifier below 4");
    let planted = ecdsa::recover_prehash(&input.digest, &ours, flipped)
        .ok()
        .map(|key| key.point().to_compressed());
    counts.canary(
        RECOVER_FLIPS_PARITY,
        true,
        &outcome(planted),
        &outcome(Some(theirs.to_sec1_point(true).as_bytes())),
    );
}

fn verify_accepts_high_s(input: &Input, counts: &mut Counts) {
    if input.signature != (SignatureForm::Valid { high: true }) {
        return;
    }
    let bytes = signature_bytes(input);
    let key = *incumbent_key(&input.k).verifying_key();
    let ours_key = PublicKey::from_sec1(key.to_sec1_point(false).as_bytes())
        .expect("the incumbent's key decodes");
    let planted = Signature::from_bytes(&bytes)
        .is_ok_and(|s| ecdsa::verify_prehash(&ours_key, &input.digest, &s).is_ok());
    let theirs = k256::ecdsa::Signature::from_slice(&bytes)
        .is_ok_and(|s| key.verify_prehash(&input.digest, &s).is_ok());
    counts.canary(
        VERIFY_ACCEPTS_HIGH_S,
        true,
        &[u8::from(planted)],
        &[u8::from(theirs)],
    );
}

fn accepts_off_curve(input: &Input, counts: &mut Counts) {
    let encoding = &input.encoding;
    let uncompressed = encoding.len() == ecc_k256::UNCOMPRESSED_BYTES && encoding[0] == 4;
    if !uncompressed || encoding[1..33] >= P[..] || encoding[33..] >= P[..] {
        return;
    }
    let theirs = k256::PublicKey::from_sec1_bytes(encoding).ok();
    counts.canary(
        ACCEPTS_OFF_CURVE,
        theirs.is_none(),
        &outcome(Some(encoding)),
        &outcome(theirs.map(|key| key.to_sec1_point(false).as_bytes().to_vec())),
    );
}
