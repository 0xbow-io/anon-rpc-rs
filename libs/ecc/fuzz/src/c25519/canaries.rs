use curve25519_dalek::edwards::CompressedEdwardsY;
use curve25519_dalek::{EdwardsPoint as TheirPoint, Scalar as TheirScalar};
use ecc_25519::{EdwardsPoint, FieldElement};

use super::CANARIES;
use super::checks::{fiat_results, lenient, rfc8032_oracle, strict_oracle};
use super::input::{Input, L, SignatureForm, below};
use crate::common::{Counts, outcome};

const FIELD_SUB_SWAPPED: usize = 0;
const SCALAR_ACCEPTS_UNREDUCED: usize = 1;
const DECOMPRESS_SIGN_FLIPPED: usize = 2;
const STRICT_ACCEPTS_NONCANONICAL: usize = 3;
const MUL_BASE_UNCLAMPED: usize = 4;
const STRICT_ACCEPTS_COFACTORED: usize = 5;
const COFACTORED_REJECTS_TORSION: usize = 6;

const _: () = assert!(CANARIES.len() == 7, "every canary has an index above");

pub fn run(input: &Input, counts: &mut Counts) {
    let (a, b) = (
        FieldElement::from_bytes(&input.a),
        FieldElement::from_bytes(&input.b),
    );
    counts.canary(
        FIELD_SUB_SWAPPED,
        !a.ct_eq(&b).to_bool(),
        &b.sub(&a).to_bytes(),
        &fiat_results(&input.a, &input.b)[1],
    );
    let theirs: Option<TheirScalar> = TheirScalar::from_canonical_bytes(input.a).into();
    counts.canary(
        SCALAR_ACCEPTS_UNREDUCED,
        !below(&input.a, &L),
        &outcome(Some(input.a)),
        &outcome(theirs.map(|s| s.to_bytes())),
    );
    decompress_sign_flipped(input, counts);
    strict_accepts_noncanonical(input, counts);
    let clamped = x25519::clamp(&input.k);
    counts.canary(
        MUL_BASE_UNCLAMPED,
        clamped != input.k,
        &EdwardsPoint::mul_base(&input.k).compress(),
        TheirPoint::mul_base_clamped(input.k).compress().as_bytes(),
    );
    verification_rules(input, counts);
}

fn decompress_sign_flipped(input: &Input, counts: &mut Counts) {
    let Some(theirs) = lenient(&input.encoding) else {
        return;
    };
    let mut flipped = input.encoding;
    flipped[31] ^= 0x80;
    let planted = EdwardsPoint::decompress(&flipped, false).map(|p| p.compress());
    let x_zero = theirs.compress().to_bytes() == (-theirs).compress().to_bytes();
    counts.canary(
        DECOMPRESS_SIGN_FLIPPED,
        !x_zero,
        &outcome(planted),
        &outcome(Some(theirs.compress().to_bytes())),
    );
}

fn strict_accepts_noncanonical(input: &Input, counts: &mut Counts) {
    let encoding = &input.encoding;
    let strict = CompressedEdwardsY(*encoding).decompress_rfc8032();
    let planted = EdwardsPoint::decompress(encoding, false).map(|p| p.compress());
    counts.canary(
        STRICT_ACCEPTS_NONCANONICAL,
        strict.is_none() && lenient(encoding).is_some(),
        &outcome(planted),
        &outcome(strict.map(|p| p.compress().to_bytes())),
    );
}

fn verification_rules(input: &Input, counts: &mut Counts) {
    if input.signature_form != SignatureForm::TorsionR {
        return;
    }
    let (public, message, signature) = (&input.public, &input.message, &input.signature);
    let (rfc, strict) = (
        rfc8032_oracle(public, message, signature),
        strict_oracle(public, message, signature),
    );
    let armed = rfc != strict;
    counts.canary(
        STRICT_ACCEPTS_COFACTORED,
        armed,
        &[u8::from(
            ed25519::verify(public, message, signature).is_ok(),
        )],
        &[u8::from(strict)],
    );
    counts.canary(
        COFACTORED_REJECTS_TORSION,
        armed,
        &[u8::from(
            ed25519::verify_strict(public, message, signature).is_ok(),
        )],
        &[u8::from(rfc)],
    );
}
