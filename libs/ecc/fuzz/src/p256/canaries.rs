use ecc_p256::ecdsa::{self, Signature};
use ecc_p256::hybrid::NSCALAR;
use ecc_p256::{FieldElement, PublicKey, SecretKey};
use p256::elliptic_curve::sec1::ToEncodedPoint as _;

use super::CANARIES;
use super::checks::{draft_random_scalar, fiat_base, incumbent_scalar, incumbent_sign, ours_bytes};
use super::input::{Input, N, P, VALUE_BYTES};
use crate::common::{Counts, outcome};

const FIELD_SUB_SWAPPED: usize = 0;
const SCALAR_DECODE_UNREDUCED: usize = 1;
const COMPRESSED_PARITY_FLIPPED: usize = 2;
const SIGN_NEGATES_S: usize = 3;
const ECDH_RETURNS_Y: usize = 4;
const RANDOM_SCALAR_TAKES_LAST: usize = 5;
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
    sign_negates_s(input, counts);
    ecdh_returns_y(input, counts);
    random_scalar_takes_last(input, counts);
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
    let compressed = encoding.len() == ecc_p256::COMPRESSED_BYTES && matches!(encoding[0], 2 | 3);
    let Some(theirs) = p256::PublicKey::from_sec1_bytes(encoding)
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
        &outcome(Some(theirs.to_encoded_point(false).as_bytes())),
    );
}

fn sign_negates_s(input: &Input, counts: &mut Counts) {
    let (Ok(ours), Ok(theirs)) = (
        SecretKey::from_bytes(&input.k),
        p256::ecdsa::SigningKey::from_bytes(&input.k.into()),
    ) else {
        return;
    };
    let signature = ecdsa::sign_prehash(&ours, &input.digest).expect("signing succeeds");
    let planted = Signature::from_scalars(signature.r(), &signature.s().neg()).expect("in range");
    let theirs = incumbent_sign(&theirs, &input.digest);
    counts.canary(
        SIGN_NEGATES_S,
        true,
        &planted.to_bytes(),
        &theirs.to_bytes(),
    );
}

fn ecdh_returns_y(input: &Input, counts: &mut Counts) {
    let (Ok(ours), Ok(theirs)) = (
        SecretKey::from_bytes(&input.k),
        p256::SecretKey::from_bytes(&input.k.into()),
    ) else {
        return;
    };
    let peer = theirs.public_key();
    let shared = (peer.to_projective() * *theirs.to_nonzero_scalar()).to_affine();
    let shared = shared.to_encoded_point(false);
    let (Some(x), Some(y)) = (shared.x(), shared.y()) else {
        return;
    };
    let ours_peer = PublicKey::from_sec1(peer.to_encoded_point(false).as_bytes())
        .expect("the incumbent's key decodes");
    let planted = ours.diffie_hellman(&ours_peer).ok().map(|_| y[..].to_vec());
    counts.canary(
        ECDH_RETURNS_Y,
        x != y,
        &outcome(planted),
        &outcome(Some(&x[..])),
    );
}

fn random_scalar_takes_last(input: &Input, counts: &mut Counts) {
    let seed = input.seed();
    let valid: Vec<[u8; VALUE_BYTES]> = seed
        .as_chunks::<NSCALAR>()
        .0
        .iter()
        .filter_map(|window| draft_random_scalar(window))
        .collect();
    let (Some(first), Some(last)) = (valid.first(), valid.last()) else {
        return;
    };
    counts.canary(
        RANDOM_SCALAR_TAKES_LAST,
        first != last,
        &outcome(Some(last)),
        &outcome(draft_random_scalar(&seed)),
    );
}

fn accepts_off_curve(input: &Input, counts: &mut Counts) {
    let encoding = &input.encoding;
    let uncompressed = encoding.len() == ecc_p256::UNCOMPRESSED_BYTES && encoding[0] == 4;
    if !uncompressed || encoding[1..33] >= P[..] || encoding[33..] >= P[..] {
        return;
    }
    let theirs = p256::PublicKey::from_sec1_bytes(encoding).ok();
    counts.canary(
        ACCEPTS_OFF_CURVE,
        theirs.is_none(),
        &outcome(Some(encoding)),
        &outcome(theirs.map(|key| key.to_encoded_point(false).as_bytes().to_vec())),
    );
}
