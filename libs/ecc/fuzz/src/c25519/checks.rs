use curve25519_dalek::edwards::CompressedEdwardsY;
use curve25519_dalek::traits::IsIdentity as _;
use curve25519_dalek::{EdwardsPoint as TheirPoint, Scalar as TheirScalar};
use ecc_25519::{EdwardsPoint, FieldElement, scalar};
use ed25519::SigningKey;
use fiat_crypto::curve25519_64::{
    fiat_25519_add, fiat_25519_carry, fiat_25519_carry_mul, fiat_25519_carry_square,
    fiat_25519_from_bytes, fiat_25519_loose_field_element, fiat_25519_opp, fiat_25519_relax,
    fiat_25519_sub, fiat_25519_tight_field_element, fiat_25519_to_bytes,
};
use sha2::{Digest as _, Sha512};

use super::input::{Input, VALUE_BYTES};
use crate::common::{Counts, outcome};

pub type Bytes = [u8; VALUE_BYTES];

pub const FIELD_ENCODE: usize = 0;
const FIELD_ADD: usize = 1;
const SCALAR_CANONICAL: usize = 7;
const SCALAR_WIDE: usize = 8;
const SCALAR_REDUCE: usize = 9;
const SCALAR_ARITHMETIC: usize = 10;
const X25519: usize = 11;
const X25519_BASE: usize = 12;
const DECOMPRESS: usize = 13;
const DECOMPRESS_STRICT: usize = 14;
const SMALL_ORDER: usize = 15;
const MUL: usize = 16;
const MUL_BASE: usize = 17;
const ADD: usize = 18;
const TO_MONTGOMERY: usize = 19;
const PUBLIC_KEY: usize = 20;
const SIGN: usize = 21;
const VERIFY_STRICT: usize = 22;
const VERIFY: usize = 23;
const VERIFY_AGREE: usize = 24;
const VERIFY_STRICT_SECRET: usize = 25;

const _: () = assert!(
    super::CHECKS.len() == VERIFY_STRICT_SECRET + 1,
    "every check has an index above"
);

fn low_255(value: &Bytes) -> Bytes {
    let mut out = *value;
    out[VALUE_BYTES - 1] &= 0x7f;
    out
}

fn fiat_decode(value: &Bytes) -> fiat_25519_tight_field_element {
    let mut out = fiat_25519_tight_field_element([0; 5]);
    fiat_25519_from_bytes(&mut out, &low_255(value));
    out
}

fn fiat_encode(value: &fiat_25519_tight_field_element) -> Bytes {
    let mut out = [0u8; VALUE_BYTES];
    fiat_25519_to_bytes(&mut out, value);
    out
}

fn tight(loose: &fiat_25519_loose_field_element) -> fiat_25519_tight_field_element {
    let mut out = fiat_25519_tight_field_element([0; 5]);
    fiat_25519_carry(&mut out, loose);
    out
}

fn loose(value: &fiat_25519_tight_field_element) -> fiat_25519_loose_field_element {
    let mut out = fiat_25519_loose_field_element([0; 5]);
    fiat_25519_relax(&mut out, value);
    out
}

fn fiat_mul(
    a: &fiat_25519_tight_field_element,
    b: &fiat_25519_tight_field_element,
) -> fiat_25519_tight_field_element {
    let mut out = fiat_25519_tight_field_element([0; 5]);
    fiat_25519_carry_mul(&mut out, &loose(a), &loose(b));
    out
}

pub fn fiat_results(a: &Bytes, b: &Bytes) -> [Bytes; 6] {
    let (fa, fb) = (fiat_decode(a), fiat_decode(b));
    let mut sum = fiat_25519_loose_field_element([0; 5]);
    fiat_25519_add(&mut sum, &fa, &fb);
    let mut difference = fiat_25519_loose_field_element([0; 5]);
    fiat_25519_sub(&mut difference, &fa, &fb);
    let mut negated = fiat_25519_loose_field_element([0; 5]);
    fiat_25519_opp(&mut negated, &fa);
    let mut squared = fiat_25519_tight_field_element([0; 5]);
    fiat_25519_carry_square(&mut squared, &loose(&fa));
    let mut power = fiat_decode(&{
        let mut one = [0u8; VALUE_BYTES];
        one[0] = 1;
        one
    });
    for bit in (0..255).rev() {
        power = fiat_mul(&power, &power);
        if bit != 4 && bit != 2 {
            power = fiat_mul(&power, &fa);
        }
    }
    [
        fiat_encode(&tight(&sum)),
        fiat_encode(&tight(&difference)),
        fiat_encode(&tight(&negated)),
        fiat_encode(&fiat_mul(&fa, &fb)),
        fiat_encode(&squared),
        fiat_encode(&power),
    ]
}

pub fn ours_results(a: &Bytes, b: &Bytes) -> [Bytes; 6] {
    let (oa, ob) = (FieldElement::from_bytes(a), FieldElement::from_bytes(b));
    [
        oa.add(&ob).to_bytes(),
        oa.sub(&ob).to_bytes(),
        oa.neg().to_bytes(),
        oa.mul(&ob).to_bytes(),
        oa.square().to_bytes(),
        oa.invert().to_bytes(),
    ]
}

pub fn fields(input: &Input, counts: &mut Counts) {
    let (a, b) = (&input.a, &input.b);
    counts.evaluate(FIELD_ENCODE);
    for value in [a, b] {
        counts.agree(
            FIELD_ENCODE,
            "fiat-crypto",
            &FieldElement::from_bytes(value).to_bytes(),
            &fiat_encode(&fiat_decode(value)),
        );
    }
    let ours = ours_results(a, b);
    let theirs = fiat_results(a, b);
    for op in 0..ours.len() {
        counts.evaluate(FIELD_ADD + op);
        counts.agree(FIELD_ADD + op, "fiat-crypto", &ours[op], &theirs[op]);
    }
}

fn their_scalar(value: &Bytes) -> Option<TheirScalar> {
    TheirScalar::from_canonical_bytes(*value).into()
}

pub fn scalars(input: &Input, counts: &mut Counts) {
    let (a, b) = (&input.a, &input.b);
    counts.evaluate(SCALAR_CANONICAL);
    let decode = |value: &Bytes| {
        let (scalar, canonical) = scalar::from_canonical_bytes(value);
        canonical.to_bool().then(|| scalar::to_bytes(&scalar))
    };
    for value in [a, b] {
        counts.agree(
            SCALAR_CANONICAL,
            "curve25519-dalek",
            &outcome(decode(value)),
            &outcome(their_scalar(value).map(|s| s.to_bytes())),
        );
    }
    counts.evaluate(SCALAR_WIDE);
    let mut wide = [0u8; 64];
    wide[..32].copy_from_slice(a);
    wide[32..].copy_from_slice(b);
    let reduced = scalar::to_bytes(&scalar::from_wide_bytes(&wide));
    assert_eq!(
        scalar::reduce_wide_bytes(&wide),
        reduced,
        "the encoding-only reduction"
    );
    counts.agree(
        SCALAR_WIDE,
        "curve25519-dalek",
        &reduced,
        TheirScalar::from_bytes_mod_order_wide(&wide).as_bytes(),
    );
    counts.evaluate(SCALAR_REDUCE);
    counts.agree(
        SCALAR_REDUCE,
        "curve25519-dalek",
        &scalar::to_bytes(&scalar::from_bytes_reduced(a)),
        TheirScalar::from_bytes_mod_order(*a).as_bytes(),
    );
    if let (Some(ta), Some(tb)) = (their_scalar(a), their_scalar(b)) {
        counts.evaluate(SCALAR_ARITHMETIC);
        let (oa, _) = scalar::from_canonical_bytes(a);
        let (ob, _) = scalar::from_canonical_bytes(b);
        counts.agree(
            SCALAR_ARITHMETIC,
            "curve25519-dalek",
            &scalar::to_bytes(&oa.add(&ob)),
            (ta + tb).as_bytes(),
        );
        counts.agree(
            SCALAR_ARITHMETIC,
            "curve25519-dalek",
            &scalar::to_bytes(&oa.mul(&ob)),
            (ta * tb).as_bytes(),
        );
    }
}

pub fn exchange(input: &Input, counts: &mut Counts) {
    counts.evaluate(X25519);
    counts.agree(
        X25519,
        "x25519-dalek",
        &x25519::x25519(&input.k, &input.encoding),
        &x25519_dalek::x25519(input.k, input.encoding),
    );
    counts.evaluate(X25519_BASE);
    counts.agree(
        X25519_BASE,
        "x25519-dalek",
        &x25519::x25519_base(&input.k),
        &x25519_dalek::x25519(input.k, x25519_dalek::X25519_BASEPOINT_BYTES),
    );
}

pub fn lenient(encoding: &Bytes) -> Option<TheirPoint> {
    CompressedEdwardsY(*encoding).decompress()
}

pub fn points(input: &Input, counts: &mut Counts) {
    let encoding = &input.encoding;
    counts.evaluate(DECOMPRESS);
    let ours = EdwardsPoint::decompress(encoding, false);
    let theirs = lenient(encoding);
    counts.agree(
        DECOMPRESS,
        "curve25519-dalek",
        &outcome(ours.map(|p| p.compress())),
        &outcome(theirs.map(|p| p.compress().to_bytes())),
    );
    counts.evaluate(DECOMPRESS_STRICT);
    counts.agree(
        DECOMPRESS_STRICT,
        "curve25519-dalek",
        &outcome(EdwardsPoint::decompress(encoding, true).map(|p| p.compress())),
        &outcome(
            CompressedEdwardsY(*encoding)
                .decompress_rfc8032()
                .map(|p| p.compress().to_bytes()),
        ),
    );
    let (point, their_point) = if let (Some(ours), Some(theirs)) = (ours, theirs) {
        (ours, theirs)
    } else {
        let theirs = super::input::multiple_of_base(&input.b);
        let ours = EdwardsPoint::decompress(&theirs.compress().to_bytes(), true)
            .expect("the incumbent's point decodes");
        (ours, theirs)
    };
    counts.evaluate(SMALL_ORDER);
    counts.agree(
        SMALL_ORDER,
        "curve25519-dalek",
        &[u8::from(point.is_small_order().to_bool())],
        &[u8::from(their_point.is_small_order())],
    );
    counts.evaluate(MUL);
    let clamped = x25519::clamp(&input.k);
    let product = point.mul(&clamped);
    let their_product = their_point.mul_clamped(input.k);
    counts.agree(
        MUL,
        "curve25519-dalek",
        &product.compress(),
        their_product.compress().as_bytes(),
    );
    counts.evaluate(MUL_BASE);
    let base = EdwardsPoint::mul_base(&clamped);
    let their_base = TheirPoint::mul_base_clamped(input.k);
    counts.agree(
        MUL_BASE,
        "curve25519-dalek",
        &base.compress(),
        their_base.compress().as_bytes(),
    );
    counts.agree(
        MUL_BASE,
        "curve25519-dalek",
        &EdwardsPoint::mul_base(&input.k).compress(),
        TheirPoint::mul_base(&TheirScalar::from_bytes_mod_order(input.k))
            .compress()
            .as_bytes(),
    );
    counts.evaluate(ADD);
    for (ours, theirs) in [
        (product.add(&base), their_product + their_base),
        (point.add(&point), their_point + their_point),
        (point.double(), their_point + their_point),
        (point.sub(&point), their_point + (-their_point)),
        (point.neg(), -their_point),
        (point.mul_by_cofactor(), their_point.mul_by_cofactor()),
    ] {
        counts.agree(
            ADD,
            "curve25519-dalek",
            &ours.compress(),
            theirs.compress().as_bytes(),
        );
    }
    counts.evaluate(TO_MONTGOMERY);
    counts.agree(
        TO_MONTGOMERY,
        "curve25519-dalek",
        &point.to_montgomery(),
        their_point.to_montgomery().as_bytes(),
    );
}

pub fn rfc8032_oracle(public: &Bytes, message: &[u8], signature: &[u8; 64]) -> bool {
    let mut r_bytes = [0u8; 32];
    r_bytes.copy_from_slice(&signature[..32]);
    let mut s_bytes = [0u8; 32];
    s_bytes.copy_from_slice(&signature[32..]);
    let (Some(r), Some(a), Some(s)) = (
        CompressedEdwardsY(r_bytes).decompress_rfc8032(),
        CompressedEdwardsY(*public).decompress_rfc8032(),
        their_scalar(&s_bytes),
    ) else {
        return false;
    };
    let mut hasher = Sha512::new();
    hasher.update(r_bytes);
    hasher.update(public);
    hasher.update(message);
    let k = TheirScalar::from_bytes_mod_order_wide(&hasher.finalize().into());
    let check = TheirPoint::vartime_double_scalar_mul_basepoint(&-k, &a, &s) - r;
    check.mul_by_cofactor().is_identity()
}

pub fn strict_oracle(public: &Bytes, message: &[u8], signature: &[u8; 64]) -> bool {
    ed25519_dalek::VerifyingKey::from_bytes(public).is_ok_and(|key| {
        key.verify_strict(message, &ed25519_dalek::Signature::from_bytes(signature))
            .is_ok()
    })
}

pub fn signatures(input: &Input, counts: &mut Counts) {
    use ed25519_dalek::Signer as _;
    let key = SigningKey::from_seed(&input.seed);
    let theirs = ed25519_dalek::SigningKey::from_bytes(&input.seed);
    counts.evaluate(PUBLIC_KEY);
    counts.agree(
        PUBLIC_KEY,
        "ed25519-dalek",
        key.public_key(),
        &theirs.verifying_key().to_bytes(),
    );
    counts.evaluate(SIGN);
    counts.agree(
        SIGN,
        "ed25519-dalek",
        &key.sign(&input.message).expect("signing succeeds"),
        &theirs.sign(&input.message).to_bytes(),
    );
    let (public, message, signature) = (&input.public, &input.message, &input.signature);
    counts.evaluate(VERIFY_STRICT);
    let strict = ed25519::verify_strict(public, message, signature).is_ok();
    counts.agree(
        VERIFY_STRICT,
        "ed25519-dalek",
        &[u8::from(strict)],
        &[u8::from(strict_oracle(public, message, signature))],
    );
    counts.evaluate(VERIFY_STRICT_SECRET);
    counts.agree(
        VERIFY_STRICT_SECRET,
        "verify_strict",
        &[u8::from(
            ed25519::verify_strict_secret(public, message, signature).is_ok(),
        )],
        &[u8::from(strict)],
    );
    counts.evaluate(VERIFY);
    let cofactored = ed25519::verify(public, message, signature).is_ok();
    counts.agree(
        VERIFY,
        "RFC 8032 over curve25519-dalek",
        &[u8::from(cofactored)],
        &[u8::from(rfc8032_oracle(public, message, signature))],
    );
    counts.evaluate(VERIFY_AGREE);
    let canonical = EdwardsPoint::decompress(public, true).is_some()
        && EdwardsPoint::decompress(&signature[..32].try_into().expect("32"), true).is_some();
    counts.agree(
        VERIFY_AGREE,
        "the implication",
        &[u8::from(strict && canonical && !cofactored)],
        &[0],
    );
}
