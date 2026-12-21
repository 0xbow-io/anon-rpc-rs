use ecc_field::{Fe, FieldParams};
use ecc_p256::ecdsa::{self, Signature};
use ecc_p256::hybrid::{self, NELEM, NSCALAR};
use ecc_p256::{Point, ProjectivePoint, PublicKey, Scalar, SecretKey};
use fiat_crypto::p256_64 as fiat_base;
use fiat_crypto::p256_scalar_64 as fiat_scalar;
use p256::ecdsa::signature::hazmat::{PrehashSigner as _, PrehashVerifier as _};
use p256::elliptic_curve::ff::{Field as _, PrimeField as _};
use p256::elliptic_curve::group::Group as _;
use p256::elliptic_curve::sec1::ToEncodedPoint as _;

use super::input::{Input, SignatureForm, VALUE_BYTES, incumbent_key, multiple_of_g, reduced};
use crate::common::{Counts, outcome};

pub type Bytes = [u8; VALUE_BYTES];
const LIMBS: usize = VALUE_BYTES / 8;
pub const OPS: usize = 7;

pub const FIELD_DECODE: usize = 0;
pub const FIELD_ADD: usize = 1;
pub const SCALAR_OFFSET: usize = 8;
pub const SCALAR_REDUCE: usize = 16;
pub const SECRET_KEY: usize = 17;
pub const PUBLIC_KEY: usize = 18;
pub const SEC1_DECODE: usize = 19;
pub const SEC1_ENCODE: usize = 20;
pub const MUL: usize = 21;
pub const MUL_BASE: usize = 22;
pub const ADD: usize = 23;
pub const ECDH: usize = 24;
pub const SIGN: usize = 25;
pub const VERIFY: usize = 26;
pub const DER_DECODE: usize = 27;
pub const DER_ENCODE: usize = 28;
pub const HYBRID_EXP: usize = 29;
pub const RANDOM_SCALAR: usize = 30;
pub const VERIFY_VARTIME: usize = 31;
const COMPACT: usize = 0;
const DIGEST_AT_OR_ABOVE_N: usize = 1;

const _: () = assert!(
    super::CHECKS.len() == VERIFY_VARTIME + 1,
    "every check has an index above"
);

pub fn ours_bytes<F: FieldParams<LIMBS>>(value: &Fe<LIMBS, F>) -> Bytes {
    let mut out = [0u8; VALUE_BYTES];
    value.write_be_bytes(&mut out);
    out
}

fn limbs(value: &Bytes) -> [u64; LIMBS] {
    core::array::from_fn(|i| {
        let end = VALUE_BYTES - 8 * i;
        u64::from_be_bytes(value[end - 8..end].try_into().expect("eight octets"))
    })
}

fn from_limbs(value: &[u64; LIMBS]) -> Bytes {
    let mut out = [0u8; VALUE_BYTES];
    for (i, limb) in value.iter().enumerate() {
        let end = VALUE_BYTES - 8 * i;
        out[end - 8..end].copy_from_slice(&limb.to_be_bytes());
    }
    out
}

pub fn ours_results<F: FieldParams<LIMBS>>(
    a: &Fe<LIMBS, F>,
    b: &Fe<LIMBS, F>,
) -> [Option<Bytes>; OPS] {
    let inverse = (!a.is_zero().to_bool()).then(|| ours_bytes(&a.invert()));
    [
        Some(ours_bytes(&a.add(b))),
        Some(ours_bytes(&a.sub(b))),
        Some(ours_bytes(&a.neg())),
        Some(ours_bytes(&a.double())),
        Some(ours_bytes(&a.mul(b))),
        Some(ours_bytes(&a.square())),
        inverse,
    ]
}

macro_rules! fiat_body {
    ($m:ident, $add:ident, $from:ident, $mont:ident, $mul:ident, $plain:ident, $opp:ident,
     $square:ident, $sub:ident, $to:ident, $a:expr, $b:expr, $modulus:expr) => {{
        use $m::{$add, $from, $mont, $mul, $opp, $plain, $square, $sub, $to};
        let enter = |value: &Bytes| {
            let mut out = $mont([0; LIMBS]);
            $to(&mut out, &$plain(limbs(value)));
            out
        };
        let leave = |value: &$mont| {
            let mut out = $plain([0; LIMBS]);
            $from(&mut out, value);
            from_limbs(&out.0)
        };
        let (a, b) = (enter($a), enter($b));
        let binary = |op: fn(&mut $mont, &$mont, &$mont), x: &$mont, y: &$mont| {
            let mut out = $mont([0; LIMBS]);
            op(&mut out, x, y);
            out
        };
        let mut negated = $mont([0; LIMBS]);
        $opp(&mut negated, &a);
        let mut squared = $mont([0; LIMBS]);
        $square(&mut squared, &a);
        let mut exponent = limbs(&$modulus);
        exponent[0] -= 2;
        let mut power = enter(&{
            let mut one = [0u8; VALUE_BYTES];
            one[VALUE_BYTES - 1] = 1;
            one
        });
        for bit in (0..256).rev() {
            power = binary($mul, &power, &power);
            if (exponent[bit / 64] >> (bit % 64)) & 1 == 1 {
                power = binary($mul, &power, &a);
            }
        }
        let zero = leave(&a) == [0; VALUE_BYTES];
        [
            Some(leave(&binary($add, &a, &b))),
            Some(leave(&binary($sub, &a, &b))),
            Some(leave(&negated)),
            Some(leave(&binary($add, &a, &a))),
            Some(leave(&binary($mul, &a, &b))),
            Some(leave(&squared)),
            (!zero).then(|| leave(&power)),
        ]
    }};
}

pub fn fiat_base(a: &Bytes, b: &Bytes) -> [Option<Bytes>; OPS] {
    fiat_body!(
        fiat_base,
        fiat_p256_add,
        fiat_p256_from_montgomery,
        fiat_p256_montgomery_domain_field_element,
        fiat_p256_mul,
        fiat_p256_non_montgomery_domain_field_element,
        fiat_p256_opp,
        fiat_p256_square,
        fiat_p256_sub,
        fiat_p256_to_montgomery,
        a,
        b,
        super::input::P
    )
}

fn fiat_scalar(a: &Bytes, b: &Bytes) -> [Option<Bytes>; OPS] {
    fiat_body!(
        fiat_scalar,
        fiat_p256_scalar_add,
        fiat_p256_scalar_from_montgomery,
        fiat_p256_scalar_montgomery_domain_field_element,
        fiat_p256_scalar_mul,
        fiat_p256_scalar_non_montgomery_domain_field_element,
        fiat_p256_scalar_opp,
        fiat_p256_scalar_square,
        fiat_p256_scalar_sub,
        fiat_p256_scalar_to_montgomery,
        a,
        b,
        super::input::N
    )
}

pub fn incumbent_scalar(value: &Bytes) -> Option<p256::Scalar> {
    p256::Scalar::from_repr((*value).into()).into()
}

fn incumbent_scalar_results(a: p256::Scalar, b: p256::Scalar) -> [Option<Bytes>; OPS] {
    let bytes = |s: p256::Scalar| -> Bytes { s.to_bytes().into() };
    let inverse: Option<p256::Scalar> = a.invert().into();
    [
        Some(bytes(a + b)),
        Some(bytes(a - b)),
        Some(bytes(-a)),
        Some(bytes(a.double())),
        Some(bytes(a * b)),
        Some(bytes(a.square())),
        inverse.map(bytes),
    ]
}

pub fn fields(input: &Input, counts: &mut Counts) {
    let (a, b) = (&input.a, &input.b);
    let (oa, a_ok) = ecc_p256::FieldElement::from_be_bytes(a);
    let (ob, b_ok) = ecc_p256::FieldElement::from_be_bytes(b);
    let theirs = [*a < super::input::P, *b < super::input::P];
    counts.evaluate(FIELD_DECODE);
    counts.agree(
        FIELD_DECODE,
        "the range check",
        &[u8::from(a_ok.to_bool()), u8::from(b_ok.to_bool())],
        &theirs.map(u8::from),
    );
    if theirs == [true, true] {
        let fiat = fiat_base(a, b);
        compare_results(counts, FIELD_ADD, &ours_results(&oa, &ob), &[], &fiat);
    }
    let (scalar_a, a_in_range) = Scalar::from_be_bytes(a);
    let (scalar_b, b_in_range) = Scalar::from_be_bytes(b);
    let (ta, tb) = (incumbent_scalar(a), incumbent_scalar(b));
    counts.evaluate(FIELD_DECODE + SCALAR_OFFSET);
    counts.agree(
        FIELD_DECODE + SCALAR_OFFSET,
        "p256",
        &[
            u8::from(a_in_range.to_bool()),
            u8::from(b_in_range.to_bool()),
        ],
        &[u8::from(ta.is_some()), u8::from(tb.is_some())],
    );
    if let (Some(ta), Some(tb)) = (ta, tb) {
        let fiat = fiat_scalar(a, b);
        compare_results(
            counts,
            FIELD_ADD + SCALAR_OFFSET,
            &ours_results(&scalar_a, &scalar_b),
            &incumbent_scalar_results(ta, tb),
            &fiat,
        );
    }
    counts.evaluate(SCALAR_REDUCE);
    let ours = ours_bytes(&ecc_p256::reduce_scalar(&input.digest));
    let theirs: Bytes = reduced(&input.digest).to_bytes().into();
    counts.agree(SCALAR_REDUCE, "p256", &ours, &theirs);
}

fn compare_results(
    counts: &mut Counts,
    first: usize,
    ours: &[Option<Bytes>; OPS],
    theirs: &[Option<Bytes>],
    fiat: &[Option<Bytes>; OPS],
) {
    for op in 0..OPS {
        counts.evaluate(first + op);
        if let Some(theirs) = theirs.get(op) {
            counts.agree(first + op, "p256", &outcome(ours[op]), &outcome(*theirs));
        }
        counts.agree(
            first + op,
            "fiat-crypto",
            &outcome(ours[op]),
            &outcome(fiat[op]),
        );
    }
}

pub fn ours_encoding(point: &ProjectivePoint) -> Vec<u8> {
    match point.to_point() {
        Point::Identity => vec![0],
        Point::Affine(affine) => affine.to_compressed().to_vec(),
    }
}

pub fn incumbent_encoding(point: &p256::ProjectivePoint) -> Vec<u8> {
    point.to_affine().to_encoded_point(true).as_bytes().to_vec()
}

pub fn keys(input: &Input, counts: &mut Counts) {
    let ours = SecretKey::from_bytes(&input.k).ok();
    let theirs = p256::SecretKey::from_bytes(&input.k.into()).ok();
    counts.evaluate(SECRET_KEY);
    counts.agree(
        SECRET_KEY,
        "p256",
        &[u8::from(ours.is_some())],
        &[u8::from(theirs.is_some())],
    );
    if let (Some(ours), Some(theirs)) = (ours, theirs) {
        counts.evaluate(PUBLIC_KEY);
        let ours = ours.public_key();
        let theirs = theirs.public_key();
        counts.agree(
            PUBLIC_KEY,
            "p256",
            &ours.point().to_uncompressed(),
            theirs.to_encoded_point(false).as_bytes(),
        );
        counts.agree(
            PUBLIC_KEY,
            "p256",
            &ours.point().to_compressed(),
            theirs.to_encoded_point(true).as_bytes(),
        );
    }
}

pub fn encodings(input: &Input, counts: &mut Counts) {
    let encoding = &input.encoding;
    let ours = PublicKey::from_sec1(encoding).ok();
    let theirs = p256::PublicKey::from_sec1_bytes(encoding).ok();
    counts.evaluate(SEC1_DECODE);
    let compact = encoding.first() == Some(&0x05);
    if ours.is_none() && theirs.is_some() && compact {
        counts.expect(COMPACT);
        return;
    }
    let ours_bytes = ours.map(|key| key.point().to_uncompressed().to_vec());
    let theirs_bytes = theirs.map(|key| key.to_encoded_point(false).as_bytes().to_vec());
    counts.agree(
        SEC1_DECODE,
        "p256",
        &outcome(ours_bytes),
        &outcome(theirs_bytes),
    );
    if let (Some(ours), Some(theirs)) = (ours, theirs) {
        counts.evaluate(SEC1_ENCODE);
        counts.agree(
            SEC1_ENCODE,
            "p256",
            &ours.point().to_compressed(),
            theirs.to_encoded_point(true).as_bytes(),
        );
    }
}

fn keys_of(input: &Input) -> (PublicKey, p256::PublicKey) {
    if let (Ok(ours), Ok(theirs)) = (
        PublicKey::from_sec1(&input.encoding),
        p256::PublicKey::from_sec1_bytes(&input.encoding),
    ) {
        return (ours, theirs);
    }
    let mut k2 = input.k2;
    if !bool::from(reduced(&k2).is_zero()) {
        let theirs = p256::PublicKey::from_affine(multiple_of_g(&k2)).expect("not the identity");
        let ours = PublicKey::from_sec1(theirs.to_encoded_point(false).as_bytes())
            .expect("the incumbent's key decodes");
        return (ours, theirs);
    }
    k2 = [0; VALUE_BYTES];
    k2[VALUE_BYTES - 1] = 1;
    let theirs = p256::PublicKey::from_affine(multiple_of_g(&k2)).expect("G");
    (
        PublicKey::from_sec1(theirs.to_encoded_point(false).as_bytes()).expect("G decodes"),
        theirs,
    )
}

pub fn group(input: &Input, counts: &mut Counts) {
    let (q_ours, q_theirs) = keys_of(input);
    if let (Ok(ours), Ok(theirs)) = (
        SecretKey::from_bytes(&input.k),
        p256::SecretKey::from_bytes(&input.k.into()),
    ) {
        counts.evaluate(ECDH);
        let ours = ours.diffie_hellman(&q_ours).ok();
        let theirs = p256::ecdh::diffie_hellman(theirs.to_nonzero_scalar(), q_theirs.as_affine());
        counts.agree(
            ECDH,
            "p256",
            &outcome(ours.map(|z| *z.as_bytes())),
            &outcome(Some(&theirs.raw_secret_bytes()[..])),
        );
    }
    let (k_ours, k_ok) = Scalar::from_be_bytes(&input.a);
    let k_theirs = incumbent_scalar(&input.a);
    let (Some(k_theirs), true) = (k_theirs, k_ok.to_bool()) else {
        return;
    };
    let (q_ours, q_theirs) = (q_ours.point().projective(), q_theirs.to_projective());
    counts.evaluate(MUL);
    let product = q_ours.mul(&k_ours);
    let product_theirs = q_theirs * k_theirs;
    counts.agree(
        MUL,
        "p256",
        &ours_encoding(&product),
        &incumbent_encoding(&product_theirs),
    );
    counts.evaluate(MUL_BASE);
    let base = ProjectivePoint::mul_base(&k_ours);
    let base_theirs = p256::ProjectivePoint::GENERATOR * k_theirs;
    counts.agree(
        MUL_BASE,
        "p256",
        &ours_encoding(&base),
        &incumbent_encoding(&base_theirs),
    );
    counts.evaluate(ADD);
    for (ours, theirs) in [
        (product.add(&base), product_theirs + base_theirs),
        (product.add(&product), product_theirs + product_theirs),
        (product.double(), product_theirs.double()),
        (
            product.add(&product.neg()),
            product_theirs + (-product_theirs),
        ),
        (q_ours.add(&base), q_theirs + base_theirs),
    ] {
        counts.agree(
            ADD,
            "p256",
            &ours_encoding(&ours),
            &incumbent_encoding(&theirs),
        );
    }
}

pub fn signature_bytes(input: &Input) -> [u8; 64] {
    let key = incumbent_key(&input.k);
    let mut digest = input.digest;
    if input.signature == SignatureForm::OtherDigest {
        digest[0] ^= 1;
    }
    let signature: p256::ecdsa::Signature =
        key.sign_prehash(&digest).expect("a 32-octet digest signs");
    let mut bytes: [u8; 64] = signature.to_bytes().into();
    match input.signature {
        SignatureForm::Shaped => {
            bytes[..32].copy_from_slice(&input.a);
            bytes[32..].copy_from_slice(&input.b);
        }
        SignatureForm::Valid { negated: true } => {
            let s = incumbent_scalar(&bytes[32..].try_into().expect("32 octets"))
                .expect("a signature's s is below n");
            bytes[32..].copy_from_slice(&(-s).to_bytes());
        }
        _ => {}
    }
    bytes
}

pub fn incumbent_sign(key: &p256::ecdsa::SigningKey, digest: &Bytes) -> p256::ecdsa::Signature {
    let reduced: Bytes = reduced(digest).to_bytes().into();
    key.sign_prehash(&reduced).expect("a 32-octet digest signs")
}

pub fn signatures(input: &Input, counts: &mut Counts) {
    if let (Ok(ours), Ok(theirs)) = (
        SecretKey::from_bytes(&input.k),
        p256::ecdsa::SigningKey::from_bytes(&input.k.into()),
    ) {
        counts.evaluate(SIGN);
        let signature = ecdsa::sign_prehash(&ours, &input.digest).expect("signing succeeds");
        if input.digest >= super::input::N {
            counts.expect(DIGEST_AT_OR_ABOVE_N);
        }
        counts.agree(
            SIGN,
            "p256",
            &signature.to_bytes(),
            &incumbent_sign(&theirs, &input.digest).to_bytes(),
        );
        counts.evaluate(VERIFY_VARTIME);
        let accepted =
            ecc_p256::vartime::verify_prehash(&ours.public_key(), &input.digest, &signature);
        counts.agree(
            VERIFY_VARTIME,
            "own signature",
            &[u8::from(accepted.is_ok())],
            &[1],
        );
    }
    let bytes = signature_bytes(input);
    let ours_signature = Signature::from_bytes(&bytes).ok();
    let theirs_signature = p256::ecdsa::Signature::from_slice(&bytes).ok();
    let key = incumbent_key(&input.k);
    let theirs_key = *key.verifying_key();
    let ours_key = PublicKey::from_sec1(theirs_key.to_encoded_point(false).as_bytes())
        .expect("the incumbent's key decodes");
    counts.evaluate(VERIFY);
    let ours =
        ours_signature.is_some_and(|s| ecdsa::verify_prehash(&ours_key, &input.digest, &s).is_ok());
    let theirs =
        theirs_signature.is_some_and(|s| theirs_key.verify_prehash(&input.digest, &s).is_ok());
    counts.agree(VERIFY, "p256", &[u8::from(ours)], &[u8::from(theirs)]);
    counts.evaluate(VERIFY_VARTIME);
    let vartime = ours_signature
        .is_some_and(|s| ecc_p256::vartime::verify_prehash(&ours_key, &input.digest, &s).is_ok());
    counts.agree(
        VERIFY_VARTIME,
        "p256",
        &[u8::from(vartime)],
        &[u8::from(theirs)],
    );
}

pub fn der(input: &Input, counts: &mut Counts) {
    counts.evaluate(DER_DECODE);
    let ours = Signature::from_der(&input.der).ok();
    let theirs = p256::ecdsa::Signature::from_der(&input.der).ok();
    counts.agree(
        DER_DECODE,
        "p256",
        &outcome(ours.map(|s| s.to_bytes())),
        &outcome(theirs.map(|s| s.to_bytes())),
    );
    if let (Some(ours), Some(theirs)) = (ours, theirs) {
        counts.evaluate(DER_ENCODE);
        let bytes = ours.to_bytes();
        let mut out = [0u8; 80];
        let len = ecc_ecdsa::der::encode_signature(&bytes[..32], &bytes[32..], &mut out)
            .expect("a signature fits 80 octets");
        counts.agree(DER_ENCODE, "p256", &out[..len], theirs.to_der().as_bytes());
    }
}

pub fn draft_random_scalar(seed: &[u8]) -> Option<Bytes> {
    let first = seed.len().min(NSCALAR);
    let mut windows = vec![&seed[..first]];
    let mut start = NSCALAR;
    while start + NSCALAR <= seed.len() {
        windows.push(&seed[start..start + NSCALAR]);
        start += NSCALAR;
    }
    windows.into_iter().find_map(|window| {
        let mut padded = [0u8; VALUE_BYTES];
        padded[VALUE_BYTES - window.len()..].copy_from_slice(window);
        incumbent_scalar(&padded)
            .filter(|scalar| !bool::from(scalar.is_zero()))
            .map(|_| padded)
    })
}

pub fn nominal_group(input: &Input, counts: &mut Counts) {
    let scalar = incumbent_scalar(&input.a);
    let (ours_scalar, in_range) = Scalar::from_be_bytes(&input.a);
    if let (Some(theirs_scalar), true) = (scalar, in_range.to_bool()) {
        let k2_g = multiple_of_g(&input.k2).to_encoded_point(false);
        for element in [&input.encoding[..], &hybrid::GENERATOR[..], k2_g.as_bytes()] {
            counts.evaluate(HYBRID_EXP);
            let ours = hybrid::exp(element, &ours_scalar).ok();
            let theirs = (element.len() == NELEM)
                .then(|| p256::PublicKey::from_sec1_bytes(element).ok())
                .flatten()
                .map(|key| (key.to_projective() * theirs_scalar).to_affine())
                .filter(|point| !bool::from(point.is_identity()))
                .map(|point| point.to_encoded_point(false).as_bytes().to_vec());
            counts.agree(HYBRID_EXP, "p256", &outcome(ours), &outcome(theirs));
        }
    }
    counts.evaluate(RANDOM_SCALAR);
    let seed = input.seed();
    let ours = hybrid::random_scalar(&seed).ok().map(|s| ours_bytes(&s));
    counts.agree(
        RANDOM_SCALAR,
        "the draft's pseudocode",
        &outcome(ours),
        &outcome(draft_random_scalar(&seed)),
    );
}
