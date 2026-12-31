use ecc_field::{Fe, FieldParams};
use ecc_p384::{Point, hybrid};
use fiat_crypto::p384_64 as fiat_base;
use fiat_crypto::p384_scalar_64 as fiat_scalar;
use p384::elliptic_curve::group::Group as _;
use p384::elliptic_curve::sec1::{FromSec1Point as _, ToSec1Point as _};

use crate::harness::{
    CHECK_ORDER, Counts, ECDH, ELEMENT_TO_SHARED_SECRET, EXP, EXP_BATCH, EXP_GENERATOR, FIELD_ADD,
    FIELD_DECODE, PUBLIC_KEY, PUBLIC_KEY_COORDINATES, PUBLIC_KEY_DECODE, RANDOM_SCALAR,
    SCALAR_OFFSET, SEC1_DECODE, SEC1_ENCODE, SECRET_KEY, agree, outcome,
};
use crate::input::{Input, VALUE_BYTES};

pub type Bytes = [u8; VALUE_BYTES];
pub type P384Field =
    <p384::NistP384 as p384::elliptic_curve::hazmat::FieldArithmetic>::FieldElement;
const LIMBS: usize = VALUE_BYTES / 8;
const OPS: usize = 7;
const FIAT_OPS: usize = OPS - 1;
const COMPACT_LEN: usize = VALUE_BYTES + 1;
const COMPACT_TAG: u8 = 0x05;

pub fn field_bytes(value: &Bytes) -> p384::FieldBytes {
    value.iter().copied().collect()
}

pub fn array(bytes: &[u8]) -> Bytes {
    let mut out = [0u8; VALUE_BYTES];
    out.copy_from_slice(bytes);
    out
}

pub fn ours_bytes<F: FieldParams<LIMBS>>(value: &Fe<LIMBS, F>) -> Bytes {
    let mut out = [0u8; VALUE_BYTES];
    value.write_be_bytes(&mut out);
    out
}

fn ours_results<F: FieldParams<LIMBS>>(a: &Fe<LIMBS, F>, b: &Fe<LIMBS, F>) -> [Option<Bytes>; OPS] {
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

macro_rules! incumbent_results {
    ($ty:ty, $a:expr, $b:expr) => {{
        let (a, b): ($ty, $ty) = ($a, $b);
        let inverse: Option<$ty> = a.invert().into();
        [
            Some(array(&a.add(&b).to_bytes())),
            Some(array(&a.sub(&b).to_bytes())),
            Some(array(&a.neg().to_bytes())),
            Some(array(&a.double().to_bytes())),
            Some(array(&a.multiply(&b).to_bytes())),
            Some(array(&a.square().to_bytes())),
            inverse.map(|inverse| array(&inverse.to_bytes())),
        ]
    }};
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

macro_rules! fiat_results {
    ($fiat:ident, base, $a:expr, $b:expr) => {{
        use $fiat::{
            fiat_p384_add as add, fiat_p384_from_montgomery as from_mont,
            fiat_p384_montgomery_domain_field_element as Mont, fiat_p384_mul as mul,
            fiat_p384_non_montgomery_domain_field_element as Plain, fiat_p384_opp as opp,
            fiat_p384_square as square, fiat_p384_sub as sub, fiat_p384_to_montgomery as to_mont,
        };
        fiat_body!(
            add, from_mont, Mont, mul, Plain, opp, square, sub, to_mont, $a, $b
        )
    }};
    ($fiat:ident, scalar, $a:expr, $b:expr) => {{
        use $fiat::{
            fiat_p384_scalar_add as add, fiat_p384_scalar_from_montgomery as from_mont,
            fiat_p384_scalar_montgomery_domain_field_element as Mont, fiat_p384_scalar_mul as mul,
            fiat_p384_scalar_non_montgomery_domain_field_element as Plain,
            fiat_p384_scalar_opp as opp, fiat_p384_scalar_square as square,
            fiat_p384_scalar_sub as sub, fiat_p384_scalar_to_montgomery as to_mont,
        };
        fiat_body!(
            add, from_mont, Mont, mul, Plain, opp, square, sub, to_mont, $a, $b
        )
    }};
}

macro_rules! fiat_body {
    ($add:ident, $from:ident, $mont:ident, $mul:ident, $plain:ident, $opp:ident, $square:ident,
     $sub:ident, $to:ident, $a:expr, $b:expr) => {{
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
            leave(&out)
        };
        let mut negated = $mont([0; LIMBS]);
        $opp(&mut negated, &a);
        let mut squared = $mont([0; LIMBS]);
        $square(&mut squared, &a);
        let results: [Bytes; FIAT_OPS] = [
            binary($add, &a, &b),
            binary($sub, &a, &b),
            leave(&negated),
            binary($add, &a, &a),
            binary($mul, &a, &b),
            leave(&squared),
        ];
        results
    }};
}

pub fn fields(input: &Input, counts: &mut Counts) {
    let (a, b) = (&input.a, &input.b);
    let (ours, ours_decoded) = decode_pair::<ecc_p384::BaseField>(a, b);
    let theirs = (
        Option::<P384Field>::from(P384Field::from_bytes(&field_bytes(a))),
        Option::<P384Field>::from(P384Field::from_bytes(&field_bytes(b))),
    );
    compare_decodings(
        counts,
        FIELD_DECODE,
        ours_decoded,
        [theirs.0.is_some(), theirs.1.is_some()],
    );
    if let (Some((oa, ob)), (Some(ta), Some(tb))) = (ours, theirs) {
        let fiat = fiat_results!(fiat_base, base, a, b);
        compare_results(
            counts,
            FIELD_ADD,
            &ours_results(&oa, &ob),
            &incumbent_results!(P384Field, ta, tb),
            &fiat,
        );
    }
    let (ours, ours_decoded) = decode_pair::<ecc_p384::ScalarField>(a, b);
    let theirs = (scalar(a), scalar(b));
    compare_decodings(
        counts,
        FIELD_DECODE + SCALAR_OFFSET,
        ours_decoded,
        [theirs.0.is_some(), theirs.1.is_some()],
    );
    if let (Some((oa, ob)), (Some(ta), Some(tb))) = (ours, theirs) {
        let fiat = fiat_results!(fiat_scalar, scalar, a, b);
        let first = FIELD_ADD + SCALAR_OFFSET;
        compare_results(
            counts,
            first,
            &ours_results(&oa, &ob),
            &incumbent_results!(p384::Scalar, ta, tb),
            &fiat,
        );
    }
}

type Pair<F> = (Fe<LIMBS, F>, Fe<LIMBS, F>);

fn decode_pair<F: FieldParams<LIMBS>>(a: &Bytes, b: &Bytes) -> (Option<Pair<F>>, [bool; 2]) {
    let (oa, a_ok) = Fe::<LIMBS, F>::from_be_bytes(a);
    let (ob, b_ok) = Fe::<LIMBS, F>::from_be_bytes(b);
    let decoded = [a_ok.to_bool(), b_ok.to_bool()];
    ((decoded[0] && decoded[1]).then_some((oa, ob)), decoded)
}

pub fn scalar(value: &Bytes) -> Option<p384::Scalar> {
    p384::Scalar::from_bytes(&field_bytes(value)).into()
}

fn compare_decodings(counts: &mut Counts, check: usize, ours: [bool; 2], theirs: [bool; 2]) {
    counts.evaluate(check);
    agree(
        counts,
        check,
        "p384",
        &ours.map(u8::from),
        &theirs.map(u8::from),
    );
}

fn compare_results(
    counts: &mut Counts,
    first: usize,
    ours: &[Option<Bytes>; OPS],
    theirs: &[Option<Bytes>; OPS],
    fiat: &[Bytes; FIAT_OPS],
) {
    for op in 0..OPS {
        counts.evaluate(first + op);
        agree(
            counts,
            first + op,
            "p384",
            &outcome(ours[op]),
            &outcome(theirs[op]),
        );
        if let Some(fiat) = fiat.get(op) {
            agree(
                counts,
                first + op,
                "fiat-crypto",
                &outcome(ours[op]),
                &outcome(Some(fiat)),
            );
        }
    }
}

pub fn keys(input: &Input, counts: &mut Counts) {
    let ours = ecc_p384::SecretKey::from_bytes(&input.k).ok();
    let theirs = p384::SecretKey::from_bytes(&field_bytes(&input.k)).ok();
    counts.evaluate(SECRET_KEY);
    agree(
        counts,
        SECRET_KEY,
        "p384",
        &outcome(ours.as_ref().map(ecc_p384::SecretKey::to_bytes)),
        &outcome(theirs.as_ref().map(|key| array(&key.to_bytes()))),
    );
    if let (Some(ours), Some(theirs)) = (ours, theirs) {
        counts.evaluate(PUBLIC_KEY);
        agree(
            counts,
            PUBLIC_KEY,
            "p384",
            &ours.public_key().point().to_uncompressed(),
            theirs.public_key().to_sec1_point(false).as_bytes(),
        );
    }
}

pub fn incumbent_point(encoding: &[u8]) -> Option<p384::AffinePoint> {
    let encoded = p384::Sec1Point::from_bytes(encoding).ok()?;
    p384::AffinePoint::from_sec1_point(&encoded).into()
}

pub fn ours_point(encoding: &[u8]) -> Option<Vec<u8>> {
    match Point::from_sec1(encoding).ok()? {
        Point::Identity => Some(vec![0]),
        Point::Affine(point) => Some(point.to_uncompressed().to_vec()),
    }
}

fn compare_decoding(
    counts: &mut Counts,
    check: usize,
    encoding: &[u8],
    ours: Option<Vec<u8>>,
    theirs: Option<Vec<u8>>,
) {
    counts.evaluate(check);
    let compact = encoding.len() == COMPACT_LEN && encoding[0] == COMPACT_TAG;
    if compact && ours.is_none() && theirs.is_some() {
        counts.compact_refusals += 1;
        return;
    }
    agree(counts, check, "p384", &outcome(ours), &outcome(theirs));
}

pub fn encodings(input: &Input, counts: &mut Counts) {
    let encoding = &input.encoding;
    let theirs = incumbent_point(encoding);
    let uncompressed = theirs.map(|point| point.to_sec1_point(false).as_bytes().to_vec());
    compare_decoding(
        counts,
        SEC1_DECODE,
        encoding,
        ours_point(encoding),
        uncompressed,
    );
    if let (Ok(Point::Affine(ours)), Some(theirs)) = (Point::from_sec1(encoding), theirs) {
        counts.evaluate(SEC1_ENCODE);
        let compressed = theirs.to_sec1_point(true);
        agree(
            counts,
            SEC1_ENCODE,
            "p384",
            &ours.to_compressed(),
            compressed.as_bytes(),
        );
        let uncompressed = theirs.to_sec1_point(false);
        agree(
            counts,
            SEC1_ENCODE,
            "p384",
            &ours.to_uncompressed(),
            uncompressed.as_bytes(),
        );
    }
    let ours = ecc_p384::PublicKey::from_sec1(encoding).ok();
    let theirs = p384::PublicKey::from_sec1_bytes(encoding).ok();
    compare_decoding(
        counts,
        PUBLIC_KEY_DECODE,
        encoding,
        ours.map(|key| key.point().to_uncompressed().to_vec()),
        theirs.map(|key| key.to_sec1_point(false).as_bytes().to_vec()),
    );
    counts.evaluate(PUBLIC_KEY_COORDINATES);
    agree(
        counts,
        PUBLIC_KEY_COORDINATES,
        "p384",
        &outcome(public_key_from_coordinates(input)),
        &outcome(incumbent_from_coordinates(input)),
    );
}

pub fn public_key_from_coordinates(input: &Input) -> Option<Vec<u8>> {
    let key = ecc_p384::PublicKey::from_coordinates(&input.a, &input.b).ok()?;
    Some(key.point().to_uncompressed().to_vec())
}

pub fn incumbent_from_coordinates(input: &Input) -> Option<Vec<u8>> {
    let (x, y) = (field_bytes(&input.a), field_bytes(&input.b));
    let encoded = p384::Sec1Point::from_affine_coordinates(&x, &y, false);
    let key: Option<p384::PublicKey> = p384::PublicKey::from_sec1_point(&encoded).into();
    Some(key?.to_sec1_point(false).as_bytes().to_vec())
}

pub fn ecdh(input: &Input, counts: &mut Counts) {
    let Some((ours_secret, theirs_secret, ours_public, theirs_public)) = key_pairs(input) else {
        return;
    };
    counts.evaluate(ECDH);
    let ours = ours_secret.diffie_hellman(&ours_public).ok();
    let theirs =
        p384::ecdh::diffie_hellman(theirs_secret.to_nonzero_scalar(), theirs_public.as_affine());
    agree(
        counts,
        ECDH,
        "p384",
        &outcome(ours.as_ref().map(ecc_p384::SharedSecret::as_bytes)),
        &outcome(Some(theirs.raw_secret_bytes())),
    );
    counts.evaluate(CHECK_ORDER);
    let point = p384::ProjectivePoint::from(*theirs_public.as_affine());
    let n_minus_one = -p384::Scalar::ONE;
    let order_is_n = (point * n_minus_one + point).is_identity();
    agree(
        counts,
        CHECK_ORDER,
        "p384",
        &[u8::from(ours_public.check_order().is_ok())],
        &[u8::from(bool::from(order_is_n))],
    );
}

type KeyPairs = (
    ecc_p384::SecretKey,
    p384::SecretKey,
    ecc_p384::PublicKey,
    p384::PublicKey,
);

pub fn key_pairs(input: &Input) -> Option<KeyPairs> {
    let ours_secret = ecc_p384::SecretKey::from_bytes(&input.k).ok()?;
    let theirs_secret = p384::SecretKey::from_bytes(&field_bytes(&input.k)).ok()?;
    let ours_public = ecc_p384::PublicKey::from_sec1(&input.encoding).ok()?;
    let theirs_public = p384::PublicKey::from_sec1_bytes(&input.encoding).ok()?;
    Some((ours_secret, theirs_secret, ours_public, theirs_public))
}

pub fn incumbent_exp(point: &p384::AffinePoint, x: &p384::Scalar) -> Option<Vec<u8>> {
    let product = (p384::ProjectivePoint::from(*point) * x).to_affine();
    let encoded = product.to_sec1_point(false);
    (encoded.len() == hybrid::NELEM).then(|| encoded.as_bytes().to_vec())
}

pub fn incumbent_element(element: &[u8]) -> Option<p384::AffinePoint> {
    if element.len() != hybrid::NELEM {
        return None;
    }
    incumbent_point(element)
        .filter(|point| !bool::from(p384::ProjectivePoint::from(*point).is_identity()))
}

pub fn hybrid(input: &Input, counts: &mut Counts) {
    let encoding = &input.encoding;
    let (ours_k, k_ok) = ecc_p384::Scalar::from_be_bytes(&input.k);
    if let (true, Some(theirs_k)) = (k_ok.to_bool(), scalar(&input.k)) {
        counts.evaluate(EXP_GENERATOR);
        let generator = p384::AffinePoint::GENERATOR;
        agree(
            counts,
            EXP_GENERATOR,
            "p384",
            &outcome(hybrid::exp(&hybrid::GENERATOR, &ours_k).ok()),
            &outcome(incumbent_exp(&generator, &theirs_k)),
        );
        counts.evaluate(EXP);
        let theirs = incumbent_element(encoding).and_then(|point| incumbent_exp(&point, &theirs_k));
        agree(
            counts,
            EXP,
            "p384",
            &outcome(hybrid::exp(encoding, &ours_k).ok()),
            &outcome(theirs),
        );
        counts.evaluate(EXP_BATCH);
        let element = |bytes: &[u8]| -> [u8; hybrid::NELEM] {
            let mut out = [0u8; hybrid::NELEM];
            let len = bytes.len().min(hybrid::NELEM);
            out[..len].copy_from_slice(&bytes[..len]);
            out
        };
        let batch = [
            element(encoding),
            hybrid::GENERATOR,
            element(&input.seed),
            element(encoding),
        ];
        for (element, ours) in batch.iter().zip(hybrid::exp_batch(&batch, &ours_k)) {
            let theirs =
                incumbent_element(element).and_then(|point| incumbent_exp(&point, &theirs_k));
            agree(
                counts,
                EXP_BATCH,
                "p384",
                &outcome(ours.ok()),
                &outcome(theirs),
            );
        }
    }
    counts.evaluate(ELEMENT_TO_SHARED_SECRET);
    let theirs =
        incumbent_element(encoding).map(|point| point.to_sec1_point(false).x().map(|x| array(x)));
    agree(
        counts,
        ELEMENT_TO_SHARED_SECRET,
        "p384",
        &outcome(hybrid::element_to_shared_secret(encoding).ok()),
        &outcome(theirs.flatten()),
    );
    counts.evaluate(RANDOM_SCALAR);
    let ours = hybrid::random_scalar(&input.seed)
        .ok()
        .map(|k| ours_bytes(&k));
    let theirs = seed_windows(&input.seed).into_iter().flatten().next();
    agree(
        counts,
        RANDOM_SCALAR,
        "p384",
        &outcome(ours),
        &outcome(theirs),
    );
}

pub fn seed_windows(seed: &[u8]) -> Vec<Option<Bytes>> {
    let window = |octets: &[u8]| {
        let mut padded = [0u8; VALUE_BYTES];
        padded[VALUE_BYTES - octets.len()..].copy_from_slice(octets);
        scalar(&padded)
            .filter(|k| !bool::from(k.is_zero()))
            .map(|k| array(&k.to_bytes()))
    };
    let mut windows = vec![window(&seed[..seed.len().min(hybrid::NSCALAR)])];
    let mut start = hybrid::NSCALAR;
    while start + hybrid::NSCALAR <= seed.len() {
        windows.push(window(&seed[start..start + hybrid::NSCALAR]));
        start += hybrid::NSCALAR;
    }
    windows
}
