use ecc_p384::{FieldElement, Point, hybrid};
use p384::elliptic_curve::sec1::ToEncodedPoint as _;

use crate::checks::{
    array, field_bytes, incumbent_exp, incumbent_from_coordinates, incumbent_point, key_pairs,
    ours_bytes, scalar, seed_windows,
};
use crate::harness::{CANARIES, Counts, outcome};
use crate::input::{Input, N, P};

const FIELD_SUB_SWAPPED: usize = 0;
const SCALAR_DECODE_UNREDUCED: usize = 1;
const COMPRESSED_PARITY_FLIPPED: usize = 2;
const EXP_DROPS_TOP_WINDOW: usize = 3;
const ECDH_OUTPUTS_Y: usize = 4;
const ACCEPTS_OFF_CURVE: usize = 5;
const RANDOM_SCALAR_LAST_WINDOW: usize = 6;

const _: () = assert!(CANARIES.len() == 7, "every canary has an index above");

pub fn run(input: &Input, counts: &mut Counts) {
    field_sub_swapped(input, counts);
    let theirs = scalar(&input.k).map(|k| array(&k.to_bytes()));
    counts.canary(
        SCALAR_DECODE_UNREDUCED,
        input.k >= N,
        &outcome(Some(input.k)),
        &outcome(theirs),
    );
    compressed_parity_flipped(input, counts);
    exp_drops_top_window(input, counts);
    ecdh_outputs_y(input, counts);
    accepts_off_curve(input, counts);
    random_scalar_last_window(input, counts);
}

fn field_sub_swapped(input: &Input, counts: &mut Counts) {
    let (a, a_ok) = FieldElement::from_be_bytes(&input.a);
    let (b, b_ok) = FieldElement::from_be_bytes(&input.b);
    let theirs_a = p384::FieldElement::from_bytes(&field_bytes(&input.a));
    let theirs_b = p384::FieldElement::from_bytes(&field_bytes(&input.b));
    let (Some(ta), Some(tb)) = (
        Option::<p384::FieldElement>::from(theirs_a),
        Option::<p384::FieldElement>::from(theirs_b),
    ) else {
        return;
    };
    let armed = a_ok.to_bool() && b_ok.to_bool() && input.a != input.b;
    let theirs = array(&ta.sub(&tb).to_bytes());
    counts.canary(FIELD_SUB_SWAPPED, armed, &ours_bytes(&b.sub(&a)), &theirs);
}

fn compressed_parity_flipped(input: &Input, counts: &mut Counts) {
    let encoding = &input.encoding;
    let compressed = encoding.len() == ecc_p384::COMPRESSED_BYTES && matches!(encoding[0], 2 | 3);
    let Some(theirs) = incumbent_point(encoding).filter(|_| compressed) else {
        return;
    };
    let mut flipped = encoding.clone();
    flipped[0] ^= 1;
    let planted = match Point::from_sec1(&flipped) {
        Ok(Point::Affine(point)) => Some(point.to_uncompressed().to_vec()),
        _ => None,
    };
    let theirs = theirs.to_encoded_point(false);
    counts.canary(
        COMPRESSED_PARITY_FLIPPED,
        true,
        &outcome(planted),
        &outcome(Some(theirs.as_bytes())),
    );
}

fn exp_drops_top_window(input: &Input, counts: &mut Counts) {
    let Some(theirs_k) = scalar(&input.k) else {
        return;
    };
    let mut truncated = input.k;
    truncated[0] &= 0x0f;
    let (planted_k, _) = ecc_p384::Scalar::from_be_bytes(&truncated);
    let planted = hybrid::exp(&hybrid::GENERATOR, &planted_k).ok();
    let theirs = incumbent_exp(&p384::AffinePoint::GENERATOR, &theirs_k);
    counts.canary(
        EXP_DROPS_TOP_WINDOW,
        input.k[0] >> 4 != 0,
        &outcome(planted),
        &outcome(theirs),
    );
}

fn ecdh_outputs_y(input: &Input, counts: &mut Counts) {
    let Some((ours_secret, theirs_secret, ours_public, theirs_public)) = key_pairs(input) else {
        return;
    };
    let peer = ours_public.point().to_uncompressed();
    let (k, _) = ecc_p384::Scalar::from_be_bytes(&ours_secret.to_bytes());
    let Ok(product) = hybrid::exp(&peer, &k) else {
        return;
    };
    let theirs =
        p384::ecdh::diffie_hellman(theirs_secret.to_nonzero_scalar(), theirs_public.as_affine());
    let planted = &product[1 + ecc_p384::FIELD_BYTES..];
    counts.canary(ECDH_OUTPUTS_Y, true, planted, theirs.raw_secret_bytes());
}

fn accepts_off_curve(input: &Input, counts: &mut Counts) {
    let in_range = input.a < P && input.b < P;
    let planted = in_range.then(|| [&[0x04][..], &input.a, &input.b].concat());
    let theirs = incumbent_from_coordinates(input);
    let armed = in_range && theirs.is_none();
    counts.canary(
        ACCEPTS_OFF_CURVE,
        armed,
        &outcome(planted),
        &outcome(theirs),
    );
}

fn random_scalar_last_window(input: &Input, counts: &mut Counts) {
    let windows = seed_windows(&input.seed);
    let valid: Vec<_> = windows.into_iter().flatten().collect();
    let (Some(first), Some(last)) = (valid.first(), valid.last()) else {
        return;
    };
    counts.canary(RANDOM_SCALAR_LAST_WINDOW, first != last, last, first);
}
