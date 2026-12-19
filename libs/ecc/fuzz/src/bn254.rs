use ark_bn254::{
    Bn254, Fq as ArkFq, Fq2 as ArkFq2, Fr as ArkFr, G1Affine, G1Projective, G2Affine, G2Projective,
};
use ark_ec::{AffineRepr, CurveGroup, PrimeGroup, pairing::Pairing};
use ark_ff::{BigInteger, Field, PrimeField, Zero};
use ecc_bn254::curve::{Affine, CurveField, Xyzz};
use ecc_bn254::msm::plan::{booth, max_magnitude, window_count};
use ecc_bn254::pairing::{G2Lines, miller_loop};
use ecc_bn254::{Fq, Fq2, Fr, Scalar};

use crate::common::{Counts, Names, comparator_self_test, hex, offset, outcome};

const VALUE_BYTES: usize = 32;
const VALUES: usize = 4;
pub const HEADER: usize = CONTROL + VALUES * VALUE_BYTES + VALUES;
const CONTROL: usize = 2;

const P: [u8; VALUE_BYTES] =
    hex(b"30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47");
const R: [u8; VALUE_BYTES] =
    hex(b"30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001");

pub const CHECKS: [&str; 25] = [
    "fq-decode",
    "fq-add",
    "fq-sub",
    "fq-neg",
    "fq-mul",
    "fq-square",
    "fq-invert",
    "fq-invert-vartime",
    "fr-decode",
    "fr-mul",
    "fr-invert",
    "fr-invert-vartime",
    "fq2-mul",
    "fq2-square",
    "fq2-invert",
    "g1-mul",
    "g1-add",
    "g2-mul",
    "g2-add",
    "g1-check",
    "g2-check",
    "pairing",
    "msm-booth",
    "scalar-runs",
    "coordinate-bound",
];
const FQ_DECODE: usize = 0;
const FR_DECODE: usize = 8;
const FQ2: usize = 12;
const G1_MUL: usize = 15;
const G1_CHECK: usize = 19;
const G2_CHECK: usize = 20;
const PAIRING: usize = 21;
const BOOTH: usize = 22;
const SCALAR_RUNS: usize = 23;
const COORDINATE_BOUND: usize = 24;

pub const CANARIES: [&str; 3] = [
    "fq-sub-swapped",
    "g1-mul-drops-top-bit",
    "g2-check-skips-subgroup",
];

pub const EXPECTED: [&str; 0] = [];

pub static NAMES: Names = Names {
    checks: &CHECKS,
    canaries: &CANARIES,
    expected: &EXPECTED,
};

struct Input {
    a: [u8; VALUE_BYTES],
    b: [u8; VALUE_BYTES],
    k: [u8; VALUE_BYTES],
    k2: [u8; VALUE_BYTES],
    position: u8,
    how: u8,
}

impl Input {
    fn read(data: &[u8]) -> Self {
        let mut header = [0u8; HEADER];
        let head = &data[..data.len().min(HEADER)];
        header[..head.len()].copy_from_slice(head);
        let (control, rest) = header.split_at(CONTROL);
        let (values, shapes) = rest.split_at(VALUES * VALUE_BYTES);
        let value = |index: usize| {
            let mut raw = [0u8; VALUE_BYTES];
            raw.copy_from_slice(&values[index * VALUE_BYTES..(index + 1) * VALUE_BYTES]);
            shaped(raw, shapes[index])
        };
        Self {
            a: value(0),
            b: value(1),
            k: value(2),
            k2: value(3),
            position: control[0],
            how: control[1],
        }
    }
}

fn shaped(raw: [u8; VALUE_BYTES], shape: u8) -> [u8; VALUE_BYTES] {
    let small = raw[VALUE_BYTES - 1];
    match shape % 6 {
        2 => offset(&P, small),
        3 => offset(&R, small),
        4 => {
            let mut out = [0u8; VALUE_BYTES];
            out[VALUE_BYTES - 1] = small;
            out
        }
        5 => {
            let mut out = [0xff; VALUE_BYTES];
            out[VALUE_BYTES - 1] = !small;
            out
        }
        _ => raw,
    }
}

fn limbs(be: &[u8; VALUE_BYTES]) -> [u64; 4] {
    let mut out = [0u64; 4];
    for (index, chunk) in be.rchunks(8).enumerate() {
        out[index] = u64::from_be_bytes(chunk.try_into().expect("eight octets"));
    }
    out
}

fn ours_fq(value: &Fq) -> Vec<u8> {
    value
        .to_integer()
        .iter()
        .flat_map(|limb| limb.to_le_bytes())
        .collect()
}

fn ours_fr(value: &Fr) -> Vec<u8> {
    value
        .to_integer()
        .iter()
        .flat_map(|limb| limb.to_le_bytes())
        .collect()
}

fn ours_fq2(value: &Fq2) -> Vec<u8> {
    value.coefficients().iter().flat_map(ours_fq).collect()
}

fn ark_bytes<F: PrimeField>(value: &F) -> Vec<u8> {
    value.into_bigint().to_bytes_le()
}

fn ark_fq2(value: &ArkFq2) -> Vec<u8> {
    [ark_bytes(&value.c0), ark_bytes(&value.c1)].concat()
}

fn ours_point<F: CurveField>(point: &Affine<F>) -> Vec<u8> {
    let mut out = Vec::new();
    point.write_stored(&mut out);
    out
}

fn fq_of(value: &ArkFq) -> Fq {
    Fq::from_integer(&value.into_bigint().0).expect("an arkworks element is canonical")
}

fn fq2_of(value: &ArkFq2) -> Fq2 {
    Fq2::new(fq_of(&value.c0), fq_of(&value.c1))
}

fn g1_of(point: &G1Affine) -> Affine<Fq> {
    point.xy().map_or_else(Affine::default, |(x, y)| Affine {
        x: fq_of(&x),
        y: fq_of(&y),
    })
}

fn g2_of(point: &G2Affine) -> Affine<Fq2> {
    point.xy().map_or_else(Affine::default, |(x, y)| Affine {
        x: fq2_of(&x),
        y: fq2_of(&y),
    })
}

fn scalar(value: &[u8; VALUE_BYTES]) -> (Scalar, ArkFr) {
    let reduced = ArkFr::from_be_bytes_mod_order(value);
    let ours = Scalar::from_limbs(reduced.into_bigint().0).expect("a reduced scalar");
    (ours, reduced)
}

fn fields(input: &Input, counts: &mut Counts) {
    let (a, b) = (limbs(&input.a), limbs(&input.b));
    let (oa, ob) = (Fq::from_integer(&a), Fq::from_integer(&b));
    let (ta, tb) = (
        ArkFq::from_bigint(ark_ff::BigInt(a)),
        ArkFq::from_bigint(ark_ff::BigInt(b)),
    );
    counts.evaluate(FQ_DECODE);
    counts.agree(
        FQ_DECODE,
        "ark-bn254",
        &[u8::from(oa.is_some()), u8::from(ob.is_some())],
        &[u8::from(ta.is_some()), u8::from(tb.is_some())],
    );
    if let (Some(oa), Some(ob), Some(ta), Some(tb)) = (oa, ob, ta, tb) {
        let results: [(Vec<u8>, Vec<u8>); 7] = [
            (ours_fq(&oa.add(&ob)), ark_bytes(&(ta + tb))),
            (ours_fq(&oa.sub(&ob)), ark_bytes(&(ta - tb))),
            (ours_fq(&oa.neg()), ark_bytes(&-ta)),
            (
                ours_fq(&oa.mul_lazy(&ob).canonical()),
                ark_bytes(&(ta * tb)),
            ),
            (ours_fq(&oa.square()), ark_bytes(&ta.square())),
            (
                outcome(oa.invert().map(|v| ours_fq(&v))),
                outcome(ta.inverse().map(|v| ark_bytes(&v))),
            ),
            (
                outcome(oa.invert_vartime().map(|v| ours_fq(&v))),
                outcome(ta.inverse().map(|v| ark_bytes(&v))),
            ),
        ];
        for (offset, (ours, theirs)) in results.iter().enumerate() {
            counts.evaluate(FQ_DECODE + 1 + offset);
            counts.agree(FQ_DECODE + 1 + offset, "ark-bn254", ours, theirs);
        }
        let (oa2, ob2) = (Fq2::new(oa, ob), Fq2::new(ob, oa));
        let (ta2, tb2) = (ArkFq2::new(ta, tb), ArkFq2::new(tb, ta));
        let results: [(Vec<u8>, Vec<u8>); 3] = [
            (ours_fq2(&oa2.mul(&ob2)), ark_fq2(&(ta2 * tb2))),
            (
                ours_fq2(&oa2.square_lazy().canonical()),
                ark_fq2(&ta2.square()),
            ),
            (
                outcome(oa2.invert().map(|v| ours_fq2(&v))),
                outcome(ta2.inverse().map(|v| ark_fq2(&v))),
            ),
        ];
        for (offset, (ours, theirs)) in results.iter().enumerate() {
            counts.evaluate(FQ2 + offset);
            counts.agree(FQ2 + offset, "ark-bn254", ours, theirs);
        }
    }
    let (ra, rb) = (Fr::from_integer(&a), Fr::from_integer(&b));
    let (sa, sb) = (
        ArkFr::from_bigint(ark_ff::BigInt(a)),
        ArkFr::from_bigint(ark_ff::BigInt(b)),
    );
    counts.evaluate(FR_DECODE);
    counts.agree(
        FR_DECODE,
        "ark-bn254",
        &[u8::from(ra.is_some()), u8::from(rb.is_some())],
        &[u8::from(sa.is_some()), u8::from(sb.is_some())],
    );
    if let (Some(ra), Some(rb), Some(sa), Some(sb)) = (ra, rb, sa, sb) {
        let results: [(Vec<u8>, Vec<u8>); 3] = [
            (ours_fr(&ra.mul(&rb)), ark_bytes(&(sa * sb))),
            (
                outcome(ra.invert().map(|v| ours_fr(&v))),
                outcome(sa.inverse().map(|v| ark_bytes(&v))),
            ),
            (
                outcome(ra.invert_vartime().map(|v| ours_fr(&v))),
                outcome(sa.inverse().map(|v| ark_bytes(&v))),
            ),
        ];
        for (offset, (ours, theirs)) in results.iter().enumerate() {
            counts.evaluate(FR_DECODE + 1 + offset);
            counts.agree(FR_DECODE + 1 + offset, "ark-bn254", ours, theirs);
        }
    }
}

fn group(input: &Input, counts: &mut Counts) {
    let (k, tk) = scalar(&input.k);
    let (_, tk2) = scalar(&input.k2);
    let p1 = (G1Projective::generator() * tk2).into_affine();
    let q1 = (G1Projective::generator() * tk).into_affine();
    let p2 = (G2Projective::generator() * tk2).into_affine();
    let ours_p1 = Xyzz::from(g1_of(&p1));
    let ours_p2 = Xyzz::from(g2_of(&p2));
    let results: [(Vec<u8>, Vec<u8>); 4] = [
        (
            ours_point(&ours_p1.times_vartime(&k).to_affine()),
            ours_point(&g1_of(&(p1 * tk).into_affine())),
        ),
        (
            ours_point(
                &ours_p1
                    .add(&Xyzz::from(g1_of(&q1)))
                    .double()
                    .to_affine_vartime(),
            ),
            ours_point(&g1_of(&((p1 + q1).into_affine() + (p1 + q1)).into_affine())),
        ),
        (
            ours_point(&ours_p2.times_vartime(&k).to_affine()),
            ours_point(&g2_of(&(p2 * tk).into_affine())),
        ),
        (
            ours_point(
                &ours_p2
                    .add(&ours_p2)
                    .add(&Xyzz::IDENTITY)
                    .to_affine_vartime(),
            ),
            ours_point(&g2_of(&(p2 + p2).into_affine())),
        ),
    ];
    for (offset, (ours, theirs)) in results.iter().enumerate() {
        counts.evaluate(G1_MUL + offset);
        counts.agree(G1_MUL + offset, "ark-bn254", ours, theirs);
    }
}

fn checks(input: &Input, counts: &mut Counts) {
    let (_, tk2) = scalar(&input.k2);
    let p1 = (G1Projective::generator() * tk2).into_affine();
    let mut stored = ours_point(&g1_of(&p1));
    corrupt_stored(&mut stored, input.position, input.how);
    let ours = Affine::<Fq>::from_stored(&stored);
    counts.evaluate(G1_CHECK);
    counts.agree(
        G1_CHECK,
        "ark-bn254",
        &[u8::from(ours.check().is_ok())],
        &[u8::from(ark_g1_accepts(&stored))],
    );
    let p2 = (G2Projective::generator() * tk2).into_affine();
    let mut stored = ours_point(&g2_of(&p2));
    corrupt_stored(&mut stored, input.position, input.how);
    let ours = Affine::<Fq2>::from_stored(&stored);
    counts.evaluate(G2_CHECK);
    counts.agree(
        G2_CHECK,
        "ark-bn254",
        &[u8::from(ours.check().is_ok())],
        &[u8::from(ark_g2_accepts(&stored).0)],
    );
}

fn corrupt_stored(stored: &mut [u8], position: u8, how: u8) {
    if how.is_multiple_of(4) {
        return;
    }
    let index = usize::from(position) % stored.len();
    stored[index] ^= how | 1;
}

fn montgomery(bytes: &[u8]) -> Option<ArkFq> {
    let mut words = [0u64; 4];
    for (word, chunk) in words.iter_mut().zip(bytes.chunks(8)) {
        *word = u64::from_le_bytes(chunk.try_into().expect("eight octets"));
    }
    let value = ark_ff::BigInt(words);
    (value < ArkFq::MODULUS).then(|| ArkFq::new_unchecked(value))
}

fn bound(input: &Input, counts: &mut Counts) {
    let stored: Vec<u8> = [input.a, input.b, input.k, input.k2]
        .iter()
        .flat_map(|value| value.iter().rev().copied())
        .collect();
    let g1 = &stored[..Affine::<Fq>::WIDTH];
    let below = |words: &[u8]| {
        words
            .chunks(VALUE_BYTES)
            .all(|word| montgomery(word).is_some())
    };
    counts.evaluate(COORDINATE_BOUND);
    counts.agree(
        COORDINATE_BOUND,
        "ark-bn254",
        &[
            u8::from(Affine::<Fq>::from_stored(g1).is_canonical()),
            u8::from(Affine::<Fq2>::from_stored(&stored).is_canonical()),
        ],
        &[u8::from(below(g1)), u8::from(below(&stored))],
    );
}

fn ark_g1_accepts(stored: &[u8]) -> bool {
    let (Some(x), Some(y)) = (montgomery(&stored[..32]), montgomery(&stored[32..64])) else {
        return false;
    };
    if x.is_zero() && y.is_zero() {
        return true;
    }
    G1Affine::new_unchecked(x, y).is_on_curve()
}

fn ark_g2_accepts(stored: &[u8]) -> (bool, bool) {
    let coordinates: Vec<Option<ArkFq>> = stored.chunks(32).map(montgomery).collect();
    let [Some(x0), Some(x1), Some(y0), Some(y1)] = coordinates[..] else {
        return (false, false);
    };
    let (x, y) = (ArkFq2::new(x0, x1), ArkFq2::new(y0, y1));
    if x.is_zero() && y.is_zero() {
        return (true, true);
    }
    let point = G2Affine::new_unchecked(x, y);
    let on_curve = point.is_on_curve();
    (
        on_curve && point.is_in_correct_subgroup_assuming_on_curve(),
        on_curve,
    )
}

fn ark_fq12(value: &ark_bn254::Fq12) -> Vec<u8> {
    [value.c0, value.c1]
        .iter()
        .flat_map(|half| [half.c0, half.c1, half.c2])
        .flat_map(|coefficient| ark_fq2(&coefficient))
        .collect()
}

fn pairing(input: &Input, counts: &mut Counts) {
    let (_, tk) = scalar(&input.k);
    let (_, tk2) = scalar(&input.k2);
    let p = (G1Projective::generator() * tk).into_affine();
    let q = (G2Projective::generator() * tk2).into_affine();
    let lines = G2Lines::from(&g2_of(&q));
    let ours = miller_loop(&[(g1_of(&p), &lines)])
        .final_exponentiation()
        .map(|value| {
            value
                .coefficients()
                .iter()
                .flatten()
                .flat_map(ours_fq2)
                .collect::<Vec<u8>>()
        });
    let theirs = Bn254::pairing(p, q).0;
    counts.evaluate(PAIRING);
    counts.agree(
        PAIRING,
        "ark-bn254",
        &outcome(ours),
        &outcome(Some(ark_fq12(&theirs))),
    );
}

fn digits(input: &Input, counts: &mut Counts) {
    let (_, k) = scalar(&input.k);
    let bits = k.into_bigint().to_bits_le();
    let width = 2 + u32::from(input.position) % 15;
    let mut sum = ArkFr::zero();
    let mut within = true;
    for window in 0..window_count(ArkFr::MODULUS_BIT_SIZE, width) {
        let first = window * width;
        let window_bits = (0..=width).fold(0u64, |word, offset| {
            let index = (first + offset).checked_sub(1).map(|index| index as usize);
            let bit = index.and_then(|index| bits.get(index)).copied();
            word | (u64::from(bit.unwrap_or(false)) << offset)
        });
        let digit = booth(window_bits, width);
        within &= usize::try_from(digit.unsigned_abs()).expect("a digit fits usize")
            <= max_magnitude(ArkFr::MODULUS_BIT_SIZE, width, window);
        let term = ArkFr::from(digit.unsigned_abs()) * ArkFr::from(2u64).pow([u64::from(first)]);
        sum += if digit < 0 { -term } else { term };
    }
    counts.evaluate(BOOTH);
    counts.agree(BOOTH, "ark-bn254", &[u8::from(within)], &[1]);
    counts.agree(BOOTH, "ark-bn254", &ark_bytes(&sum), &ark_bytes(&k));
}

fn runs(input: &Input, counts: &mut Counts) {
    let values = [input.a, input.b, input.k, input.k2];
    let run = &values[..=usize::from(input.a[0]) % VALUES];
    let encodings: Vec<[u8; VALUE_BYTES]> = run
        .iter()
        .map(|value| {
            let mut encoding = *value;
            encoding.reverse();
            encoding
        })
        .collect();
    let integers: Vec<[u64; 4]> = run.iter().map(limbs).collect();
    let bytes = |scalars: &[Scalar]| -> Vec<u8> {
        scalars
            .iter()
            .flat_map(|scalar| scalar.to_le_bytes())
            .collect()
    };
    let theirs = outcome(
        integers
            .iter()
            .map(|integer| ArkFr::from_bigint(ark_ff::BigInt(*integer)).map(|v| ark_bytes(&v)))
            .collect::<Option<Vec<Vec<u8>>>>()
            .map(|values| values.concat()),
    );
    let decoded = [
        Scalar::from_le_encodings(&encodings).map(|scalars| bytes(&scalars)),
        Scalar::from_le_encoding_iter(encodings.iter().copied().filter(|_| true))
            .map(|scalars| bytes(&scalars)),
        Scalar::from_limb_run(integers.iter().copied()).map(|scalars| bytes(&scalars)),
    ];
    counts.evaluate(SCALAR_RUNS);
    for ours in decoded {
        counts.agree(SCALAR_RUNS, "ark-bn254", &outcome(ours), &theirs);
    }
}

fn canaries(input: &Input, counts: &mut Counts) {
    let (a, b) = (limbs(&input.a), limbs(&input.b));
    if let (Some(oa), Some(ob), Some(ta), Some(tb)) = (
        Fq::from_integer(&a),
        Fq::from_integer(&b),
        ArkFq::from_bigint(ark_ff::BigInt(a)),
        ArkFq::from_bigint(ark_ff::BigInt(b)),
    ) {
        counts.canary(0, ta != tb, &ours_fq(&ob.sub(&oa)), &ark_bytes(&(ta - tb)));
    }
    let (k, tk) = scalar(&input.k);
    let top = tk.into_bigint().num_bits().saturating_sub(1);
    let mut dropped = *k.limbs();
    dropped[usize::try_from(top / 64).expect("a limb index")] &= !(1u64 << (top % 64));
    let planted = Scalar::from_limbs(dropped).expect("below r with a bit cleared");
    let base = G1Affine::generator();
    counts.canary(
        1,
        !tk.is_zero(),
        &ours_point(&Xyzz::from(g1_of(&base)).times_vartime(&planted).to_affine()),
        &ours_point(&g1_of(&(base * tk).into_affine())),
    );
    let x = ArkFq2::new(
        ArkFq::from_be_bytes_mod_order(&input.a),
        ArkFq::from_be_bytes_mod_order(&input.b),
    );
    if let Some(point) = G2Affine::get_point_from_x_unchecked(x, false) {
        let ours = g2_of(&point);
        let planted = ours.y.square() == ours.x.square().mul(&ours.x).add(&<Fq2 as CurveField>::B);
        let accepts = point.is_in_correct_subgroup_assuming_on_curve();
        counts.canary(2, !accepts, &[u8::from(planted)], &[u8::from(accepts)]);
    }
}

pub fn check(data: &[u8], counts: &mut Counts) {
    let input = Input::read(data);
    comparator_self_test(&input.a);
    counts.inputs += 1;
    fields(&input, counts);
    group(&input, counts);
    checks(&input, counts);
    pairing(&input, counts);
    digits(&input, counts);
    runs(&input, counts);
    bound(&input, counts);
    canaries(&input, counts);
}
