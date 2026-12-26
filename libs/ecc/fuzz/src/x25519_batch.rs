use curve25519_dalek::EdwardsPoint;
use curve25519_dalek::constants::EIGHT_TORSION;
use x25519::{LengthMismatch, x25519_batch, x25519_batch_array, x25519_batch_in_place};

use crate::common::{Counts, Names, comparator_self_test, hex, offset};

type Bytes = [u8; 32];

pub const SCALAR_BYTES: usize = 32;
pub const POINT_BYTES: usize = 33;
pub const POINTS_MAX: usize = 40;

const ARRAY: usize = 5;
const CHUNK: usize = 32;
const LANES: usize = 4;

const P_BE: Bytes = hex(b"7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed");

pub const CHECKS: [&str; 4] = [
    "batch",
    "batch-in-place",
    "batch-array",
    "batch-length-mismatch",
];
const BATCH: usize = 0;
const BATCH_IN_PLACE: usize = 1;
const BATCH_ARRAY: usize = 2;
const LENGTH_MISMATCH: usize = 3;

pub const CANARIES: [&str; 3] = [
    "batch-points-rotated",
    "batch-tail-skipped",
    "batch-low-order-zeroes-chunk",
];
const POINTS_ROTATED: usize = 0;
const TAIL_SKIPPED: usize = 1;
const LOW_ORDER_ZEROES_CHUNK: usize = 2;

pub static NAMES: Names = Names {
    checks: &CHECKS,
    canaries: &CANARIES,
    expected: &[],
};

pub fn check(data: &[u8], counts: &mut Counts) {
    let (scalar, points) = read(data);
    comparator_self_test(&scalar);
    counts.inputs += 1;
    let theirs: Vec<Bytes> = points
        .iter()
        .map(|point| x25519_dalek::x25519(scalar, *point))
        .collect();
    batches(&scalar, &points, &theirs, counts);
    canaries(&points, &theirs, counts);
}

fn read(data: &[u8]) -> (Bytes, Vec<Bytes>) {
    let mut scalar = [0u8; SCALAR_BYTES];
    let (head, rest) = data.split_at(data.len().min(SCALAR_BYTES));
    scalar[..head.len()].copy_from_slice(head);
    let points = rest
        .as_chunks::<POINT_BYTES>()
        .0
        .iter()
        .take(POINTS_MAX)
        .map(|record| {
            let mut raw = [0u8; 32];
            raw.copy_from_slice(&record[..32]);
            shaped(raw, record[32])
        })
        .collect();
    (scalar, points)
}

fn shaped(raw: Bytes, form: u8) -> Bytes {
    match form % 8 {
        5 => low_order(raw[0]).to_montgomery().to_bytes(),
        6 => {
            let mut out = offset(&P_BE, raw[0]);
            out.reverse();
            out
        }
        _ => raw,
    }
}

fn low_order(pick: u8) -> EdwardsPoint {
    EIGHT_TORSION[usize::from(pick) % EIGHT_TORSION.len()]
}

fn batches(scalar: &Bytes, points: &[Bytes], theirs: &[Bytes], counts: &mut Counts) {
    counts.evaluate(BATCH);
    let mut out = vec![[0xa5; 32]; points.len()];
    x25519_batch(scalar, points, &mut out).expect("as many outputs as points");
    counts.agree(
        BATCH,
        "x25519-dalek",
        out.as_flattened(),
        theirs.as_flattened(),
    );
    counts.evaluate(BATCH_IN_PLACE);
    let mut in_place = points.to_vec();
    x25519_batch_in_place(scalar, &mut in_place);
    counts.agree(
        BATCH_IN_PLACE,
        "x25519-dalek",
        in_place.as_flattened(),
        theirs.as_flattened(),
    );
    if let Some(array) = points.first_chunk::<ARRAY>() {
        counts.evaluate(BATCH_ARRAY);
        counts.agree(
            BATCH_ARRAY,
            "x25519-dalek",
            x25519_batch_array(scalar, array).as_flattened(),
            theirs[..ARRAY].as_flattened(),
        );
    }
    counts.evaluate(LENGTH_MISMATCH);
    let untouched = vec![[0xa5; 32]; points.len() + 1];
    let mut out = untouched.clone();
    assert_eq!(
        x25519_batch(scalar, points, &mut out),
        Err(LengthMismatch {
            points: points.len(),
            outputs: points.len() + 1,
        }),
        "the batch reports both lengths"
    );
    counts.agree(
        LENGTH_MISMATCH,
        "the untouched outputs",
        out.as_flattened(),
        untouched.as_flattened(),
    );
}

fn canaries(points: &[Bytes], theirs: &[Bytes], counts: &mut Counts) {
    let mut rotated = theirs.to_vec();
    if !rotated.is_empty() {
        rotated.rotate_right(1);
    }
    let mut neighbours = theirs.windows(2);
    counts.canary(
        POINTS_ROTATED,
        neighbours.any(|pair| pair[0] != pair[1]),
        rotated.as_flattened(),
        theirs.as_flattened(),
    );
    let grouped = points.len() - points.len() % LANES;
    let mut skipped = theirs.to_vec();
    skipped[grouped..].copy_from_slice(&points[grouped..]);
    counts.canary(
        TAIL_SKIPPED,
        points[grouped..] != theirs[grouped..],
        skipped.as_flattened(),
        theirs.as_flattened(),
    );
    let mut zeroed = theirs.to_vec();
    let mut armed = false;
    for chunk in zeroed.chunks_mut(CHUNK) {
        if chunk.contains(&[0; 32]) {
            armed |= chunk.iter().any(|out| *out != [0; 32]);
            chunk.fill([0; 32]);
        }
    }
    counts.canary(
        LOW_ORDER_ZEROES_CHUNK,
        armed,
        zeroed.as_flattened(),
        theirs.as_flattened(),
    );
}
