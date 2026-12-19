mod canaries;
mod checks;
mod input;

pub use input::{HEADER, Input, MESSAGE_MAX};

use crate::common::{Counts, Names, comparator_self_test};

pub const CHECKS: [&str; 26] = [
    "field-encode",
    "field-add",
    "field-sub",
    "field-neg",
    "field-mul",
    "field-square",
    "field-invert",
    "scalar-canonical",
    "scalar-wide",
    "scalar-reduce",
    "scalar-arithmetic",
    "x25519",
    "x25519-base",
    "decompress",
    "decompress-strict",
    "small-order",
    "mul",
    "mul-base",
    "add",
    "to-montgomery",
    "public-key",
    "sign",
    "verify-strict",
    "verify",
    "verify-agree",
    "verify-strict-secret",
];

pub const CANARIES: [&str; 7] = [
    "field-sub-swapped",
    "scalar-accepts-unreduced",
    "decompress-sign-flipped",
    "strict-accepts-noncanonical",
    "mul-base-unclamped",
    "strict-accepts-cofactored",
    "cofactored-rejects-torsion",
];

pub const EXPECTED: [&str; 0] = [];

pub static NAMES: Names = Names {
    checks: &CHECKS,
    canaries: &CANARIES,
    expected: &EXPECTED,
};

pub fn check(data: &[u8], counts: &mut Counts) {
    let input = Input::read(data);
    comparator_self_test(&input.a);
    counts.inputs += 1;
    checks::fields(&input, counts);
    checks::scalars(&input, counts);
    checks::exchange(&input, counts);
    checks::points(&input, counts);
    checks::signatures(&input, counts);
    canaries::run(&input, counts);
}
