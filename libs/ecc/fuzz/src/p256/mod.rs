mod canaries;
mod checks;
mod input;

pub use input::{HEADER, Input, RAW_MAX};

use crate::common::{Counts, Names, comparator_self_test};

pub const CHECKS: [&str; 32] = [
    "field-decode",
    "field-add",
    "field-sub",
    "field-neg",
    "field-double",
    "field-mul",
    "field-square",
    "field-invert",
    "scalar-decode",
    "scalar-add",
    "scalar-sub",
    "scalar-neg",
    "scalar-double",
    "scalar-mul",
    "scalar-square",
    "scalar-invert",
    "scalar-reduce",
    "secret-key",
    "public-key",
    "sec1-decode",
    "sec1-encode",
    "mul",
    "mul-base",
    "add",
    "ecdh",
    "sign",
    "verify",
    "der-decode",
    "der-encode",
    "hybrid-exp",
    "random-scalar",
    "verify-vartime",
];

pub const CANARIES: [&str; 7] = [
    "field-sub-swapped",
    "scalar-decode-unreduced",
    "compressed-parity-flipped",
    "sign-negates-s",
    "ecdh-returns-y",
    "random-scalar-takes-last",
    "accepts-off-curve",
];

pub const EXPECTED: [&str; 2] = ["compact-05", "digest-at-or-above-n"];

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
    checks::keys(&input, counts);
    checks::encodings(&input, counts);
    checks::group(&input, counts);
    checks::signatures(&input, counts);
    checks::der(&input, counts);
    checks::nominal_group(&input, counts);
    canaries::run(&input, counts);
}
