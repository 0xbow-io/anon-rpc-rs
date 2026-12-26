use crate::input::Input;

pub const CHECKS: [&str; 29] = [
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
    "secret-key",
    "public-key",
    "sec1-decode",
    "sec1-encode",
    "public-key-decode",
    "public-key-coordinates",
    "ecdh",
    "check-order",
    "exp-generator",
    "exp",
    "element-to-shared-secret",
    "random-scalar",
    "exp-batch",
];

pub const FIELD_DECODE: usize = 0;
pub const FIELD_ADD: usize = 1;
pub const SCALAR_OFFSET: usize = 8;
pub const SECRET_KEY: usize = 16;
pub const PUBLIC_KEY: usize = 17;
pub const SEC1_DECODE: usize = 18;
pub const SEC1_ENCODE: usize = 19;
pub const PUBLIC_KEY_DECODE: usize = 20;
pub const PUBLIC_KEY_COORDINATES: usize = 21;
pub const ECDH: usize = 22;
pub const CHECK_ORDER: usize = 23;
pub const EXP_GENERATOR: usize = 24;
pub const EXP: usize = 25;
pub const ELEMENT_TO_SHARED_SECRET: usize = 26;
pub const RANDOM_SCALAR: usize = 27;
pub const EXP_BATCH: usize = 28;

const fn names(index: usize, name: &str) -> bool {
    let (a, b) = (CHECKS[index].as_bytes(), name.as_bytes());
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

const _: () = assert!(
    names(FIELD_DECODE, "field-decode")
        && names(FIELD_ADD, "field-add")
        && names(FIELD_ADD + 6, "field-invert")
        && names(FIELD_DECODE + SCALAR_OFFSET, "scalar-decode")
        && names(FIELD_ADD + SCALAR_OFFSET, "scalar-add")
        && names(FIELD_ADD + SCALAR_OFFSET + 6, "scalar-invert")
        && names(SECRET_KEY, "secret-key")
        && names(PUBLIC_KEY, "public-key")
        && names(SEC1_DECODE, "sec1-decode")
        && names(SEC1_ENCODE, "sec1-encode")
        && names(PUBLIC_KEY_DECODE, "public-key-decode")
        && names(PUBLIC_KEY_COORDINATES, "public-key-coordinates")
        && names(ECDH, "ecdh")
        && names(CHECK_ORDER, "check-order")
        && names(EXP_GENERATOR, "exp-generator")
        && names(EXP, "exp")
        && names(ELEMENT_TO_SHARED_SECRET, "element-to-shared-secret")
        && names(RANDOM_SCALAR, "random-scalar")
        && names(EXP_BATCH, "exp-batch"),
    "each check's index names it in CHECKS"
);

pub const CANARIES: [&str; 7] = [
    "field-sub-swapped",
    "scalar-decode-unreduced",
    "compressed-parity-flipped",
    "exp-drops-top-window",
    "ecdh-outputs-y",
    "accepts-off-curve",
    "random-scalar-last-window",
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counts {
    pub evaluated: [u64; CHECKS.len()],
    pub armed: [u64; CANARIES.len()],
    pub fired: [u64; CANARIES.len()],
    pub compact_refusals: u64,
    pub inputs: u64,
    pub digest: u64,
}

const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

impl Default for Counts {
    fn default() -> Self {
        Self {
            evaluated: [0; CHECKS.len()],
            armed: [0; CANARIES.len()],
            fired: [0; CANARIES.len()],
            compact_refusals: 0,
            inputs: 0,
            digest: FNV_OFFSET,
        }
    }
}

impl Counts {
    pub fn evaluate(&mut self, check: usize) {
        self.evaluated[check] += 1;
    }

    pub fn absorb(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.digest = (self.digest ^ u64::from(byte)).wrapping_mul(FNV_PRIME);
        }
    }

    pub fn canary(&mut self, index: usize, armed: bool, planted: &[u8], oracle: &[u8]) {
        if !armed {
            return;
        }
        self.armed[index] += 1;
        if !same(planted, oracle) {
            self.fired[index] += 1;
        }
        assert_eq!(
            self.armed[index], self.fired[index],
            "canary {} was armed and the comparison passed its bug",
            CANARIES[index]
        );
    }
}

pub fn same(ours: &[u8], theirs: &[u8]) -> bool {
    ours == theirs
}

pub fn outcome<T: AsRef<[u8]>>(result: Option<T>) -> Vec<u8> {
    result.map_or_else(Vec::new, |bytes| [&[1u8][..], bytes.as_ref()].concat())
}

pub fn agree(counts: &mut Counts, check: usize, oracle: &str, ours: &[u8], theirs: &[u8]) {
    assert!(
        same(ours, theirs),
        "{} differs from {oracle}: ours {ours:02x?}, theirs {theirs:02x?}",
        CHECKS[check]
    );
    counts.absorb(ours);
}

fn comparator_self_test(sample: &[u8]) {
    let mut flipped = sample.to_vec();
    flipped.push(0);
    flipped[0] ^= 1;
    assert!(
        same(&flipped, &flipped.clone()),
        "the comparator accepts equal bytes"
    );
    let mut other = flipped.clone();
    other[0] ^= 1;
    assert!(
        !same(&flipped, &other),
        "the comparator refuses bytes one bit apart"
    );
    assert!(
        !same(&flipped, &flipped[1..]),
        "the comparator refuses a shorter output"
    );
    assert!(
        !same(&outcome(None::<&[u8]>), &outcome(Some(&[]))),
        "a refusal differs from an empty output"
    );
}

pub fn check(input: &Input, counts: &mut Counts) {
    comparator_self_test(&input.a);
    counts.inputs += 1;
    crate::checks::fields(input, counts);
    crate::checks::keys(input, counts);
    crate::checks::encodings(input, counts);
    crate::checks::ecdh(input, counts);
    crate::checks::hybrid(input, counts);
    crate::canaries::run(input, counts);
}
