use crate::input::Input;

pub const CHECKS: [&str; 18] = [
    "eq",
    "order",
    "select",
    "choice-algebra",
    "zero-test",
    "slice-eq",
    "array",
    "wipe-values",
    "wipe-vec-string",
    "wipe-slices",
    "secret",
    "hex-decode",
    "hex-padded",
    "hex-encode",
    "b64-decode",
    "b64-encode",
    "b64-padding-optional",
    "b64-vartime",
];

pub const EQ: usize = 0;
pub const ORDER: usize = 1;
pub const SELECT: usize = 2;
pub const CHOICE_ALGEBRA: usize = 3;
pub const ZERO_TEST: usize = 4;
pub const SLICE_EQ: usize = 5;
pub const ARRAY: usize = 6;
pub const WIPE_VALUES: usize = 7;
pub const WIPE_VEC_STRING: usize = 8;
pub const WIPE_SLICES: usize = 9;
pub const SECRET: usize = 10;
pub const HEX_DECODE: usize = 11;
pub const HEX_PADDED: usize = 12;
pub const HEX_ENCODE: usize = 13;
pub const B64_DECODE: usize = 14;
pub const B64_ENCODE: usize = 15;
pub const B64_PADDING_OPTIONAL: usize = 16;
pub const B64_VARTIME: usize = 17;

const _: () = assert!(
    CHECKS.len() == B64_VARTIME + 1,
    "each check has an index above"
);

pub const CANARIES: [&str; 9] = [
    "select-inverted",
    "eq-low-octet-only",
    "lt-signed",
    "slice-eq-common-prefix",
    "wipe-skips-last",
    "hex-lower-accepts-upper",
    "b64-padding-optional",
    "b64-optional-always-padded",
    "b64-vartime-wrong-table",
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counts {
    pub evaluated: [u64; CHECKS.len()],
    pub armed: [u64; CANARIES.len()],
    pub fired: [u64; CANARIES.len()],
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
            inputs: 0,
            digest: FNV_OFFSET,
        }
    }
}

impl Counts {
    pub fn absorb(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.digest = (self.digest ^ u64::from(b)).wrapping_mul(FNV_PRIME);
        }
    }

    pub fn evaluated(&mut self, check: usize) {
        self.evaluated[check] += 1;
    }

    pub fn canary(&mut self, canary: usize, armed: bool, planted: &[u8], right: &[u8]) {
        if !armed {
            return;
        }
        self.armed[canary] += 1;
        let fired = !same(planted, right);
        assert!(
            fired,
            "canary {} was armed and the comparator accepted its planted output",
            CANARIES[canary]
        );
        self.fired[canary] += 1;
    }
}

pub fn same(ours: &[u8], theirs: &[u8]) -> bool {
    ours == theirs
}

pub fn agree(counts: &mut Counts, check: usize, oracle: &str, ours: &[u8], theirs: &[u8]) {
    equal(check, oracle, ours, theirs);
    counts.absorb(ours);
}

pub fn equal(check: usize, oracle: &str, ours: &[u8], theirs: &[u8]) {
    assert!(
        same(ours, theirs),
        "{} differs from {oracle}: ours {ours:02x?}, theirs {theirs:02x?}",
        CHECKS[check]
    );
}

fn comparator_self_test(sample: &[u8]) {
    let mut sample = sample.to_vec();
    sample.push(0);
    assert!(
        same(&sample, &sample.clone()),
        "the comparator accepts equal bytes"
    );
    let mut other = sample.clone();
    other[0] ^= 1;
    assert!(
        !same(&sample, &other),
        "the comparator refuses bytes one bit apart"
    );
    assert!(
        !same(&sample, &sample[1..]),
        "the comparator refuses a shorter output"
    );
}

pub fn check(input: &Input, counts: &mut Counts) {
    comparator_self_test(&input.first);
    counts.inputs += 1;
    crate::checks::run(input, counts);
    crate::hex::run(input, counts);
    crate::base64::run(input, counts);
    crate::canaries::run(input, counts);
}
