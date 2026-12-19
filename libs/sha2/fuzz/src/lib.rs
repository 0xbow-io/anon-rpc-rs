#[cfg(feature = "oracle")]
macro_rules! oracle_or {
    ($oracle:expr, $ours:expr $(,)?) => {
        $oracle
    };
}

#[cfg(not(feature = "oracle"))]
macro_rules! oracle_or {
    ($oracle:expr, $ours:expr $(,)?) => {
        $ours
    };
}

mod canaries;
mod checks;
mod input;
mod oracle;

pub use input::{Input, OUT_MAX, OkmLen};

pub const CHECKS: [&str; 17] = [
    "sha256-compress",
    "sha512-compress",
    "sha224",
    "sha256",
    "sha384",
    "sha512",
    "sha512-224",
    "sha512-256",
    "resume",
    "hmac",
    "hmac-truncated",
    "hkdf-extract",
    "hkdf-expand",
    "hkdf-from-prk",
    "mgf1",
    "pbkdf2",
    "scrypt",
];

pub const CANARIES: [&str; 9] = [
    "sha224-as-truncated-sha256",
    "sha384-as-truncated-sha512",
    "update-drops-a-byte",
    "hmac-pads-swapped",
    "hmac-long-key-unhashed",
    "hkdf-counter-from-zero",
    "mgf1-counter-little-endian",
    "tag-from-the-right",
    "pbkdf2-last-u-only",
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counts {
    pub evaluated: [u64; CHECKS.len()],
    pub armed: [u64; CANARIES.len()],
    pub fired: [u64; CANARIES.len()],
    pub short_prk_refusals: u64,
    pub bound_refusals: u64,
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
            short_prk_refusals: 0,
            bound_refusals: 0,
            inputs: 0,
            digest: FNV_OFFSET,
        }
    }
}

impl Counts {
    pub(crate) fn evaluate(&mut self, check: usize) {
        self.evaluated[check] += 1;
    }

    pub(crate) fn absorb(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.digest = (self.digest ^ u64::from(byte)).wrapping_mul(FNV_PRIME);
        }
    }
}

pub(crate) fn same(ours: &[u8], theirs: &[u8]) -> bool {
    ours == theirs
}

pub(crate) fn agree(check: usize, oracle: &str, ours: &[u8], theirs: &[u8]) {
    assert!(
        same(ours, theirs),
        "{} differs from {oracle}: ours {ours:02x?}, theirs {theirs:02x?}",
        CHECKS[check]
    );
}

pub(crate) fn outcome(answer: Option<&[u8]>) -> Vec<u8> {
    match answer {
        None => vec![0],
        Some(bytes) => [&[1][..], bytes].concat(),
    }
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
        !same(&outcome(None), &outcome(Some(&[]))),
        "the comparator tells a refusal from an empty output"
    );
}

pub fn check(input: &Input<'_>, counts: &mut Counts) {
    comparator_self_test(input.message);
    counts.inputs += 1;
    checks::compressions(input, counts);
    checks::all_hashes(input, counts);
    checks::scrypts(input, counts);
    canaries::run(input, counts);
}
