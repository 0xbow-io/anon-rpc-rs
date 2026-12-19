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
#[cfg(feature = "oracle")]
mod oracle;
#[cfg(not(feature = "oracle"))]
#[path = "first_party.rs"]
mod oracle;

pub use input::{HEADER, Input};

pub const CHECKS: [&str; 10] = [
    "mlkem1024-keygen",
    "mlkem1024-encaps",
    "mlkem1024-decaps",
    "mlkem1024-reload",
    "mlkem1024-key-check",
    "hybrid-keygen",
    "hybrid-key-check",
    "hybrid-encaps",
    "hybrid-decaps",
    "hybrid-decaps-batch",
];

pub(crate) const MLKEM_KEYGEN: usize = 0;
pub(crate) const MLKEM_ENCAPS: usize = 1;
pub(crate) const MLKEM_DECAPS: usize = 2;
pub(crate) const MLKEM_RELOAD: usize = 3;
pub(crate) const MLKEM_KEY_CHECK: usize = 4;
pub(crate) const HYBRID_KEYGEN: usize = 5;
pub(crate) const HYBRID_KEY_CHECK: usize = 6;
pub(crate) const HYBRID_ENCAPS: usize = 7;
pub(crate) const HYBRID_DECAPS: usize = 8;
pub(crate) const HYBRID_DECAPS_BATCH: usize = 9;

pub const CANARIES: [&str; 6] = [
    "implicit-rejection-skipped",
    "modulus-check-skipped",
    "combiner-drops-label",
    "shared-secret-is-y",
    "element-check-skipped",
    "random-scalar-reduces",
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counts {
    pub evaluated: [u64; CHECKS.len()],
    pub armed: [u64; CANARIES.len()],
    pub fired: [u64; CANARIES.len()],
    pub modulus_refusals: u64,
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
            modulus_refusals: 0,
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

    pub(crate) fn canary(&mut self, index: usize, armed: bool, planted: &[u8], oracle: &[u8]) {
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

pub(crate) fn same(ours: &[u8], theirs: &[u8]) -> bool {
    ours == theirs
}

pub(crate) fn outcome<T: AsRef<[u8]>>(result: Option<T>) -> Vec<u8> {
    result.map_or_else(Vec::new, |bytes| [&[1u8][..], bytes.as_ref()].concat())
}

pub(crate) fn agree(counts: &mut Counts, check: usize, oracle: &str, ours: &[u8], theirs: &[u8]) {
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
    comparator_self_test(&input.seed);
    counts.inputs += 1;
    checks::mlkem1024(input, counts);
    checks::hybrid(input, counts);
    canaries::run(input, counts);
}
