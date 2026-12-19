pub mod incumbent;

mod canaries;
mod checks;
mod input;
mod spec;

pub use input::Input;

pub const CHECKS: [&str; 14] = [
    "keccak-f1600",
    "keccak-p1600",
    "keccak-f1600-x2",
    "keccak-f1600-x4",
    "sha3",
    "keccak256",
    "shake",
    "shake-blocks",
    "cshake",
    "kmac",
    "kmacxof",
    "sponge-x2",
    "sponge-x4",
    "sponge-generic",
];

pub const CANARIES: [&str; 6] = [
    "keccak256-sha3-domain",
    "update-drops-a-byte",
    "kmac-as-kmacxof",
    "keccak-f1600-23-rounds",
    "x2-lanes-swapped",
    "shake-skips-a-byte",
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counts {
    pub evaluated: [u64; CHECKS.len()],
    pub armed: [u64; CANARIES.len()],
    pub fired: [u64; CANARIES.len()],
    pub oracle_defects: u64,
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
            oracle_defects: 0,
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
}

pub fn check(input: &Input<'_>, counts: &mut Counts) {
    comparator_self_test(input.message);
    counts.inputs += 1;
    checks::permutations(input, counts);
    checks::fixed_hashes(input, counts);
    checks::xofs(input, counts);
    checks::sp800_185(input, counts);
    checks::multi_sponges(input, counts);
    canaries::run(input, counts);
}
