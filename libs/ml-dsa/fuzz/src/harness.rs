use ml_dsa_verify::{KeyError, Refusal};

use crate::input::Input;
use crate::oracles::Ours;

pub const CHECKS: [&str; 7] = [
    "ours-rustcrypto",
    "ours-libcrux",
    "ours-fips204",
    "unmutated-accepted",
    "keys-libcrux",
    "keys-fips204",
    "signatures-libcrux",
];

pub const OURS_RUSTCRYPTO: usize = 0;
pub const OURS_LIBCRUX: usize = 1;
pub const OURS_FIPS204: usize = 2;
pub const UNMUTATED_ACCEPTED: usize = 3;
pub const KEYS_LIBCRUX: usize = 4;
pub const KEYS_FIPS204: usize = 5;
pub const SIGNATURES_LIBCRUX: usize = 6;

pub const CLASSES: [&str; 3] = ["fixed-length-signature", "fixed-length-key", "no-interface"];

pub const FIXED_LENGTH_SIGNATURE: usize = 0;
pub const FIXED_LENGTH_KEY: usize = 1;
pub const NO_INTERFACE: usize = 2;

pub const CANARIES: [&str; 4] = [
    "accepts-everything",
    "context-dropped",
    "pre-hash-oid-dropped",
    "hint-trailing-unchecked",
];

pub const VERDICTS: [&str; 8] = [
    "valid",
    "key-length",
    "context-too-long",
    "signature-length",
    "hint",
    "z-too-large",
    "challenge-mismatch",
    "sampling-bound",
];

pub fn verdict_index(ours: Ours) -> usize {
    match ours {
        Ours::Valid => 0,
        Ours::Key(KeyError::Length) => 1,
        Ours::Refused(Refusal::ContextTooLong) => 2,
        Ours::Refused(Refusal::SignatureLength) => 3,
        Ours::Refused(Refusal::Hint) => 4,
        Ours::Refused(Refusal::ZTooLarge) => 5,
        Ours::Refused(Refusal::ChallengeMismatch) => 6,
        Ours::Refused(Refusal::SamplingBound) => 7,
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counts {
    pub evaluated: [u64; CHECKS.len()],
    pub classes: [u64; CLASSES.len()],
    pub verdicts: [u64; VERDICTS.len()],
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
            classes: [0; CLASSES.len()],
            verdicts: [0; VERDICTS.len()],
            armed: [0; CANARIES.len()],
            fired: [0; CANARIES.len()],
            inputs: 0,
            digest: FNV_OFFSET,
        }
    }
}

impl Counts {
    pub fn absorb(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.digest = (self.digest ^ u64::from(byte)).wrapping_mul(FNV_PRIME);
        }
    }

    pub fn verdict(&mut self, ours: Ours) {
        let index = verdict_index(ours);
        self.verdicts[index] += 1;
        self.absorb(&[u8::try_from(index).expect("fewer than 256 verdicts")]);
    }

    pub fn class(&mut self, class: usize) {
        self.classes[class] += 1;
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

pub fn agree(
    counts: &mut Counts,
    check: usize,
    (ours, theirs): (&[u8], &[u8]),
    context: &dyn core::fmt::Debug,
) {
    counts.evaluated[check] += 1;
    assert!(
        same(ours, theirs),
        "{} differs: ours {ours:02x?}, theirs {theirs:02x?}, on {context:?}",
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
        !same(&[u8::from(true)], &[u8::from(false)]),
        "the comparator tells acceptance from refusal"
    );
}

pub fn check(input: &Input, counts: &mut Counts) {
    comparator_self_test(&input.message);
    counts.inputs += 1;
    let case = crate::checks::Case::build(input);
    let outcome = crate::checks::compare(&case, counts);
    crate::canaries::run(&case, &outcome, counts);
}
