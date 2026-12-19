use rsa_verify::{Inconsistent, KeyError, Refusal};

use crate::input::Input;
use crate::oracles::Ours;

pub const CHECKS: [&str; 4] = [
    "ours-rustcrypto",
    "ours-aws-lc",
    "unmutated-accepted",
    "pkcs1-signature",
];

pub const OURS_RUSTCRYPTO: usize = 0;
pub const OURS_AWS_LC: usize = 1;
pub const UNMUTATED_ACCEPTED: usize = 2;
pub const PKCS1_SIGNATURE: usize = 3;

pub const CLASSES: [&str; 5] = [
    "aws-lc-no-parameters",
    "aws-lc-modulus-below-minimum",
    "aws-lc-leading-zero",
    "rustcrypto-exponent-above-limit",
    "aws-lc-exponent-above-limit",
];

pub const AWS_LC_NO_PARAMETERS: usize = 0;
pub const AWS_LC_MODULUS_BELOW_MINIMUM: usize = 1;
pub const AWS_LC_LEADING_ZERO: usize = 2;
pub const RUSTCRYPTO_EXPONENT_ABOVE_LIMIT: usize = 3;
pub const AWS_LC_EXPONENT_ABOVE_LIMIT: usize = 4;

pub const CANARIES: [&str; 4] = [
    "accepts-everything",
    "pkcs1-prefix-dropped",
    "unreduced-accepted",
    "top-octet-dropped",
];

pub const VERDICTS: [&str; 21] = [
    "valid",
    "key-modulus-even",
    "key-exponent-too-small",
    "key-exponent-too-large",
    "key-exponent-even",
    "unsupported-hash",
    "signature-length",
    "modulus-too-large",
    "representative-out-of-range",
    "integer-too-large",
    "message-too-long",
    "modulus-too-short",
    "encoding-mismatch",
    "pss-message-too-long",
    "pss-em-len-too-short",
    "pss-trailer",
    "pss-masked-db-top-bits",
    "pss-mask-too-long",
    "pss-padding-nonzero",
    "pss-separator",
    "pss-hash-mismatch",
];

pub fn verdict_index(ours: Ours) -> usize {
    match ours {
        Ours::Valid => 0,
        Ours::Key(KeyError::ModulusEven) => 1,
        Ours::Key(KeyError::ExponentTooSmall) => 2,
        Ours::Key(KeyError::ExponentTooLarge) => 3,
        Ours::Key(KeyError::ExponentEven) => 4,
        Ours::Refused(refusal) => refusal_index(refusal),
    }
}

fn refusal_index(refusal: Refusal) -> usize {
    match refusal {
        Refusal::UnsupportedHash => 5,
        Refusal::SignatureLength => 6,
        Refusal::ModulusTooLarge => 7,
        Refusal::RepresentativeOutOfRange => 8,
        Refusal::IntegerTooLarge => 9,
        Refusal::MessageTooLong => 10,
        Refusal::ModulusTooShort => 11,
        Refusal::EncodingMismatch => 12,
        Refusal::Inconsistent(step) => match step {
            Inconsistent::MessageTooLong => 13,
            Inconsistent::EmLenTooShort => 14,
            Inconsistent::Trailer => 15,
            Inconsistent::MaskedDbTopBits => 16,
            Inconsistent::MaskTooLong => 17,
            Inconsistent::PaddingNonzero => 18,
            Inconsistent::Separator => 19,
            Inconsistent::HashMismatch => 20,
        },
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counts {
    pub evaluated: [u64; CHECKS.len()],
    pub classes: [u64; CLASSES.len()],
    pub differences: [u64; CLASSES.len()],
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
            differences: [0; CLASSES.len()],
            verdicts: [0; VERDICTS.len()],
            armed: [0; CANARIES.len()],
            fired: [0; CANARIES.len()],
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

    pub fn verdict(&mut self, ours: Ours) {
        let index = verdict_index(ours);
        self.verdicts[index] += 1;
        self.absorb(&[u8::try_from(index).expect("fewer than 256 verdicts")]);
    }

    pub fn class(&mut self, class: usize, differed: bool) {
        self.classes[class] += 1;
        self.differences[class] += u64::from(differed);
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
    oracle: &str,
    (ours, theirs): (&[u8], &[u8]),
    context: &dyn core::fmt::Debug,
) {
    counts.evaluate(check);
    assert!(
        same(ours, theirs),
        "{} differs from {oracle}: ours {ours:02x?}, theirs {theirs:02x?}, on {context:?}",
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
