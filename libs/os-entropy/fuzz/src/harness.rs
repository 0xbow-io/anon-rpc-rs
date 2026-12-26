use os_entropy::EntropyError;

use crate::input::{Answer, Input, Platform};
use crate::system::{Outcome, fill};
use crate::{canaries, model};

pub const CLASSES: [&str; 15] = [
    "macos-filled",
    "macos-failed",
    "web-filled",
    "web-failed",
    "linux-filled",
    "linux-failed",
    "linux-lied-to",
    "linux-starved",
    "device-filled",
    "device-failed",
    "device-starved",
    "device-not-opened",
    "random-not-opened",
    "seed-wait-failed",
    "seed-wait-starved",
];

pub const CANARIES: [&str; 8] = [
    "failure-ignored",
    "chunk-limit-ignored",
    "short-answer-accepted",
    "overlong-answer-clamped",
    "interruption-fails",
    "refusal-without-fallback",
    "one-call-too-many",
    "unseeded-pool-read",
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counts {
    pub reached: [u64; CLASSES.len()],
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
            reached: [0; CLASSES.len()],
            armed: [0; CANARIES.len()],
            fired: [0; CANARIES.len()],
            inputs: 0,
            digest: FNV_OFFSET,
        }
    }
}

impl Counts {
    fn absorb(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.digest = (self.digest ^ u64::from(byte)).wrapping_mul(FNV_PRIME);
        }
    }

    pub fn canary(
        &mut self,
        canary: usize,
        armed: bool,
        planted: impl FnOnce() -> Outcome,
        expected: &Outcome,
    ) {
        if !armed {
            return;
        }
        self.armed[canary] += 1;
        assert!(
            !same(&planted(), expected),
            "canary {} was armed and the comparison accepted its outcome",
            CANARIES[canary]
        );
        self.fired[canary] += 1;
    }
}

fn same(ours: &Outcome, expected: &Outcome) -> bool {
    ours == expected
}

pub fn check(input: &Input, counts: &mut Counts) {
    let ours = fill(input);
    let expected = model::expected(input);
    assert!(
        same(&ours, &expected),
        "{input:?}: the fill gave {ours:?}, the model {expected:?}"
    );
    counts.inputs += 1;
    counts.reached[class(input, &ours)] += 1;
    counts.absorb(format!("{:?} {} {}", ours.result, ours.opened, ours.polls).as_bytes());
    for &request in &ours.requests {
        counts.absorb(&(request as u64).to_le_bytes());
    }
    counts.absorb(ours.bytes.as_deref().unwrap_or(&[]));
    canaries::run_all(input, &expected, counts);
}

fn refused(input: &Input) -> bool {
    matches!(input.script.first(), Some(Answer::Error(1 | 38))) && input.length > 0
}

fn class(input: &Input, outcome: &Outcome) -> usize {
    let failed = usize::from(outcome.result.is_err());
    match (input.platform, outcome.opened) {
        (Platform::Macos, _) => failed,
        (Platform::Web, _) => 2 + failed,
        (Platform::Linux, false) if outcome.polls > 0 => match outcome.result {
            Err(EntropyError::Exhausted) => 14,
            _ => 13,
        },
        (Platform::Linux, false) if refused(input) && input.random_error.is_some() => 12,
        (Platform::Linux, false) => match outcome.result {
            Ok(()) => 4,
            Err(EntropyError::Failed(0)) => 6,
            Err(EntropyError::Exhausted) => 7,
            Err(_) => 5,
        },
        (Platform::Linux, true) if input.open_error.is_some() => 11,
        (Platform::Linux, true) => match outcome.result {
            Ok(()) => 8,
            Err(EntropyError::Exhausted) => 10,
            Err(_) => 9,
        },
    }
}
