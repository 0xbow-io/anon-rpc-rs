mod blake2_checks;
mod blake3_checks;
mod canaries;
mod input;

pub use input::Input;

pub const CHECKS: [&str; 16] = [
    "hash",
    "keyed-hash",
    "derive-key",
    "hasher-splits",
    "keyed-hasher-splits",
    "derive-hasher-splits",
    "xof-seek",
    "hash-xof",
    "hmac",
    "hmac-incremental",
    "hkdf",
    "blake2b-rfc",
    "blake2b-var",
    "blake2b-mac",
    "blake2b-mac-256",
    "blake2b-splits",
];

pub const CANARIES: [&str; 8] = [
    "update-drops-a-byte",
    "keyed-as-unkeyed",
    "xof-position-off-by-one",
    "derive-key-context-extended",
    "hmac-key-hashed-twice",
    "hkdf-info-dropped",
    "blake2b-key-ignored",
    "blake2b-long-output-truncated",
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counts {
    pub evaluated: [u64; CHECKS.len()],
    pub armed: [u64; CANARIES.len()],
    pub fired: [u64; CANARIES.len()],
    pub inputs: u64,
    pub message_bytes_max: usize,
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
            message_bytes_max: 0,
            digest: FNV_OFFSET,
        }
    }
}

impl Counts {
    pub(crate) fn absorb(&mut self, bytes: &[u8]) {
        for byte in bytes {
            self.digest = (self.digest ^ u64::from(*byte)).wrapping_mul(FNV_PRIME);
        }
    }
}

pub(crate) fn same(counts: &mut Counts, check: usize, input: &Input, ours: &[u8], oracle: &[u8]) {
    counts.evaluated[check] += 1;
    counts.absorb(ours);
    assert!(
        ours == oracle,
        "{} differs from the oracle on message length {}: ours {:02x?}, oracle {:02x?}",
        CHECKS[check],
        input.message.len(),
        ours,
        oracle
    );
}

pub fn check(input: &Input, counts: &mut Counts) {
    counts.inputs += 1;
    counts.message_bytes_max = counts.message_bytes_max.max(input.message.len());
    blake3_checks::run(input, counts);
    blake2_checks::run(input, counts);
    canaries::run(input, counts);
}
