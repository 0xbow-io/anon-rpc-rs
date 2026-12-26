use crate::input::Input;

pub const CHECKS: [&str; 20] = [
    "poly1305-limbs64",
    "poly1305-limbs26",
    "poly1305",
    "hchacha20",
    "chacha20-keystream",
    "xchacha20-keystream",
    "chacha20poly1305-seal",
    "chacha20poly1305-open",
    "xchacha20poly1305-seal",
    "xchacha20poly1305-open",
    "aes128gcm-seal",
    "aes128gcm-open",
    "aes256gcm-seal",
    "aes256gcm-open",
    "sealed-vector",
    "chacha20-portable-keystream",
    "aes128ctr-keystream",
    "aes128ctr-portable-keystream",
    "aes256ctr-keystream",
    "aes256ctr-portable-keystream",
];

pub const POLY1305_LIMBS64: usize = 0;
pub const POLY1305_LIMBS26: usize = 1;
pub const POLY1305: usize = 2;
pub const HCHACHA20: usize = 3;
pub const CHACHA20_KEYSTREAM: usize = 4;
pub const XCHACHA20_KEYSTREAM: usize = 5;
pub const CHACHA20POLY1305_SEAL: usize = 6;
pub const XCHACHA20POLY1305_SEAL: usize = 8;
pub const AES128GCM_SEAL: usize = 10;
pub const AES256GCM_SEAL: usize = 12;
pub const OPEN_OFFSET: usize = 1;
pub const SEALED_VECTOR: usize = 14;
pub const CHACHA20_PORTABLE_KEYSTREAM: usize = 15;
pub const AES128CTR_KEYSTREAM: usize = 16;
pub const AES128CTR_PORTABLE_KEYSTREAM: usize = 17;
pub const AES256CTR_KEYSTREAM: usize = 18;
pub const AES256CTR_PORTABLE_KEYSTREAM: usize = 19;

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
    names(POLY1305_LIMBS64, "poly1305-limbs64")
        && names(POLY1305_LIMBS26, "poly1305-limbs26")
        && names(POLY1305, "poly1305")
        && names(HCHACHA20, "hchacha20")
        && names(CHACHA20_KEYSTREAM, "chacha20-keystream")
        && names(XCHACHA20_KEYSTREAM, "xchacha20-keystream")
        && names(CHACHA20POLY1305_SEAL, "chacha20poly1305-seal")
        && names(CHACHA20POLY1305_SEAL + OPEN_OFFSET, "chacha20poly1305-open")
        && names(XCHACHA20POLY1305_SEAL, "xchacha20poly1305-seal")
        && names(
            XCHACHA20POLY1305_SEAL + OPEN_OFFSET,
            "xchacha20poly1305-open"
        )
        && names(AES128GCM_SEAL, "aes128gcm-seal")
        && names(AES128GCM_SEAL + OPEN_OFFSET, "aes128gcm-open")
        && names(AES256GCM_SEAL, "aes256gcm-seal")
        && names(AES256GCM_SEAL + OPEN_OFFSET, "aes256gcm-open")
        && names(SEALED_VECTOR, "sealed-vector")
        && names(CHACHA20_PORTABLE_KEYSTREAM, "chacha20-portable-keystream")
        && names(AES128CTR_KEYSTREAM, "aes128ctr-keystream")
        && names(AES128CTR_PORTABLE_KEYSTREAM, "aes128ctr-portable-keystream")
        && names(AES256CTR_KEYSTREAM, "aes256ctr-keystream")
        && names(AES256CTR_PORTABLE_KEYSTREAM, "aes256ctr-portable-keystream"),
    "each check's index names it in CHECKS"
);

pub const CANARIES: [&str; 6] = [
    "mac-data-unpadded",
    "keystream-from-block-zero",
    "xchacha-nonce-tail-dropped",
    "gcm-counter-from-j0",
    "open-accepts-tampered",
    "keystream-past-last-block",
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counts {
    pub evaluated: [u64; CHECKS.len()],
    pub armed: [u64; CANARIES.len()],
    pub fired: [u64; CANARIES.len()],
    pub last_block_refusals: u64,
    pub refused_opens: u64,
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
            last_block_refusals: 0,
            refused_opens: 0,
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
    comparator_self_test(&input.key);
    counts.inputs += 1;
    crate::checks::primitives(input, counts);
    crate::checks::keystreams(input, counts);
    crate::checks::aeads(input, counts);
    crate::canaries::run(input, counts);
}
