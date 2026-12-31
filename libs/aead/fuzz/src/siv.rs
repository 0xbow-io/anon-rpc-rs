use aes_gcm_siv::{Aes256GcmSiv, Error, KEY_BYTES, NONCE_BYTES, TAG_BYTES};

pub const HEADER: usize = KEY_BYTES + NONCE_BYTES + 2;
pub const MESSAGE_MAX: usize = 1100;
pub const INPUT_MAX: usize = HEADER + MESSAGE_MAX;

pub const CHECKS: [&str; 5] = [
    "siv-seal",
    "siv-open",
    "siv-forged-open",
    "siv-portable-seal",
    "siv-vector",
];
const SEAL: usize = 0;
const OPEN: usize = 1;
const FORGED: usize = 2;
const PORTABLE: usize = 3;
const VECTOR: usize = 4;

pub const CANARIES: [&str; 3] = ["siv-nonce-ignored", "siv-aad-ignored", "siv-tail-dropped"];
const NONCE_IGNORED: usize = 0;
const AAD_IGNORED: usize = 1;
const TAIL_DROPPED: usize = 2;

const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counts {
    pub evaluated: [u64; CHECKS.len()],
    pub armed: [u64; CANARIES.len()],
    pub fired: [u64; CANARIES.len()],
    pub inputs: u64,
    pub digest: u64,
}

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
    fn agree(&mut self, check: usize, ours: &[u8], theirs: &[u8]) {
        self.evaluated[check] += 1;
        assert!(
            ours == theirs,
            "{} differs from aes-gcm-siv 0.12.1: ours {ours:02x?}, theirs {theirs:02x?}",
            CHECKS[check]
        );
        for &byte in ours {
            self.digest = (self.digest ^ u64::from(byte)).wrapping_mul(FNV_PRIME);
        }
    }

    fn canary(&mut self, index: usize, armed: bool, planted: &[u8], oracle: &[u8]) {
        if !armed {
            return;
        }
        self.armed[index] += 1;
        if planted != oracle {
            self.fired[index] += 1;
        }
        assert_eq!(
            self.armed[index], self.fired[index],
            "canary {} was armed and the comparison passed its bug",
            CANARIES[index]
        );
    }
}

struct Input<'a> {
    key: [u8; KEY_BYTES],
    nonce: [u8; NONCE_BYTES],
    aad: &'a [u8],
    message: &'a [u8],
    flip: u8,
}

fn read(data: &[u8]) -> Input<'_> {
    let mut header = [0u8; HEADER];
    let split = data.len().min(HEADER);
    header[..split].copy_from_slice(&data[..split]);
    let rest = &data[split..];
    let rest = &rest[..rest.len().min(MESSAGE_MAX)];
    let aad_len = usize::from(header[HEADER - 2]).min(rest.len());
    let (aad, message) = rest.split_at(aad_len);
    Input {
        key: header[..KEY_BYTES].try_into().expect("32 octets"),
        nonce: header[KEY_BYTES..KEY_BYTES + NONCE_BYTES].try_into().expect("12 octets"),
        aad,
        message,
        flip: header[HEADER - 1],
    }
}

fn ours(cipher: &Aes256GcmSiv, nonce: &[u8; NONCE_BYTES], aad: &[u8], message: &[u8]) -> Vec<u8> {
    cipher.seal(nonce, aad, message).expect("a short message seals")
}

#[cfg(feature = "oracle")]
fn theirs(key: &[u8; KEY_BYTES], nonce: &[u8; NONCE_BYTES], aad: &[u8], message: &[u8]) -> Vec<u8> {
    use rustcrypto_aes_gcm_siv::aead::{AeadInOut, KeyInit};
    let cipher = rustcrypto_aes_gcm_siv::Aes256GcmSiv::new(key.into());
    let mut out = message.to_vec();
    let tag = cipher
        .encrypt_inout_detached(nonce.into(), aad, out.as_mut_slice().into())
        .expect("a short message seals");
    out.extend_from_slice(&tag);
    out
}

pub fn check(data: &[u8], counts: &mut Counts) {
    let input = read(data);
    counts.inputs += 1;
    let cipher = Aes256GcmSiv::new(&input.key);
    let sealed = ours(&cipher, &input.nonce, input.aad, input.message);
    let expected = oracle_or!(theirs(&input.key, &input.nonce, input.aad, input.message), sealed.clone());
    counts.agree(SEAL, &sealed, &expected);
    let portable = Aes256GcmSiv::new_portable(&input.key);
    counts.agree(PORTABLE, &ours(&portable, &input.nonce, input.aad, input.message), &expected);
    let opened = cipher.open(&input.nonce, input.aad, &expected).expect("its own seal opens");
    counts.agree(OPEN, &opened, input.message);
    forged(&cipher, &input, &expected, counts);
    vector(&cipher, &input, &expected, counts);
    canaries(&cipher, &input, &expected, counts);
}

fn forged(cipher: &Aes256GcmSiv, input: &Input<'_>, sealed: &[u8], counts: &mut Counts) {
    let mut bad = sealed.to_vec();
    let at = usize::from(input.flip) % bad.len();
    bad[at] ^= 1 << (input.flip % 8);
    let (text, tag) = bad.split_at(bad.len() - TAG_BYTES);
    let mut buffer = text.to_vec();
    let tag: [u8; TAG_BYTES] = tag.try_into().expect("a tag");
    let refused = cipher.open_in_place_detached(&input.nonce, input.aad, &mut buffer, &tag);
    assert_eq!(refused, Err(Error::Unauthentic), "a flipped bit is refused");
    counts.agree(FORGED, &buffer, &vec![0; buffer.len()]);
}

fn vector(cipher: &Aes256GcmSiv, input: &Input<'_>, sealed: &[u8], counts: &mut Counts) {
    let mut buffer = input.message.to_vec();
    let tag = cipher
        .seal_in_place_detached(&input.nonce, input.aad, &mut buffer)
        .expect("a short message seals");
    buffer.extend_from_slice(&tag);
    counts.agree(VECTOR, &buffer, sealed);
    let short = &sealed[..sealed.len().min(TAG_BYTES - 1)];
    assert_eq!(
        cipher.open(&input.nonce, input.aad, short),
        Err(Error::Unauthentic),
        "a sealed text shorter than its tag is refused"
    );
}

fn canaries(cipher: &Aes256GcmSiv, input: &Input<'_>, sealed: &[u8], counts: &mut Counts) {
    let mut other = input.nonce;
    other[usize::from(input.flip) % NONCE_BYTES] ^= 1;
    counts.canary(NONCE_IGNORED, true, &ours(cipher, &other, input.aad, input.message), sealed);
    if let Some((_, shorter)) = input.aad.split_last() {
        counts.canary(AAD_IGNORED, true, &ours(cipher, &input.nonce, shorter, input.message), sealed);
    }
    if let Some((_, shorter)) = input.message.split_last() {
        let mut planted = ours(cipher, &input.nonce, input.aad, shorter);
        planted.insert(shorter.len(), sealed[shorter.len()]);
        counts.canary(TAIL_DROPPED, true, &planted, sealed);
    }
}
