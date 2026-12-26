use aes_gcm::gcm::{Aes128Gcm, Aes256Gcm};
#[cfg(feature = "oracle")]
use chacha20::cipher::KeyIvInit as _;
use chacha20_poly1305::chacha20poly1305::{ChaCha20Poly1305, XChaCha20Poly1305};
use chacha20_poly1305::kat::{self, Width};
#[cfg(feature = "oracle")]
use chacha20poly1305::aead::{self, AeadInOut as _, KeyInit as _};

use crate::harness::{
    AES128CTR_KEYSTREAM, AES128CTR_PORTABLE_KEYSTREAM, AES128GCM_SEAL, AES256CTR_KEYSTREAM,
    AES256CTR_PORTABLE_KEYSTREAM, AES256GCM_SEAL, CHACHA20_KEYSTREAM, CHACHA20_PORTABLE_KEYSTREAM,
    CHACHA20POLY1305_SEAL, Counts, HCHACHA20, OPEN_OFFSET, POLY1305, POLY1305_LIMBS26,
    POLY1305_LIMBS64, SEALED_VECTOR, XCHACHA20_KEYSTREAM, XCHACHA20POLY1305_SEAL, agree, outcome,
};
use crate::input::{Input, Tamper};

pub type Tag = [u8; 16];
const BLOCK_BYTES: u64 = 64;
pub const BLOCKS: u64 = 1 << 32;

pub type SealFn = fn(&[u8], &[u8], &[u8], &mut [u8]) -> Option<Tag>;
pub type OpenFn = fn(&[u8], &[u8], &[u8], &mut [u8], &Tag) -> bool;

pub fn array<const N: usize>(bytes: &[u8]) -> [u8; N] {
    bytes.try_into().expect("the input has the length")
}

macro_rules! ours {
    ($seal:ident, $open:ident, $ty:ty, $new:ident) => {
        fn $seal(key: &[u8], nonce: &[u8], aad: &[u8], buffer: &mut [u8]) -> Option<Tag> {
            <$ty>::$new(&array(key))
                .seal_in_place_detached(&array(nonce), aad, buffer)
                .ok()
        }

        fn $open(key: &[u8], nonce: &[u8], aad: &[u8], buffer: &mut [u8], tag: &Tag) -> bool {
            <$ty>::$new(&array(key))
                .open_in_place_detached(&array(nonce), aad, buffer, tag)
                .is_ok()
        }
    };
}

ours!(ours_chacha_seal, ours_chacha_open, ChaCha20Poly1305, new);
ours!(ours_xchacha_seal, ours_xchacha_open, XChaCha20Poly1305, new);
ours!(ours_aes128_seal, ours_aes128_open, Aes128Gcm, new);
ours!(
    portable_aes128_seal,
    portable_aes128_open,
    Aes128Gcm,
    new_portable
);
ours!(ours_aes256_seal, ours_aes256_open, Aes256Gcm, new);
ours!(
    portable_aes256_seal,
    portable_aes256_open,
    Aes256Gcm,
    new_portable
);

#[cfg(feature = "oracle")]
macro_rules! theirs {
    ($seal:ident, $open:ident, $ty:ty) => {
        pub fn $seal(key: &[u8], nonce: &[u8], aad: &[u8], buffer: &mut [u8]) -> Option<Tag> {
            let cipher = <$ty>::new_from_slice(key).expect("the key has the length");
            let nonce = aead::Nonce::<$ty>::try_from(nonce).expect("the nonce has the length");
            cipher
                .encrypt_inout_detached(&nonce, aad, buffer.into())
                .ok()
                .map(|tag| array(&tag))
        }

        pub fn $open(key: &[u8], nonce: &[u8], aad: &[u8], buffer: &mut [u8], tag: &Tag) -> bool {
            let cipher = <$ty>::new_from_slice(key).expect("the key has the length");
            let nonce = aead::Nonce::<$ty>::try_from(nonce).expect("the nonce has the length");
            let tag = aead::Tag::<$ty>::from(*tag);
            cipher
                .decrypt_inout_detached(&nonce, aad, buffer.into(), &tag)
                .is_ok()
        }
    };
}

#[cfg(feature = "oracle")]
theirs!(
    theirs_chacha_seal,
    theirs_chacha_open,
    chacha20poly1305::ChaCha20Poly1305
);
#[cfg(feature = "oracle")]
theirs!(
    theirs_xchacha_seal,
    theirs_xchacha_open,
    chacha20poly1305::XChaCha20Poly1305
);
#[cfg(feature = "oracle")]
theirs!(
    theirs_aes128_seal,
    theirs_aes128_open,
    rustcrypto_aes_gcm::Aes128Gcm
);
#[cfg(feature = "oracle")]
theirs!(
    theirs_aes256_seal,
    theirs_aes256_open,
    rustcrypto_aes_gcm::Aes256Gcm
);

pub struct Aead {
    pub seal_check: usize,
    pub key_bytes: usize,
    pub nonce_bytes: usize,
    pub ours: &'static [(&'static str, SealFn, OpenFn)],
    pub theirs: (SealFn, OpenFn),
    pub oracle: &'static str,
}

pub const CHACHA: Aead = Aead {
    seal_check: CHACHA20POLY1305_SEAL,
    key_bytes: 32,
    nonce_bytes: 12,
    ours: &[("ours", ours_chacha_seal, ours_chacha_open)],
    theirs: oracle_or!(
        (theirs_chacha_seal, theirs_chacha_open),
        (ours_chacha_seal, ours_chacha_open)
    ),
    oracle: "chacha20poly1305 0.11.0",
};
pub const XCHACHA: Aead = Aead {
    seal_check: XCHACHA20POLY1305_SEAL,
    key_bytes: 32,
    nonce_bytes: 24,
    ours: &[("ours", ours_xchacha_seal, ours_xchacha_open)],
    theirs: oracle_or!(
        (theirs_xchacha_seal, theirs_xchacha_open),
        (ours_xchacha_seal, ours_xchacha_open)
    ),
    oracle: "chacha20poly1305 0.11.0",
};
pub const AES128: Aead = Aead {
    seal_check: AES128GCM_SEAL,
    key_bytes: 16,
    nonce_bytes: 12,
    ours: &[
        ("detected", ours_aes128_seal, ours_aes128_open),
        ("portable", portable_aes128_seal, portable_aes128_open),
    ],
    theirs: oracle_or!(
        (theirs_aes128_seal, theirs_aes128_open),
        (ours_aes128_seal, ours_aes128_open)
    ),
    oracle: "aes-gcm 0.11.1",
};
pub const AES256: Aead = Aead {
    seal_check: AES256GCM_SEAL,
    key_bytes: 32,
    nonce_bytes: 12,
    ours: &[
        ("detected", ours_aes256_seal, ours_aes256_open),
        ("portable", portable_aes256_seal, portable_aes256_open),
    ],
    theirs: oracle_or!(
        (theirs_aes256_seal, theirs_aes256_open),
        (ours_aes256_seal, ours_aes256_open)
    ),
    oracle: "aes-gcm 0.11.1",
};

pub struct Opening {
    pub key: Vec<u8>,
    pub nonce: Vec<u8>,
    pub aad: Vec<u8>,
    pub ciphertext: Vec<u8>,
    pub tag: Tag,
    pub changed: bool,
}

fn flip(bytes: &mut [u8], index: usize, bit: u8) -> bool {
    if bytes.is_empty() {
        return false;
    }
    let at = index % bytes.len();
    bytes[at] ^= bit;
    true
}

impl Opening {
    pub fn tampered(input: &Input, aead: &Aead, ciphertext: &[u8], tag: &Tag) -> Self {
        let mut opening = Self {
            key: input.key[..aead.key_bytes].to_vec(),
            nonce: input.nonce[..aead.nonce_bytes].to_vec(),
            aad: input.aad.clone(),
            ciphertext: ciphertext.to_vec(),
            tag: *tag,
            changed: false,
        };
        opening.changed = match input.tamper {
            Tamper::None => false,
            Tamper::Ciphertext { index, bit } => flip(&mut opening.ciphertext, index, bit),
            Tamper::Tag { index, bit } => flip(&mut opening.tag, index, bit),
            Tamper::Aad { index, bit } => flip(&mut opening.aad, index, bit),
            Tamper::Nonce { index, bit } => flip(&mut opening.nonce, index, bit),
            Tamper::Key { index, bit } => flip(&mut opening.key, index, bit),
            Tamper::Truncate => opening.ciphertext.pop().is_some(),
        };
        opening
    }

    pub fn run(&self, open: OpenFn) -> (Option<Vec<u8>>, Vec<u8>) {
        let mut buffer = self.ciphertext.clone();
        let accepted = open(&self.key, &self.nonce, &self.aad, &mut buffer, &self.tag);
        (accepted.then(|| buffer.clone()), buffer)
    }
}

pub fn primitives(input: &Input, counts: &mut Counts) {
    let message = [&input.aad[..], &input.message].concat();
    let theirs = oracle_or!(
        poly1305::Poly1305::new(&input.key.into()).compute_unpadded(&message),
        kat::poly1305_mac(Width::Limbs64, &input.key, &message)
    );
    let oracle = "poly1305 0.9.1";
    for (check, ours) in [
        (
            POLY1305_LIMBS64,
            kat::poly1305_mac(Width::Limbs64, &input.key, &message),
        ),
        (
            POLY1305_LIMBS26,
            kat::poly1305_mac(Width::Limbs26, &input.key, &message),
        ),
        (
            POLY1305,
            chacha20_poly1305::poly1305::mac(&input.key, &message),
        ),
    ] {
        counts.evaluate(check);
        agree(counts, check, oracle, &ours, &theirs);
    }
    counts.evaluate(HCHACHA20);
    let nonce16: [u8; 16] = array(&input.nonce[..16]);
    let theirs = oracle_or!(
        chacha20::hchacha::<chacha20::R20>(&input.key.into(), &nonce16.into()),
        kat::hchacha20(&input.key, &nonce16)
    );
    agree(
        counts,
        HCHACHA20,
        "chacha20 0.10.2",
        &kat::hchacha20(&input.key, &nonce16),
        &theirs,
    );
}

pub fn blocks_for(len: usize) -> u64 {
    (len as u64).div_ceil(BLOCK_BYTES)
}

fn ends_at_last(input: &Input) -> bool {
    u64::from(input.counter) + blocks_for(input.message.len()) == BLOCKS
}

#[cfg(feature = "oracle")]
fn theirs_keystream<C: chacha20::cipher::StreamCipher + chacha20::cipher::StreamCipherSeek>(
    mut cipher: C,
    counter: u32,
    message: &[u8],
) -> Option<Vec<u8>> {
    cipher.try_seek(u64::from(counter) * BLOCK_BYTES).ok()?;
    let mut buffer = message.to_vec();
    cipher.try_apply_keystream(&mut buffer).ok()?;
    Some(buffer)
}

#[cfg(feature = "oracle")]
pub fn theirs_chacha20(input: &Input) -> Option<Vec<u8>> {
    let cipher = chacha20::ChaCha20::new(&input.key.into(), &input.nonce12().into());
    theirs_keystream(cipher, input.counter, &input.message)
}

#[cfg(not(feature = "oracle"))]
pub fn theirs_chacha20(input: &Input) -> Option<Vec<u8>> {
    let mut buffer = input.message.clone();
    chacha20_poly1305::chacha20::apply_keystream(
        &input.key,
        input.counter,
        &input.nonce12(),
        &mut buffer,
    )
    .ok()?;
    (!ends_at_last(input)).then_some(buffer)
}

fn keystream(
    counts: &mut Counts,
    check: usize,
    input: &Input,
    ours: Option<Vec<u8>>,
    theirs: Option<Vec<u8>>,
) {
    counts.evaluate(check);
    if let (Some(output), None, true) = (&ours, &theirs, ends_at_last(input)) {
        counts.last_block_refusals += 1;
        counts.absorb(output);
        return;
    }
    agree(
        counts,
        check,
        "chacha20 0.10.2",
        &outcome(ours),
        &outcome(theirs),
    );
}

pub fn keystreams(input: &Input, counts: &mut Counts) {
    let mut buffer = input.message.clone();
    let ours = chacha20_poly1305::chacha20::apply_keystream(
        &input.key,
        input.counter,
        &input.nonce12(),
        &mut buffer,
    )
    .ok()
    .map(|()| buffer);
    keystream(
        counts,
        CHACHA20_KEYSTREAM,
        input,
        ours,
        theirs_chacha20(input),
    );

    let mut buffer = input.message.clone();
    let ours = kat::chacha20_portable(&input.key, input.counter, &input.nonce12(), &mut buffer)
        .ok()
        .map(|()| buffer);
    keystream(
        counts,
        CHACHA20_PORTABLE_KEYSTREAM,
        input,
        ours,
        theirs_chacha20(input),
    );

    let mut buffer = input.message.clone();
    let ours = kat::xchacha20(&input.key, input.counter, &input.nonce, &mut buffer)
        .ok()
        .map(|()| buffer);
    let theirs = oracle_or!(
        {
            let cipher = chacha20::XChaCha20::new(&input.key.into(), &input.nonce.into());
            theirs_keystream(cipher, input.counter, &input.message)
        },
        ours.clone().filter(|_| !ends_at_last(input))
    );
    keystream(counts, XCHACHA20_KEYSTREAM, input, ours, theirs);
    aes_ctr(input, counts);
}

fn ctr_iv(input: &Input) -> [u8; 16] {
    let mut iv = [0u8; 16];
    iv[..12].copy_from_slice(&input.nonce[..12]);
    iv[12..].copy_from_slice(&input.counter.to_be_bytes());
    iv
}

trait CounterMode {
    fn keyed(key: &[u8], iv: &[u8; 16], portable: bool) -> Self;
    fn apply(&mut self, data: &mut [u8]);
}

impl CounterMode for aes_gcm::ctr::Aes128Ctr {
    fn keyed(key: &[u8], iv: &[u8; 16], portable: bool) -> Self {
        if portable {
            Self::portable(key, iv)
        } else {
            Self::new(&array(key), iv)
        }
    }

    fn apply(&mut self, data: &mut [u8]) {
        Self::apply(self, data);
    }
}

impl CounterMode for aes_gcm::ctr::Aes256Ctr {
    fn keyed(key: &[u8], iv: &[u8; 16], portable: bool) -> Self {
        if portable {
            Self::portable(key, iv)
        } else {
            Self::new(&array(key), iv)
        }
    }

    fn apply(&mut self, data: &mut [u8]) {
        Self::apply(self, data);
    }
}

fn ours_ctr<C: CounterMode>(input: &Input, key: &[u8], portable: bool) -> Vec<u8> {
    let iv = ctr_iv(input);
    let mut ours = input.message.clone();
    let first = input.aad.len().min(ours.len());
    let second = (first + input.counter as usize % 33).min(ours.len());
    let (head, rest) = ours.split_at_mut(first);
    let (middle, tail) = rest.split_at_mut(second - first);
    let mut cipher = C::keyed(key, &iv, portable);
    cipher.apply(head);
    cipher.apply(middle);
    cipher.apply(tail);
    ours
}

#[cfg(feature = "oracle")]
fn theirs_ctr(key: &[u8], iv: &[u8; 16], message: &[u8]) -> Vec<u8> {
    use ctr::cipher::{KeyIvInit as _, StreamCipher as _};
    let mut buffer = message.to_vec();
    if key.len() == 16 {
        ctr::Ctr128BE::<aes::Aes128>::new(&array::<16>(key).into(), &(*iv).into())
            .apply_keystream(&mut buffer);
    } else {
        ctr::Ctr128BE::<aes::Aes256>::new(&array::<32>(key).into(), &(*iv).into())
            .apply_keystream(&mut buffer);
    }
    buffer
}

fn counter_mode<C: CounterMode>(input: &Input, counts: &mut Counts, check: usize, key_len: usize) {
    counts.evaluate(check);
    let key = &input.key[..key_len];
    let ours = ours_ctr::<C>(
        input,
        key,
        check == AES128CTR_PORTABLE_KEYSTREAM || check == AES256CTR_PORTABLE_KEYSTREAM,
    );
    let theirs = oracle_or!(theirs_ctr(key, &ctr_iv(input), &input.message), {
        let mut buffer = input.message.clone();
        C::keyed(key, &ctr_iv(input), false).apply(&mut buffer);
        buffer
    });
    agree(counts, check, "ctr 0.10.1 with aes 0.9.4", &ours, &theirs);
}

fn aes_ctr(input: &Input, counts: &mut Counts) {
    use aes_gcm::ctr::{Aes128Ctr, Aes256Ctr};
    counter_mode::<Aes128Ctr>(input, counts, AES128CTR_KEYSTREAM, 16);
    counter_mode::<Aes128Ctr>(input, counts, AES128CTR_PORTABLE_KEYSTREAM, 16);
    counter_mode::<Aes256Ctr>(input, counts, AES256CTR_KEYSTREAM, 32);
    counter_mode::<Aes256Ctr>(input, counts, AES256CTR_PORTABLE_KEYSTREAM, 32);
}

pub fn theirs_sealed(input: &Input, aead: &Aead) -> (Vec<u8>, Tag) {
    let mut ciphertext = input.message.clone();
    let tag = (aead.theirs.0)(
        &input.key[..aead.key_bytes],
        &input.nonce[..aead.nonce_bytes],
        &input.aad,
        &mut ciphertext,
    )
    .expect("the incumbent seals a message of at most a few hundred octets");
    (ciphertext, tag)
}

fn aead(input: &Input, counts: &mut Counts, aead: &Aead) {
    let (key, nonce) = (
        &input.key[..aead.key_bytes],
        &input.nonce[..aead.nonce_bytes],
    );
    let (ciphertext, tag) = theirs_sealed(input, aead);
    let theirs = [&ciphertext[..], &tag].concat();
    counts.evaluate(aead.seal_check);
    for (name, seal, _) in aead.ours {
        let mut buffer = input.message.clone();
        let tag = seal(key, nonce, &input.aad, &mut buffer)
            .unwrap_or_else(|| panic!("{name} refuses a message the incumbent seals"));
        let ours = [&buffer[..], &tag].concat();
        agree(counts, aead.seal_check, aead.oracle, &ours, &theirs);
    }

    let open_check = aead.seal_check + OPEN_OFFSET;
    counts.evaluate(open_check);
    let opening = Opening::tampered(input, aead, &ciphertext, &tag);
    let (theirs, _) = opening.run(aead.theirs.1);
    assert_eq!(
        theirs.is_none(),
        opening.changed,
        "{} refuses exactly the tampered opens",
        aead.oracle
    );
    if let Some(plaintext) = &theirs {
        assert_eq!(plaintext, &input.message, "{} opens its seal", aead.oracle);
    } else {
        counts.refused_opens += 1;
    }
    for (name, _, open) in aead.ours {
        let (ours, buffer) = opening.run(*open);
        if ours.is_none() {
            assert!(
                buffer.iter().all(|&octet| octet == 0),
                "{} {name} zeroes the buffer on a bad tag",
                aead.oracle
            );
        }
        agree(
            counts,
            open_check,
            aead.oracle,
            &outcome(ours),
            &outcome(theirs.as_ref()),
        );
    }
}

macro_rules! sealed_vector {
    ($counts:expr, $input:expr, $aead:expr, $ty:ty, $key:expr, $nonce:expr) => {{
        let (input, aead): (&Input, &Aead) = ($input, $aead);
        let cipher = <$ty>::new(&array($key));
        let nonce = array($nonce);
        let (ciphertext, tag) = theirs_sealed(input, aead);
        let sealed = cipher.seal(&nonce, &input.aad, &input.message).ok();
        let detached = [&ciphertext[..], &tag].concat();
        agree(
            $counts,
            SEALED_VECTOR,
            "the detached seal",
            &outcome(sealed),
            &outcome(Some(&detached)),
        );
        let opening = Opening::tampered(input, aead, &ciphertext, &tag);
        let (in_place, _) = opening.run(aead.ours[0].2);
        let reopened = <$ty>::new(&array(&opening.key));
        let sealed = [&opening.ciphertext[..], &opening.tag].concat();
        let opened = reopened
            .open(&array(&opening.nonce), &opening.aad, &sealed)
            .ok();
        agree(
            $counts,
            SEALED_VECTOR,
            "the detached open",
            &outcome(opened),
            &outcome(in_place),
        );
        let short = &sealed[..sealed.len().min(15)];
        assert!(
            reopened
                .open(&array(&opening.nonce), &opening.aad, short)
                .is_err(),
            "a sealed message shorter than a tag is refused"
        );
    }};
}

pub fn aeads(input: &Input, counts: &mut Counts) {
    for suite in [&CHACHA, &XCHACHA, &AES128, &AES256] {
        aead(input, counts, suite);
    }
    counts.evaluate(SEALED_VECTOR);
    let (key16, key32) = (&input.key[..16], &input.key[..]);
    let (nonce12, nonce24) = (&input.nonce[..12], &input.nonce[..]);
    sealed_vector!(counts, input, &CHACHA, ChaCha20Poly1305, key32, nonce12);
    sealed_vector!(counts, input, &XCHACHA, XChaCha20Poly1305, key32, nonce24);
    sealed_vector!(counts, input, &AES128, Aes128Gcm, key16, nonce12);
    sealed_vector!(counts, input, &AES256, Aes256Gcm, key32, nonce12);
}
