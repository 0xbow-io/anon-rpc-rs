mod counting;

use std::hint::black_box;
use std::time::Instant;

use aes_gcm::gcm::{Aes128Gcm, Aes256Gcm};
use aes_gcm_siv::Aes256GcmSiv;
use chacha20_poly1305::chacha20poly1305::{ChaCha20Poly1305, XChaCha20Poly1305};
use chacha20poly1305::aead::{AeadInOut as _, KeyInit as _};

const POOL: usize = 8;
const MAX_LEN: usize = 1 << 20;
const AAD_BYTES: usize = 13;
const USAGE: &str = "usage: ops <ours|portable|rustcrypto|ring|awslc> <op> <iterations>";

type Tag = [u8; 16];

fn bytes<const N: usize>(i: usize, salt: usize) -> [u8; N] {
    core::array::from_fn(|j| u8::try_from((i * 131 + j * 7 + salt) % 251).expect("below 251"))
}

struct Inputs {
    keys: Vec<[u8; 32]>,
    nonces: Vec<[u8; 24]>,
    aad: [u8; AAD_BYTES],
    message: Vec<u8>,
}

impl Inputs {
    fn new(len: usize) -> Self {
        Self {
            keys: (0..POOL).map(|i| bytes(i, 3)).collect(),
            nonces: (0..POOL).map(|i| bytes(i, 5)).collect(),
            aad: bytes(0, 11),
            message: (0..len)
                .map(|i| u8::try_from(i % 251).expect("below 251"))
                .collect(),
        }
    }

    fn key16(&self, i: usize) -> [u8; 16] {
        self.keys[i][..16].try_into().expect("16 octets")
    }

    fn nonce12(&self, i: usize) -> [u8; 12] {
        self.nonces[i][..12].try_into().expect("12 octets")
    }
}

trait Aead {
    fn seal(&self, i: usize, buffer: &mut [u8]) -> Tag;
    fn open(&self, i: usize, buffer: &mut [u8], tag: &Tag) -> bool;
}

struct OursX<'a>(&'a Inputs);

impl Aead for OursX<'_> {
    fn seal(&self, i: usize, buffer: &mut [u8]) -> Tag {
        let cipher = XChaCha20Poly1305::new(black_box(&self.0.keys[i]));
        cipher
            .seal_in_place_detached(&self.0.nonces[i], &self.0.aad, buffer)
            .expect("the message fits")
    }

    fn open(&self, i: usize, buffer: &mut [u8], tag: &Tag) -> bool {
        let cipher = XChaCha20Poly1305::new(black_box(&self.0.keys[i]));
        cipher
            .open_in_place_detached(&self.0.nonces[i], &self.0.aad, buffer, tag)
            .is_ok()
    }
}

struct TheirsX<'a>(&'a Inputs);

impl Aead for TheirsX<'_> {
    fn seal(&self, i: usize, buffer: &mut [u8]) -> Tag {
        let cipher = chacha20poly1305::XChaCha20Poly1305::new(black_box(&self.0.keys[i].into()));
        cipher
            .encrypt_inout_detached(&self.0.nonces[i].into(), &self.0.aad, buffer.into())
            .expect("the message fits")
            .into()
    }

    fn open(&self, i: usize, buffer: &mut [u8], tag: &Tag) -> bool {
        let cipher = chacha20poly1305::XChaCha20Poly1305::new(black_box(&self.0.keys[i].into()));
        cipher
            .decrypt_inout_detached(
                &self.0.nonces[i].into(),
                &self.0.aad,
                buffer.into(),
                &(*tag).into(),
            )
            .is_ok()
    }
}

struct Keyed<C> {
    ciphers: Vec<C>,
    nonces: Vec<[u8; 12]>,
    aad: [u8; AAD_BYTES],
}

macro_rules! ours_keyed {
    ($ty:ty) => {
        impl Aead for Keyed<$ty> {
            fn seal(&self, i: usize, buffer: &mut [u8]) -> Tag {
                self.ciphers[i]
                    .seal_in_place_detached(&self.nonces[i], &self.aad, buffer)
                    .expect("the message fits")
            }

            fn open(&self, i: usize, buffer: &mut [u8], tag: &Tag) -> bool {
                self.ciphers[i]
                    .open_in_place_detached(&self.nonces[i], &self.aad, buffer, tag)
                    .is_ok()
            }
        }
    };
}

ours_keyed!(ChaCha20Poly1305);
ours_keyed!(Aes128Gcm);
ours_keyed!(Aes256Gcm);
ours_keyed!(Aes256GcmSiv);

macro_rules! theirs_keyed {
    ($ty:ty) => {
        impl Aead for Keyed<$ty> {
            fn seal(&self, i: usize, buffer: &mut [u8]) -> Tag {
                self.ciphers[i]
                    .encrypt_inout_detached(&self.nonces[i].into(), &self.aad, buffer.into())
                    .expect("the message fits")
                    .into()
            }

            fn open(&self, i: usize, buffer: &mut [u8], tag: &Tag) -> bool {
                self.ciphers[i]
                    .decrypt_inout_detached(
                        &self.nonces[i].into(),
                        &self.aad,
                        buffer.into(),
                        &(*tag).into(),
                    )
                    .is_ok()
            }
        }
    };
}

theirs_keyed!(chacha20poly1305::ChaCha20Poly1305);
theirs_keyed!(rustcrypto_aes_gcm::Aes128Gcm);
theirs_keyed!(rustcrypto_aes_gcm::Aes256Gcm);
theirs_keyed!(rustcrypto_aes_gcm_siv::Aes256GcmSiv);

macro_rules! ring_keyed {
    ($aead:ident, $open:ident) => {
        impl Aead for Keyed<$aead::aead::LessSafeKey> {
            fn seal(&self, i: usize, buffer: &mut [u8]) -> Tag {
                let tag = self.ciphers[i]
                    .seal_in_place_separate_tag(
                        $aead::aead::Nonce::assume_unique_for_key(self.nonces[i]),
                        $aead::aead::Aad::from(&self.aad),
                        buffer,
                    )
                    .expect("the message fits");
                tag.as_ref().try_into().expect("16 octets")
            }

            fn open(&self, i: usize, buffer: &mut [u8], tag: &Tag) -> bool {
                $open(
                    &self.ciphers[i],
                    $aead::aead::Nonce::assume_unique_for_key(self.nonces[i]),
                    $aead::aead::Aad::from(&self.aad),
                    tag,
                    buffer,
                )
            }
        }
    };
}

fn ring_open(
    key: &ring::aead::LessSafeKey,
    nonce: ring::aead::Nonce,
    aad: ring::aead::Aad<&[u8; AAD_BYTES]>,
    tag: &Tag,
    buffer: &mut [u8],
) -> bool {
    key.open_in_place_separate_tag(nonce, aad, ring::aead::Tag::from(*tag), buffer, 0..)
        .is_ok()
}

fn awslc_open(
    key: &aws_lc_rs::aead::LessSafeKey,
    nonce: aws_lc_rs::aead::Nonce,
    aad: aws_lc_rs::aead::Aad<&[u8; AAD_BYTES]>,
    tag: &Tag,
    buffer: &mut [u8],
) -> bool {
    key.open_in_place_separate_tag(nonce, aad, tag, buffer)
        .is_ok()
}

ring_keyed!(ring, ring_open);
ring_keyed!(aws_lc_rs, awslc_open);

fn ring_key(algorithm: &'static ring::aead::Algorithm, key: &[u8]) -> ring::aead::LessSafeKey {
    ring::aead::LessSafeKey::new(ring::aead::UnboundKey::new(algorithm, key).expect("a key"))
}

fn awslc_key(
    algorithm: &'static aws_lc_rs::aead::Algorithm,
    key: &[u8],
) -> aws_lc_rs::aead::LessSafeKey {
    aws_lc_rs::aead::LessSafeKey::new(
        aws_lc_rs::aead::UnboundKey::new(algorithm, key).expect("a key"),
    )
}

fn keyed<C>(inputs: &Inputs, new: impl Fn(usize) -> C) -> Keyed<C> {
    Keyed {
        ciphers: (0..POOL).map(new).collect(),
        nonces: (0..POOL).map(|i| inputs.nonce12(i)).collect(),
        aad: inputs.aad,
    }
}

fn run_aead(aead: &dyn Aead, call: &str, inputs: &Inputs, iterations: u64) -> Option<()> {
    let len = inputs.message.len();
    let mut buffer = vec![0u8; len];
    let sealed: Vec<(Vec<u8>, Tag)> = (0..POOL)
        .map(|i| {
            let mut text = inputs.message.clone();
            let tag = aead.seal(i, &mut text);
            (text, tag)
        })
        .collect();
    for n in 0..iterations {
        let i = usize::try_from(n).expect("iterations fit usize") % POOL;
        match call {
            "seal" => {
                buffer.copy_from_slice(&inputs.message);
                black_box(aead.seal(i, black_box(&mut buffer)));
            }
            "open" => {
                buffer.copy_from_slice(&sealed[i].0);
                assert!(aead.open(i, black_box(&mut buffer), &sealed[i].1));
            }
            "reject" => {
                buffer.copy_from_slice(&sealed[i].0);
                let other = &sealed[(i + 1) % POOL].1;
                assert!(!aead.open(i, black_box(&mut buffer), other));
            }
            _ => return None,
        }
    }
    black_box(&buffer);
    Some(())
}

fn aead<'a>(imp: &str, name: &str, inputs: &'a Inputs) -> Option<Box<dyn Aead + 'a>> {
    let aead: Box<dyn Aead + 'a> = match (imp, name) {
        ("ours" | "portable", "xchacha") => Box::new(OursX(inputs)),
        ("rustcrypto", "xchacha") => Box::new(TheirsX(inputs)),
        ("ours" | "portable", "chacha") => {
            Box::new(keyed(inputs, |i| ChaCha20Poly1305::new(&inputs.keys[i])))
        }
        ("rustcrypto", "chacha") => Box::new(keyed(inputs, |i| {
            chacha20poly1305::ChaCha20Poly1305::new(&inputs.keys[i].into())
        })),
        ("ring", "chacha") => Box::new(keyed(inputs, |i| {
            ring_key(&ring::aead::CHACHA20_POLY1305, &inputs.keys[i])
        })),
        ("awslc", "chacha") => Box::new(keyed(inputs, |i| {
            awslc_key(&aws_lc_rs::aead::CHACHA20_POLY1305, &inputs.keys[i])
        })),
        ("ours", "aes128gcm") => Box::new(keyed(inputs, |i| Aes128Gcm::new(&inputs.key16(i)))),
        ("portable", "aes128gcm") => {
            Box::new(keyed(inputs, |i| Aes128Gcm::new_portable(&inputs.key16(i))))
        }
        ("rustcrypto", "aes128gcm") => Box::new(keyed(inputs, |i| {
            rustcrypto_aes_gcm::Aes128Gcm::new(&inputs.key16(i).into())
        })),
        ("ours", "aes256gcm") => Box::new(keyed(inputs, |i| Aes256Gcm::new(&inputs.keys[i]))),
        ("portable", "aes256gcm") => {
            Box::new(keyed(inputs, |i| Aes256Gcm::new_portable(&inputs.keys[i])))
        }
        ("rustcrypto", "aes256gcm") => Box::new(keyed(inputs, |i| {
            rustcrypto_aes_gcm::Aes256Gcm::new(&inputs.keys[i].into())
        })),
        ("ours", "aes256gcmsiv") => {
            Box::new(keyed(inputs, |i| Aes256GcmSiv::new(&inputs.keys[i])))
        }
        ("portable", "aes256gcmsiv") => {
            Box::new(keyed(inputs, |i| Aes256GcmSiv::new_portable(&inputs.keys[i])))
        }
        ("rustcrypto", "aes256gcmsiv") => Box::new(keyed(inputs, |i| {
            rustcrypto_aes_gcm_siv::Aes256GcmSiv::new(&inputs.keys[i].into())
        })),
        ("ring", "aes128gcm") => Box::new(keyed(inputs, |i| {
            ring_key(&ring::aead::AES_128_GCM, &inputs.key16(i))
        })),
        ("ring", "aes256gcm") => Box::new(keyed(inputs, |i| {
            ring_key(&ring::aead::AES_256_GCM, &inputs.keys[i])
        })),
        ("awslc", "aes128gcm") => Box::new(keyed(inputs, |i| {
            awslc_key(&aws_lc_rs::aead::AES_128_GCM, &inputs.key16(i))
        })),
        ("awslc", "aes256gcm") => Box::new(keyed(inputs, |i| {
            awslc_key(&aws_lc_rs::aead::AES_256_GCM, &inputs.keys[i])
        })),
        _ => return None,
    };
    Some(aead)
}

fn key_setup(imp: &str, name: &str, inputs: &Inputs, iterations: u64) -> Option<()> {
    for n in 0..iterations {
        let i = usize::try_from(n).expect("iterations fit usize") % POOL;
        let (key16, key32) = (black_box(inputs.key16(i)), black_box(inputs.keys[i]));
        match (imp, name) {
            ("ours", "aes128gcm") => drop(black_box(Aes128Gcm::new(&key16))),
            ("portable", "aes128gcm") => drop(black_box(Aes128Gcm::new_portable(&key16))),
            ("rustcrypto", "aes128gcm") => {
                drop(black_box(rustcrypto_aes_gcm::Aes128Gcm::new(&key16.into())));
            }
            ("ours", "aes256gcm") => drop(black_box(Aes256Gcm::new(&key32))),
            ("portable", "aes256gcm") => drop(black_box(Aes256Gcm::new_portable(&key32))),
            ("rustcrypto", "aes256gcm") => {
                drop(black_box(rustcrypto_aes_gcm::Aes256Gcm::new(&key32.into())));
            }
            ("ring", "aes128gcm") => drop(black_box(ring_key(&ring::aead::AES_128_GCM, &key16))),
            ("ring", "aes256gcm") => drop(black_box(ring_key(&ring::aead::AES_256_GCM, &key32))),
            ("awslc", "aes128gcm") => {
                drop(black_box(awslc_key(&aws_lc_rs::aead::AES_128_GCM, &key16)));
            }
            ("awslc", "aes256gcm") => {
                drop(black_box(awslc_key(&aws_lc_rs::aead::AES_256_GCM, &key32)));
            }
            _ => return None,
        }
    }
    Some(())
}

fn poly1305(imp: &str, inputs: &Inputs, iterations: u64) -> Option<()> {
    use poly1305::universal_hash::KeyInit as _;
    for n in 0..iterations {
        let i = usize::try_from(n).expect("iterations fit usize") % POOL;
        let key = black_box(&inputs.keys[i]);
        match imp {
            "ours" | "portable" => {
                black_box(chacha20_poly1305::poly1305::mac(
                    key,
                    black_box(&inputs.message),
                ));
            }
            "rustcrypto" => {
                let mac = poly1305::Poly1305::new(&(*key).into());
                black_box(mac.compute_unpadded(black_box(&inputs.message)));
            }
            _ => return None,
        }
    }
    Some(())
}

fn chacha_parts(imp: &str, op: &str, inputs: &Inputs, iterations: u64) -> Option<()> {
    use chacha20::cipher::{KeyIvInit as _, StreamCipher as _, StreamCipherSeek as _};
    let mut buffer = inputs.message.clone();
    for n in 0..iterations {
        let i = usize::try_from(n).expect("iterations fit usize") % POOL;
        let key = black_box(&inputs.keys[i]);
        let nonce = black_box(&inputs.nonces[i]);
        let head: &[u8; 16] = nonce[..16].try_into().expect("16 octets");
        match (imp, op) {
            ("ours" | "portable", "hchacha") => {
                black_box(chacha20_poly1305::kat::hchacha20(key, head));
            }
            ("rustcrypto", "hchacha") => {
                black_box(chacha20::hchacha::<chacha20::R20>(
                    &(*key).into(),
                    &(*head).into(),
                ));
            }
            ("ours" | "portable", "chacha20") => {
                chacha20_poly1305::chacha20::apply_keystream(
                    key,
                    1,
                    &inputs.nonce12(i),
                    &mut buffer,
                )
                .expect("the message fits");
            }
            ("rustcrypto", "chacha20") => {
                let mut cipher = chacha20::ChaCha20::new(&(*key).into(), &inputs.nonce12(i).into());
                cipher.seek(64u32);
                cipher.apply_keystream(&mut buffer);
            }
            _ => return None,
        }
    }
    black_box(&buffer);
    Some(())
}

fn aes128_ctr(imp: &str, inputs: &Inputs, iterations: u64) -> Option<()> {
    use ctr::cipher::{KeyIvInit as _, StreamCipher as _};
    let mut buffer = inputs.message.clone();
    for n in 0..iterations {
        let i = usize::try_from(n).expect("iterations fit usize") % POOL;
        let key = black_box(inputs.key16(i));
        let iv: [u8; 16] = black_box(inputs.nonces[i][..16].try_into().expect("16 octets"));
        match imp {
            "ours" => aes_gcm::ctr::Aes128Ctr::new(&key, &iv).apply(&mut buffer),
            "rustcrypto" => ctr::Ctr128BE::<aes::Aes128>::new(&key.into(), &iv.into())
                .apply_keystream(&mut buffer),
            _ => return None,
        }
    }
    black_box(&buffer);
    Some(())
}

fn aes128_ctr_stream(imp: &str, inputs: &Inputs, iterations: u64) -> Option<()> {
    use ctr::cipher::{KeyIvInit as _, StreamCipher as _};
    let iv = |i: usize| -> [u8; 16] { inputs.nonces[i][..16].try_into().expect("16 octets") };
    let mut buffer = inputs.message.clone();
    match imp {
        "ours" => {
            let mut ciphers: Vec<_> = (0..POOL)
                .map(|i| aes_gcm::ctr::Aes128Ctr::new(&inputs.key16(i), &iv(i)))
                .collect();
            for n in 0..iterations {
                let i = usize::try_from(n).expect("iterations fit usize") % POOL;
                ciphers[i].apply(black_box(&mut buffer));
            }
        }
        "rustcrypto" => {
            let mut ciphers: Vec<_> = (0..POOL)
                .map(|i| ctr::Ctr128BE::<aes::Aes128>::new(&inputs.key16(i).into(), &iv(i).into()))
                .collect();
            for n in 0..iterations {
                let i = usize::try_from(n).expect("iterations fit usize") % POOL;
                ciphers[i].apply_keystream(black_box(&mut buffer));
            }
        }
        _ => return None,
    }
    black_box(&buffer);
    Some(())
}

fn run(imp: &str, op: &str, iterations: u64) -> Option<()> {
    let parts: Vec<&str> = op.split('-').collect();
    match parts.as_slice() {
        [name, "key"] => key_setup(imp, name, &Inputs::new(0), iterations),
        ["hchacha"] => chacha_parts(imp, "hchacha", &Inputs::new(0), iterations),
        ["chacha20", len] => {
            let len: usize = len.parse().ok().filter(|&len| len <= MAX_LEN)?;
            chacha_parts(imp, "chacha20", &Inputs::new(len), iterations)
        }
        ["aes128ctr", len] => {
            let len: usize = len.parse().ok().filter(|&len| len <= MAX_LEN)?;
            aes128_ctr(imp, &Inputs::new(len), iterations)
        }
        ["aes128ctr", "stream", len] => {
            let len: usize = len.parse().ok().filter(|&len| len <= MAX_LEN)?;
            aes128_ctr_stream(imp, &Inputs::new(len), iterations)
        }
        ["poly1305", len] => {
            let len: usize = len.parse().ok().filter(|&len| len <= MAX_LEN)?;
            poly1305(imp, &Inputs::new(len), iterations)
        }
        [name, call, len] => {
            let len: usize = len.parse().ok().filter(|&len| len <= MAX_LEN)?;
            let inputs = Inputs::new(len);
            let aead = aead(imp, name, &inputs)?;
            run_aead(aead.as_ref(), call, &inputs, iterations)
        }
        _ => None,
    }
}

fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [imp, op, iterations] = args.as_slice() else {
        eprintln!("{USAGE}");
        return std::process::ExitCode::FAILURE;
    };
    let Ok(iterations) = iterations.parse::<u64>() else {
        eprintln!("{USAGE}");
        return std::process::ExitCode::FAILURE;
    };
    let start = Instant::now();
    let (ran, allocations, bytes) = counting::count(|| run(imp, op, iterations));
    let elapsed = start.elapsed().as_nanos();
    if ran.is_none() {
        eprintln!("ops: {imp} has no operation {op}");
        return std::process::ExitCode::FAILURE;
    }
    let per_op = |total: u128| total / u128::from(iterations.max(1));
    println!("wall_ns_per_op {}", per_op(elapsed));
    println!("heap_allocations {allocations}");
    println!("heap_bytes {bytes}");
    std::process::ExitCode::SUCCESS
}
