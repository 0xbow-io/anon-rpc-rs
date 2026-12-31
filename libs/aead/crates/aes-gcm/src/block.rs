use ct_wipe::Wipe;

use crate::aes::Block;
use crate::aes::bitsliced::{self, Slices};
#[cfg(any(
    feature = "kat",
    not(all(
        any(target_arch = "aarch64", target_arch = "x86_64"),
        target_feature = "aes"
    ))
))]
use crate::aes::inverse;
use crate::aes::{self, Aes, MAX_ROUND_KEYS};

pub const AES128_KEY_LEN: usize = 16;
pub const AES256_KEY_LEN: usize = 32;
pub const BLOCK_LEN: usize = 16;
const AES128_ROUNDS: usize = 10;
const AES256_ROUNDS: usize = 14;
const SIV_BATCH: usize = 4;
const SIV_STEP: u32 = 4;
const _: () = assert!(
    SIV_STEP as usize == SIV_BATCH,
    "the counter step is the batch"
);

pub struct Aes128Enc(Aes);

impl Aes128Enc {
    pub fn new(key: &[u8; AES128_KEY_LEN]) -> Self {
        Self(Aes::new(key, aes::Backend::detect()))
    }

    #[cfg(feature = "kat")]
    #[doc(hidden)]
    pub fn portable(key: &[u8; AES128_KEY_LEN]) -> Self {
        Self(Aes::new(key, aes::Backend::Portable))
    }

    pub fn encrypt(&self, octets: &mut [u8; BLOCK_LEN]) {
        self.0.encrypt1(octets);
    }
}

pub struct Aes256Enc {
    keys: [Block; MAX_ROUND_KEYS],
    backend: aes::Backend,
}

impl Aes256Enc {
    pub fn new(key: &[u8; AES256_KEY_LEN]) -> Self {
        Self::keyed(key, aes::Backend::detect())
    }

    #[cfg(feature = "kat")]
    #[doc(hidden)]
    pub fn portable(key: &[u8; AES256_KEY_LEN]) -> Self {
        Self::keyed(key, aes::Backend::Portable)
    }

    fn keyed(key: &[u8; AES256_KEY_LEN], backend: aes::Backend) -> Self {
        #[cfg(target_arch = "aarch64")]
        if backend == aes::Backend::Armv8 {
            return Self {
                keys: aes::armv8::expand(key),
                backend,
            };
        }
        let mut words = aes::key_expansion(key);
        let keys = aes::round_keys(&words);
        words.wipe();
        Self { keys, backend }
    }

    pub fn is_accelerated(&self) -> bool {
        self.backend != aes::Backend::Portable
    }

    pub fn encrypt(&self, octets: &mut [u8; BLOCK_LEN]) {
        #[cfg(target_arch = "aarch64")]
        if self.backend == aes::Backend::Armv8 {
            *octets = aes::armv8::encrypt_one(&self.keys, AES256_ROUNDS, octets);
            return;
        }
        let mut blocks = [*octets, [0; BLOCK_LEN], [0; BLOCK_LEN], [0; BLOCK_LEN]];
        self.encrypt4(&mut blocks);
        *octets = blocks[0];
        blocks.wipe();
    }

    pub fn encrypt4(&self, blocks: &mut [[u8; BLOCK_LEN]; SIV_BATCH]) {
        match self.backend {
            #[cfg(target_arch = "aarch64")]
            aes::Backend::Armv8 => aes::armv8::encrypt4(&self.keys, AES256_ROUNDS, blocks),
            #[cfg(target_arch = "x86_64")]
            aes::Backend::AesNi => aes::x86::encrypt4(&self.keys, AES256_ROUNDS, blocks),
            aes::Backend::Portable => {
                let mut sliced = sliced_keys(&self.keys);
                encrypt4_sliced(&sliced, blocks);
                sliced.wipe();
            }
        }
    }

    pub fn siv_ctr(&self, initial: &[u8; BLOCK_LEN], buffer: &mut [u8]) {
        match self.backend {
            #[cfg(target_arch = "aarch64")]
            aes::Backend::Armv8 => aes::armv8::siv_ctr(&self.keys, AES256_ROUNDS, initial, buffer),
            #[cfg(target_arch = "x86_64")]
            aes::Backend::AesNi => siv_ctr_with(initial, buffer, Lanes::AesNi(&self.keys)),
            aes::Backend::Portable => {
                let mut sliced = sliced_keys(&self.keys);
                siv_ctr_with(initial, buffer, Lanes::Sliced(&sliced));
                sliced.wipe();
            }
        }
    }
}

impl Drop for Aes256Enc {
    fn drop(&mut self) {
        self.keys.wipe();
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "`i` stays below `MAX_ROUND_KEYS`, the length of both arrays"
)]
fn sliced_keys(keys: &[Block; MAX_ROUND_KEYS]) -> [Slices; MAX_ROUND_KEYS] {
    let mut sliced = [[0u64; 8]; MAX_ROUND_KEYS];
    let mut i = 0;
    // Bound: `MAX_ROUND_KEYS` round keys.
    while i < MAX_ROUND_KEYS {
        sliced[i] = bitsliced::pack(&[keys[i], keys[i], keys[i], keys[i]]);
        i += 1;
    }
    sliced
}

fn encrypt4_sliced(sliced: &[Slices; MAX_ROUND_KEYS], blocks: &mut [[u8; BLOCK_LEN]; SIV_BATCH]) {
    let mut q = bitsliced::pack(blocks);
    bitsliced::encrypt(sliced, AES256_ROUNDS, &mut q);
    let mut out = bitsliced::unpack(&q);
    *blocks = out;
    out.wipe();
    q.wipe();
}

#[derive(Clone, Copy)]
enum Lanes<'a> {
    #[cfg(target_arch = "x86_64")]
    AesNi(&'a [Block; MAX_ROUND_KEYS]),
    Sliced(&'a [Slices; MAX_ROUND_KEYS]),
}

impl Lanes<'_> {
    fn encrypt4(self, blocks: &mut [[u8; BLOCK_LEN]; SIV_BATCH]) {
        match self {
            #[cfg(target_arch = "x86_64")]
            Lanes::AesNi(keys) => aes::x86::encrypt4(keys, AES256_ROUNDS, blocks),
            Lanes::Sliced(sliced) => encrypt4_sliced(sliced, blocks),
        }
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "`offset` stays below `len`, each chunk ends at most a block past it and no \
              further than `len`, and `k` stays below `SIV_BATCH`"
)]
fn siv_ctr_with(initial: &[u8; BLOCK_LEN], buffer: &mut [u8], lanes: Lanes<'_>) {
    let first = u32::from_le_bytes([initial[0], initial[1], initial[2], initial[3]]);
    let len = buffer.len();
    let mut offset = 0;
    let mut n = 0u32;
    // Bound: `SIV_BATCH` blocks per iteration, at most `ceil(len / 64)` iterations.
    while offset < len {
        let mut blocks = [*initial; SIV_BATCH];
        let mut k = 0;
        let mut step = 0u32;
        // Bound: `SIV_BATCH` blocks.
        while k < SIV_BATCH {
            let counter = first.wrapping_add(n).wrapping_add(step);
            blocks[k][..4].copy_from_slice(&counter.to_le_bytes());
            k += 1;
            step += 1;
        }
        lanes.encrypt4(&mut blocks);
        k = 0;
        // Bound: at most `SIV_BATCH` blocks.
        while k < SIV_BATCH && offset < len {
            let end = len.min(offset + BLOCK_LEN);
            let mut i = 0;
            // Bound: at most `BLOCK_LEN` octets.
            while offset + i < end {
                buffer[offset + i] ^= blocks[k][i];
                i += 1;
            }
            offset = end;
            k += 1;
        }
        blocks.wipe();
        n = n.wrapping_add(SIV_STEP);
    }
}

pub struct Aes128Dec(Inverse);

#[cfg_attr(
    all(
        any(target_arch = "aarch64", target_arch = "x86_64"),
        any(feature = "kat", not(target_feature = "aes"))
    ),
    expect(
        clippy::large_enum_variant,
        reason = "a box needs `alloc`, which the block cipher doesn't"
    )
)]
enum Inverse {
    #[cfg(target_arch = "aarch64")]
    Armv8([[u8; BLOCK_LEN]; AES128_ROUNDS + 1]),
    #[cfg(target_arch = "x86_64")]
    AesNi([Block; AES128_ROUNDS + 1]),
    #[cfg(any(
        feature = "kat",
        not(all(
            any(target_arch = "aarch64", target_arch = "x86_64"),
            target_feature = "aes"
        ))
    ))]
    Portable([Slices; MAX_ROUND_KEYS]),
}

impl Aes128Dec {
    pub fn new(key: &[u8; AES128_KEY_LEN]) -> Self {
        Self(Inverse::detect(key))
    }

    #[cfg(feature = "kat")]
    #[doc(hidden)]
    pub fn portable(key: &[u8; AES128_KEY_LEN]) -> Self {
        Self(Inverse::Portable(aes::sliced_schedule(key, AES128_ROUNDS)))
    }

    #[inline]
    pub fn decrypt(&self, octets: &mut [u8; BLOCK_LEN]) {
        match &self.0 {
            #[cfg(target_arch = "aarch64")]
            Inverse::Armv8(inverse) => aes::armv8::decrypt_one(inverse, AES128_ROUNDS, octets),
            #[cfg(target_arch = "x86_64")]
            Inverse::AesNi(inverse) => aes::x86::decrypt_one(inverse, AES128_ROUNDS, octets),
            #[cfg(any(
                feature = "kat",
                not(all(
                    any(target_arch = "aarch64", target_arch = "x86_64"),
                    target_feature = "aes"
                ))
            ))]
            Inverse::Portable(sliced) => decrypt_sliced(sliced, octets),
        }
    }
}

impl Inverse {
    #[cfg(all(target_arch = "aarch64", target_feature = "aes", not(feature = "kat")))]
    fn detect(key: &[u8; AES128_KEY_LEN]) -> Self {
        Self::armv8(key)
    }

    #[cfg(all(target_arch = "x86_64", target_feature = "aes", not(feature = "kat")))]
    fn detect(key: &[u8; AES128_KEY_LEN]) -> Self {
        Self::aes_ni(key)
    }

    #[cfg(any(
        feature = "kat",
        not(all(
            any(target_arch = "aarch64", target_arch = "x86_64"),
            target_feature = "aes"
        ))
    ))]
    fn detect(key: &[u8; AES128_KEY_LEN]) -> Self {
        match aes::Backend::detect() {
            #[cfg(target_arch = "aarch64")]
            aes::Backend::Armv8 => Self::armv8(key),
            #[cfg(target_arch = "x86_64")]
            aes::Backend::AesNi => Self::aes_ni(key),
            aes::Backend::Portable => Self::Portable(aes::sliced_schedule(key, AES128_ROUNDS)),
        }
    }

    #[cfg(target_arch = "aarch64")]
    fn armv8(key: &[u8; AES128_KEY_LEN]) -> Self {
        let mut forward = aes::armv8::expand(key);
        let mut inverse = aes::armv8::invert(&forward, AES128_ROUNDS);
        forward.wipe();
        let kept = Self::Armv8(first_keys(&inverse));
        inverse.wipe();
        kept
    }

    #[cfg(target_arch = "x86_64")]
    fn aes_ni(key: &[u8; AES128_KEY_LEN]) -> Self {
        let mut words = aes::key_expansion(key);
        let mut forward = aes::round_keys(&words);
        words.wipe();
        let mut inverse = aes::x86::invert(&forward, AES128_ROUNDS);
        forward.wipe();
        let kept = Self::AesNi(first_keys(&inverse));
        inverse.wipe();
        kept
    }
}

#[cfg(any(
    feature = "kat",
    not(all(
        any(target_arch = "aarch64", target_arch = "x86_64"),
        target_feature = "aes"
    ))
))]
fn decrypt_sliced(sliced: &[Slices; MAX_ROUND_KEYS], octets: &mut [u8; BLOCK_LEN]) {
    let mut q = bitsliced::pack(&[*octets, [0; BLOCK_LEN], [0; BLOCK_LEN], [0; BLOCK_LEN]]);
    inverse::decrypt(sliced, AES128_ROUNDS, &mut q);
    let [first, second, third, fourth] = bitsliced::unpack(&q);
    *octets = first;
    let mut rest = [second, third, fourth];
    rest.wipe();
    q.wipe();
}

#[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
#[expect(
    clippy::indexing_slicing,
    reason = "`i` stays below `AES128_ROUNDS + 1`, which is below `MAX_ROUND_KEYS`"
)]
fn first_keys<T: Copy + Default>(keys: &[T; MAX_ROUND_KEYS]) -> [T; AES128_ROUNDS + 1] {
    let mut kept = [T::default(); AES128_ROUNDS + 1];
    let mut i = 0;
    // Bound: `AES128_ROUNDS + 1` round keys.
    while i < AES128_ROUNDS + 1 {
        kept[i] = keys[i];
        i += 1;
    }
    kept
}

impl Drop for Aes128Dec {
    fn drop(&mut self) {
        match &mut self.0 {
            #[cfg(target_arch = "aarch64")]
            Inverse::Armv8(inverse) => inverse.wipe(),
            #[cfg(target_arch = "x86_64")]
            Inverse::AesNi(inverse) => inverse.wipe(),
            #[cfg(any(
                feature = "kat",
                not(all(
                    any(target_arch = "aarch64", target_arch = "x86_64"),
                    target_feature = "aes"
                ))
            ))]
            Inverse::Portable(sliced) => sliced.wipe(),
        }
    }
}
