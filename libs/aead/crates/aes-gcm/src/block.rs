use ct_wipe::Wipe;

#[cfg(target_arch = "x86_64")]
use crate::aes::Block;
#[cfg(any(
    feature = "kat",
    not(all(
        any(target_arch = "aarch64", target_arch = "x86_64"),
        target_feature = "aes"
    ))
))]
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
pub const BLOCK_LEN: usize = 16;
const AES128_ROUNDS: usize = 10;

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
