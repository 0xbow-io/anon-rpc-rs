#![forbid(unsafe_code)]

use crate::node::keccak256_64;
use crate::sponge::{Absorbing, Domain, Squeezing, hash_fixed, hash_one_block};

pub const SHA3_224_RATE: usize = 144;
pub const SHA3_256_RATE: usize = 136;
pub const SHA3_384_RATE: usize = 104;
pub const SHA3_512_RATE: usize = 72;
pub const SHAKE128_RATE: usize = 168;
pub const SHAKE256_RATE: usize = 136;

macro_rules! fixed_hash {
    ($name:ident, $fun:ident, $rate:expr, $out:expr, $domain:expr, $doc:literal $(, node $node:literal)?) => {
        #[doc = concat!("An incremental ", $doc, " hasher.")]
        #[derive(Clone, Default)]
        pub struct $name(Absorbing<{ $rate }>);

        impl $name {
            pub const fn new() -> Self {
                Self(Absorbing::new())
            }

            #[inline]
            pub fn update(&mut self, data: &[u8]) {
                self.0.absorb(data);
            }

            #[inline]
            pub fn finalize(self) -> [u8; $out] {
                let mut out = [0u8; $out];
                self.0.finalize_unwiped($domain).squeeze_unwiped(&mut out);
                crate::wipe::wipe_frames();
                out
            }
        }

        #[doc = concat!("The ", $doc, " digest of `data`.")]
        #[inline]
        pub fn $fun(data: &[u8]) -> [u8; $out] {
            $(
                if let Ok(block) = <&[u8; $node]>::try_from(data) {
                    let out = keccak256_64(block);
                    crate::wipe::wipe_node_frames();
                    return out;
                }
            )?
            if data.len() < $rate {
                let mut out = [0u8; $out];
                hash_one_block($rate, data, $domain, &mut out);
                crate::wipe::wipe_frames();
                return out;
            }
            let mut out = [0u8; $out];
            hash_fixed::<$rate>(data, $domain, &mut out);
            crate::wipe::wipe_frames();
            out
        }
    };
}

fixed_hash!(
    Sha3_224,
    sha3_224,
    SHA3_224_RATE,
    28,
    Domain::SHA3,
    "SHA3-224"
);
fixed_hash!(
    Sha3_256,
    sha3_256,
    SHA3_256_RATE,
    32,
    Domain::SHA3,
    "SHA3-256"
);
fixed_hash!(
    Sha3_384,
    sha3_384,
    SHA3_384_RATE,
    48,
    Domain::SHA3,
    "SHA3-384"
);
fixed_hash!(
    Sha3_512,
    sha3_512,
    SHA3_512_RATE,
    64,
    Domain::SHA3,
    "SHA3-512"
);
fixed_hash!(
    Keccak256,
    keccak256,
    SHA3_256_RATE,
    32,
    Domain::KECCAK,
    "Keccak-256",
    node 64
);

macro_rules! shake {
    ($name:ident, $reader:ident, $fun:ident, $rate:expr, $doc:literal) => {
        #[doc = concat!("An incremental ", $doc, " absorber.")]
        #[derive(Clone, Default)]
        pub struct $name(Absorbing<{ $rate }>);

        #[doc = concat!("The output stream of ", $doc, ".")]
        pub type $reader = Squeezing<{ $rate }>;

        impl $name {
            pub const fn new() -> Self {
                Self(Absorbing::new())
            }

            #[inline]
            pub fn update(&mut self, data: &[u8]) {
                self.0.absorb(data);
            }

            #[inline]
            pub fn finalize(self) -> $reader {
                self.0.finalize(Domain::SHAKE)
            }
        }

        #[doc = concat!("Writes the first `out.len()` bytes of ", $doc, " of `data` into `out`.")]
        #[inline]
        pub fn $fun(data: &[u8], out: &mut [u8]) {
            let mut absorbing = Absorbing::<{ $rate }>::new();
            absorbing.absorb_unwiped(data);
            let core = absorbing.core_mut();
            core.pad($rate, Domain::SHAKE);
            core.squeeze($rate, out);
            crate::wipe::wipe_frames();
        }
    };
}

shake!(
    Shake128,
    Shake128Reader,
    shake128,
    SHAKE128_RATE,
    "SHAKE128"
);
shake!(
    Shake256,
    Shake256Reader,
    shake256,
    SHAKE256_RATE,
    "SHAKE256"
);
