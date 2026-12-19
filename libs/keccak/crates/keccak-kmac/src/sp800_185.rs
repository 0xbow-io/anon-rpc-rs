#![forbid(unsafe_code)]

use crate::fips202::{SHAKE128_RATE, SHAKE256_RATE};
use crate::sponge::{Absorbing, Domain, Squeezing};

const ENCODE_MAX: usize = 17;
const VALUE_BYTES: usize = 16;

const KMAC_NAME: &[u8] = b"KMAC";

pub(crate) struct Encoded {
    bytes: [u8; ENCODE_MAX],
    len: usize,
}

impl Encoded {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `Sp800185.as_slice_spec` proves the range in bounds for both encoders"
    )]
    pub(crate) fn as_slice(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

#[inline]
fn byte_len(x: u128) -> usize {
    let mut n = 1;
    // Bound: the 16 bytes of a `u128`.
    while n < VALUE_BYTES && (x >> (8 * n)) != 0 {
        n += 1;
    }
    n
}

#[inline]
#[expect(
    clippy::cast_possible_truncation,
    reason = "n is at most VALUE_BYTES, 16"
)]
fn count_byte(n: usize) -> u8 {
    assert!(n <= VALUE_BYTES, "a count of value bytes");
    n as u8
}

#[inline]
pub(crate) fn left_encode(x: u128) -> Encoded {
    let n = byte_len(x);
    let value = (x << (8 * (VALUE_BYTES - n))).to_be_bytes();
    let mut bytes = [0u8; ENCODE_MAX];
    bytes[0] = count_byte(n);
    bytes[1..].copy_from_slice(&value);
    Encoded { bytes, len: n + 1 }
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `Sp800185.right_encode_spec` proves every index in range"
)]
pub(crate) fn right_encode(x: u128) -> Encoded {
    let n = byte_len(x);
    let value = (x << (8 * (VALUE_BYTES - n))).to_be_bytes();
    let mut bytes = [0u8; ENCODE_MAX];
    bytes[..VALUE_BYTES].copy_from_slice(&value);
    bytes[n] = count_byte(n);
    Encoded { bytes, len: n + 1 }
}

#[inline]
pub(crate) fn bit_len(bytes: usize) -> u128 {
    (bytes as u128) * 8
}

#[inline]
fn absorb_encoded_string<const RATE: usize>(absorbing: &mut Absorbing<RATE>, s: &[u8]) {
    absorbing.absorb(left_encode(bit_len(s.len())).as_slice());
    absorbing.absorb(s);
}

const HEADER_MAX: usize = 2 + ENCODE_MAX;

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `Sp800185.absorb_bytepad_spec` proves every range in bounds"
)]
fn absorb_bytepad<const RATE: usize>(absorbing: &mut Absorbing<RATE>, a: &[u8], b: Option<&[u8]>) {
    let rate = left_encode(RATE as u128);
    let a_len = left_encode(bit_len(a.len()));
    let mut header = [0u8; HEADER_MAX];
    let rate_len = rate.as_slice().len();
    let a_len_len = a_len.as_slice().len();
    assert!(rate_len == 2, "a rate below 256 encodes in 2 bytes");
    header[..2].copy_from_slice(rate.as_slice());
    header[2..].copy_from_slice(&a_len.bytes);
    absorbing.absorb(&header[..2 + a_len_len]);
    absorbing.absorb(a);
    if let Some(b) = b {
        absorb_encoded_string(absorbing, b);
    }
    absorbing.core_mut().zero_pad_block();
}

#[inline]
fn cshake_sponge<const RATE: usize>(
    name: &[u8],
    customization: &[u8],
) -> (Absorbing<RATE>, Domain) {
    let mut absorbing = Absorbing::new();
    if name.is_empty() && customization.is_empty() {
        return (absorbing, Domain::SHAKE);
    }
    absorb_bytepad(&mut absorbing, name, Some(customization));
    (absorbing, Domain::CSHAKE)
}

#[expect(
    clippy::cast_possible_truncation,
    reason = "the assertion bounds rate below 256"
)]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `Sp800185.prefix_lane_spec` proves every index in range"
)]
const fn kmac_prefix_lane(rate: usize) -> u64 {
    assert!(rate < 256, "a rate below 256 encodes in 2 bytes");
    assert!(
        KMAC_NAME.len() == 4,
        "\"KMAC\" encodes as left_encode(32) and 4 bytes"
    );
    u64::from_le_bytes([
        1,
        rate as u8,
        1,
        32,
        KMAC_NAME[0],
        KMAC_NAME[1],
        KMAC_NAME[2],
        KMAC_NAME[3],
    ])
}

#[inline]
fn kmac_start<const RATE: usize>(
    absorbing: &mut Absorbing<RATE>,
    key: &[u8],
    customization: &[u8],
) {
    let core = absorbing.core_mut();
    core.lanes[0] = const { kmac_prefix_lane(RATE) };
    core.pos = 8;
    absorb_encoded_string(absorbing, customization);
    absorbing.core_mut().zero_pad_block();
    absorb_bytepad(absorbing, key, None);
}

macro_rules! cshake {
    ($name:ident, $reader:ident, $fun:ident, $rate:expr, $doc:literal) => {
        #[doc = concat!("An incremental ", $doc, " absorber.")]
        #[derive(Clone)]
        pub struct $name {
            absorbing: Absorbing<{ $rate }>,
            domain: Domain,
        }

        #[doc = concat!("The output stream of ", $doc, ".")]
        pub type $reader = Squeezing<{ $rate }>;

        impl $name {
            #[doc = concat!(
                "An absorber for the function name `function_name` and customization string ",
                "`customization`. With both empty it is SHAKE."
            )]
            #[inline]
            pub fn new(function_name: &[u8], customization: &[u8]) -> Self {
                let (absorbing, domain) = cshake_sponge(function_name, customization);
                crate::wipe::wipe_frames();
                Self { absorbing, domain }
            }

            #[inline]
            pub fn update(&mut self, data: &[u8]) {
                self.absorbing.absorb(data);
            }

            #[inline]
            pub fn finalize(self) -> $reader {
                self.absorbing.finalize(self.domain)
            }
        }

        #[doc = concat!(
            "Writes the first `out.len()` bytes of ", $doc,
            " of `data` with function name `function_name` and customization `customization`."
        )]
        #[inline]
        pub fn $fun(data: &[u8], function_name: &[u8], customization: &[u8], out: &mut [u8]) {
            let (mut absorbing, domain) = cshake_sponge::<{ $rate }>(function_name, customization);
            absorbing.absorb(data);
            let core = absorbing.core_mut();
            core.pad($rate, domain);
            core.squeeze($rate, out);
            crate::wipe::wipe_frames();
        }
    };
}

cshake!(
    CShake128,
    CShake128Reader,
    cshake128,
    SHAKE128_RATE,
    "cSHAKE128"
);
cshake!(
    CShake256,
    CShake256Reader,
    cshake256,
    SHAKE256_RATE,
    "cSHAKE256"
);

macro_rules! kmac {
    ($name:ident, $reader:ident, $fun:ident, $xof:ident, $rate:expr, $doc:literal) => {
        #[doc = concat!(
            "An incremental ", $doc, " and ", $doc, "XOF absorber, keyed at creation."
        )]
        #[derive(Clone)]
        pub struct $name(Absorbing<{ $rate }>);

        #[doc = concat!("The output stream of ", $doc, "XOF.")]
        pub type $reader = Squeezing<{ $rate }>;

        impl $name {
            #[inline]
            pub fn new(key: &[u8], customization: &[u8]) -> Self {
                let mut mac = Self(Absorbing::new());
                kmac_start(&mut mac.0, key, customization);
                crate::wipe::wipe_frames();
                mac
            }

            #[inline]
            pub fn update(&mut self, data: &[u8]) {
                self.0.absorb(data);
            }

            #[doc = concat!(
                "Writes ", $doc, " with output length `L = 8 * out.len()` bits into `out`: ",
                "the output depends on `L`."
            )]
            #[inline]
            pub fn finalize_into(mut self, out: &mut [u8]) {
                self.squeeze_into(out);
                crate::wipe::wipe_frames();
            }

            #[inline]
            fn squeeze_into(&mut self, out: &mut [u8]) {
                self.0.absorb(right_encode(bit_len(out.len())).as_slice());
                let core = self.0.core_mut();
                core.pad($rate, Domain::CSHAKE);
                core.squeeze($rate, out);
            }

            #[inline]
            fn squeeze_xof_into(&mut self, out: &mut [u8]) {
                self.0.absorb(right_encode(0).as_slice());
                let core = self.0.core_mut();
                core.pad($rate, Domain::CSHAKE);
                core.squeeze($rate, out);
            }

            #[doc = concat!("Ends the message and returns the ", $doc, "XOF output stream (L = 0).")]
            #[inline]
            pub fn finalize_xof(mut self) -> $reader {
                self.0.absorb(right_encode(0).as_slice());
                self.0.finalize(Domain::CSHAKE)
            }
        }

        #[doc = concat!(
            "Writes ", $doc, "(`key`, `data`, 8 * `out.len()`, `customization`) into `out`."
        )]
        #[inline]
        pub fn $fun(key: &[u8], data: &[u8], customization: &[u8], out: &mut [u8]) {
            let mut mac = $name(Absorbing::new());
            kmac_start(&mut mac.0, key, customization);
            mac.update(data);
            mac.squeeze_into(out);
            crate::wipe::wipe_frames();
        }

        #[doc = concat!(
            "Writes the first `out.len()` bytes of ", $doc,
            "XOF(`key`, `data`, `customization`) into `out`."
        )]
        #[inline]
        pub fn $xof(key: &[u8], data: &[u8], customization: &[u8], out: &mut [u8]) {
            let mut mac = $name(Absorbing::new());
            kmac_start(&mut mac.0, key, customization);
            mac.update(data);
            mac.squeeze_xof_into(out);
            crate::wipe::wipe_frames();
        }
    };
}

kmac!(
    Kmac128,
    Kmac128Reader,
    kmac128,
    kmacxof128,
    SHAKE128_RATE,
    "KMAC128"
);
kmac!(
    Kmac256,
    Kmac256Reader,
    kmac256,
    kmacxof256,
    SHAKE256_RATE,
    "KMAC256"
);
