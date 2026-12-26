use zeroize::Zeroize;

pub mod x2;

pub(crate) const RC: [u64; 24] = [
    0x0000_0000_0000_0001,
    0x0000_0000_0000_8082,
    0x8000_0000_0000_808a,
    0x8000_0000_8000_8000,
    0x0000_0000_0000_808b,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8009,
    0x0000_0000_0000_008a,
    0x0000_0000_0000_0088,
    0x0000_0000_8000_8009,
    0x0000_0000_8000_000a,
    0x0000_0000_8000_808b,
    0x8000_0000_0000_008b,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x0000_0000_0000_800a,
    0x8000_0000_8000_000a,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8008,
];

pub(crate) const RHO: [u32; 25] = [
    0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14,
];

#[cfg(target_arch = "aarch64")]
mod lazy;

#[inline]
pub fn keccak_f1600(state: &mut [u64; 25]) {
    #[cfg(target_arch = "aarch64")]
    lazy::keccak_f1600(state);
    #[cfg(not(target_arch = "aarch64"))]
    keccak_f1600_portable(state);
}

#[inline]
pub fn keccak_f1600_portable(state: &mut [u64; 25]) {
    let mut a = *state;
    for rc in RC {
        round(&mut a, rc);
    }
    *state = a;
}

#[inline]
#[expect(
    clippy::many_single_char_names,
    reason = "a, b, c and d are the names in FIPS 202"
)]
fn round(a: &mut [u64; 25], rc: u64) {
    let c = [
        a[0] ^ a[5] ^ a[10] ^ a[15] ^ a[20],
        a[1] ^ a[6] ^ a[11] ^ a[16] ^ a[21],
        a[2] ^ a[7] ^ a[12] ^ a[17] ^ a[22],
        a[3] ^ a[8] ^ a[13] ^ a[18] ^ a[23],
        a[4] ^ a[9] ^ a[14] ^ a[19] ^ a[24],
    ];
    let d = [
        c[4] ^ c[1].rotate_left(1),
        c[0] ^ c[2].rotate_left(1),
        c[1] ^ c[3].rotate_left(1),
        c[2] ^ c[4].rotate_left(1),
        c[3] ^ c[0].rotate_left(1),
    ];
    let b = [
        a[0] ^ d[0],
        (a[6] ^ d[1]).rotate_left(RHO[6]),
        (a[12] ^ d[2]).rotate_left(RHO[12]),
        (a[18] ^ d[3]).rotate_left(RHO[18]),
        (a[24] ^ d[4]).rotate_left(RHO[24]),
        (a[3] ^ d[3]).rotate_left(RHO[3]),
        (a[9] ^ d[4]).rotate_left(RHO[9]),
        (a[10] ^ d[0]).rotate_left(RHO[10]),
        (a[16] ^ d[1]).rotate_left(RHO[16]),
        (a[22] ^ d[2]).rotate_left(RHO[22]),
        (a[1] ^ d[1]).rotate_left(RHO[1]),
        (a[7] ^ d[2]).rotate_left(RHO[7]),
        (a[13] ^ d[3]).rotate_left(RHO[13]),
        (a[19] ^ d[4]).rotate_left(RHO[19]),
        (a[20] ^ d[0]).rotate_left(RHO[20]),
        (a[4] ^ d[4]).rotate_left(RHO[4]),
        (a[5] ^ d[0]).rotate_left(RHO[5]),
        (a[11] ^ d[1]).rotate_left(RHO[11]),
        (a[17] ^ d[2]).rotate_left(RHO[17]),
        (a[23] ^ d[3]).rotate_left(RHO[23]),
        (a[2] ^ d[2]).rotate_left(RHO[2]),
        (a[8] ^ d[3]).rotate_left(RHO[8]),
        (a[14] ^ d[4]).rotate_left(RHO[14]),
        (a[15] ^ d[0]).rotate_left(RHO[15]),
        (a[21] ^ d[1]).rotate_left(RHO[21]),
    ];
    for y in 0..5 {
        let r = 5 * y;
        a[r] = b[r] ^ (!b[r + 1] & b[r + 2]);
        a[r + 1] = b[r + 1] ^ (!b[r + 2] & b[r + 3]);
        a[r + 2] = b[r + 2] ^ (!b[r + 3] & b[r + 4]);
        a[r + 3] = b[r + 3] ^ (!b[r + 4] & b[r]);
        a[r + 4] = b[r + 4] ^ (!b[r] & b[r + 1]);
    }
    a[0] ^= rc;
}

#[inline]
pub(crate) fn xor_bytes(state: &mut [u64; 25], offset: usize, bytes: &[u8]) {
    let mut pos = offset;
    let mut rest = bytes;
    while !pos.is_multiple_of(8) {
        let Some((&byte, tail)) = rest.split_first() else {
            return;
        };
        state[pos / 8] ^= u64::from(byte) << (8 * (pos % 8));
        pos += 1;
        rest = tail;
    }
    let (lanes, remainder) = rest.as_chunks::<8>();
    for lane in lanes {
        state[pos / 8] ^= u64::from_le_bytes(*lane);
        pos += 8;
    }
    for &byte in remainder {
        state[pos / 8] ^= u64::from(byte) << (8 * (pos % 8));
        pos += 1;
    }
}

#[inline]
pub(crate) fn read_bytes(state: &[u64; 25], offset: usize, out: &mut [u8]) {
    let mut pos = offset;
    let mut rest: &mut [u8] = out;
    while !pos.is_multiple_of(8) {
        let Some((byte, tail)) = rest.split_first_mut() else {
            return;
        };
        *byte = state[pos / 8].to_le_bytes()[pos % 8];
        pos += 1;
        rest = tail;
    }
    let (lanes, remainder) = rest.as_chunks_mut::<8>();
    for lane in lanes {
        *lane = state[pos / 8].to_le_bytes();
        pos += 8;
    }
    for byte in remainder {
        *byte = state[pos / 8].to_le_bytes()[pos % 8];
        pos += 1;
    }
}

#[inline]
pub(crate) fn xor_padding(state: &mut [u64; 25], pos: usize, rate: usize, ds: u8) {
    state[pos / 8] ^= u64::from(ds) << (8 * (pos % 8));
    state[(rate - 1) / 8] ^= 0x80 << (8 * ((rate - 1) % 8));
}

#[derive(Clone)]
pub(crate) struct Sponge<const RATE: usize> {
    state: [u64; 25],
    pos: usize,
}

impl<const RATE: usize> Sponge<RATE> {
    pub(crate) const fn new() -> Self {
        Self {
            state: [0; 25],
            pos: 0,
        }
    }

    pub(crate) fn absorb(&mut self, mut data: &[u8]) {
        if self.pos != 0 {
            let take = (RATE - self.pos).min(data.len());
            let (head, tail) = data.split_at(take);
            xor_bytes(&mut self.state, self.pos, head);
            self.pos += take;
            data = tail;
            if self.pos < RATE {
                return;
            }
            keccak_f1600(&mut self.state);
            self.pos = 0;
        }
        let (blocks, rest) = data.as_chunks::<RATE>();
        for block in blocks {
            xor_bytes(&mut self.state, 0, block);
            keccak_f1600(&mut self.state);
        }
        xor_bytes(&mut self.state, 0, rest);
        self.pos = rest.len();
    }

    pub(crate) fn pad(&mut self, ds: u8) {
        xor_padding(&mut self.state, self.pos, RATE, ds);
        keccak_f1600(&mut self.state);
        self.pos = 0;
    }

    pub(crate) fn squeeze(&mut self, mut out: &mut [u8]) {
        while !out.is_empty() {
            if self.pos == RATE {
                keccak_f1600(&mut self.state);
                self.pos = 0;
            }
            let take = (RATE - self.pos).min(out.len());
            let (head, tail) = out.split_at_mut(take);
            read_bytes(&self.state, self.pos, head);
            self.pos += take;
            out = tail;
        }
    }

    pub(crate) fn squeeze_block(&mut self, out: &mut [u8; RATE]) {
        if self.pos == RATE {
            keccak_f1600(&mut self.state);
        }
        read_bytes(&self.state, 0, out);
        self.pos = RATE;
    }
}

impl<const RATE: usize> Drop for Sponge<RATE> {
    fn drop(&mut self) {
        self.state[..].zeroize();
    }
}

pub(crate) const SHA3_DS: u8 = 0x06;
pub(crate) const SHAKE_DS: u8 = 0x1f;

pub const SHAKE128_RATE: usize = 168;
pub const SHAKE256_RATE: usize = 136;

macro_rules! sha3 {
    ($name:ident, $fun:ident, $rate:expr, $out:expr, $doc:literal) => {
        #[doc = concat!("An incremental ", $doc, " hasher.")]
        #[derive(Clone)]
        pub struct $name(Sponge<$rate>);

        impl $name {
            pub const fn new() -> Self {
                Self(Sponge::new())
            }

            pub fn update(&mut self, data: &[u8]) {
                self.0.absorb(data);
            }

            pub fn finalize(mut self) -> [u8; $out] {
                self.0.pad(SHA3_DS);
                let mut out = [0u8; $out];
                read_bytes(&self.0.state, 0, &mut out);
                out
            }
        }

        impl Default for $name {
            fn default() -> Self {
                Self::new()
            }
        }

        #[doc = concat!("Returns the ", $doc, " digest of `data`.")]
        pub fn $fun(data: &[u8]) -> [u8; $out] {
            let mut h = $name::new();
            h.update(data);
            h.finalize()
        }
    };
}

sha3!(Sha3_256, sha3_256, 136, 32, "SHA3-256");
sha3!(Sha3_512, sha3_512, 72, 64, "SHA3-512");

macro_rules! shake {
    ($name:ident, $reader:ident, $fun:ident, $rate:expr, $doc:literal) => {
        #[doc = concat!("An incremental ", $doc, " absorber.")]
        #[derive(Clone)]
        pub struct $name(Sponge<$rate>);

        #[doc = concat!("The output stream of ", $doc, ".")]
        #[derive(Clone)]
        pub struct $reader(Sponge<$rate>);

        impl $name {
            pub const fn new() -> Self {
                Self(Sponge::new())
            }

            pub fn update(&mut self, data: &[u8]) {
                self.0.absorb(data);
            }

            pub fn finalize(mut self) -> $reader {
                self.0.pad(SHAKE_DS);
                $reader(self.0.clone())
            }
        }

        impl Default for $name {
            fn default() -> Self {
                Self::new()
            }
        }

        impl $reader {
            pub fn squeeze(&mut self, out: &mut [u8]) {
                self.0.squeeze(out);
            }

            pub fn squeeze_block(&mut self, out: &mut [u8; $rate]) {
                self.0.squeeze_block(out);
            }
        }

        #[doc = concat!("Writes the first `out.len()` bytes of ", $doc, " of `data` into `out`.")]
        pub fn $fun(data: &[u8], out: &mut [u8]) {
            let mut h = $name::new();
            h.update(data);
            h.finalize().squeeze(out);
        }
    };
}

shake!(Shake128, Shake128Reader, shake128, 168, "SHAKE128");
shake!(Shake256, Shake256Reader, shake256, 136, "SHAKE256");
