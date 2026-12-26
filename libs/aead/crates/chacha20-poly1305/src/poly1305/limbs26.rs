use ct_wipe::Wipe;

#[cfg(feature = "kat")]
use super::Wide;
use super::{BLOCK_BYTES, KEY_BYTES, TAG_BYTES};

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "`Limbs26.le32_spec` proves the range in bounds when `at + 4` octets are, as at every call"
)]
fn le32(bytes: &[u8], at: usize) -> u32 {
    let mut word = [0u8; 4];
    word.copy_from_slice(&bytes[at..at + 4]);
    u32::from_le_bytes(word)
}

const MASK26: u32 = (1 << 26) - 1;

#[derive(Clone)]
pub(crate) struct Limbs26 {
    r: [u32; 5],
    s: [u32; 4],
    h: [u32; 5],
}

impl Limbs26 {
    pub(crate) fn new(key: &[u8; KEY_BYTES]) -> Self {
        Self {
            r: [
                le32(key, 0) & 0x03ff_ffff,
                (le32(key, 3) >> 2) & 0x03ff_ff03,
                (le32(key, 6) >> 4) & 0x03ff_c0ff,
                (le32(key, 9) >> 6) & 0x03f0_3fff,
                (le32(key, 12) >> 8) & 0x000f_ffff,
            ],
            s: [le32(key, 16), le32(key, 20), le32(key, 24), le32(key, 28)],
            h: [0; 5],
        }
    }

    #[expect(
        clippy::inline_always,
        reason = "measured: inlined into the block loop, the limbs stay in locals"
    )]
    #[inline(always)]
    #[expect(
        clippy::indexing_slicing,
        reason = "`Limbs26.block_spec` proves every index in bounds"
    )]
    pub(crate) fn block(&mut self, data: &[u8], at: usize, full: bool) {
        let block = &data[at..at + BLOCK_BYTES];
        let [r0, r1, r2, r3, r4] = self.r;
        let (s1, s2, s3, s4) = (r1 * 5, r2 * 5, r3 * 5, r4 * 5);
        let hibit = u32::from(full) << 24;
        let h0 = self.h[0] + (le32(block, 0) & MASK26);
        let h1 = self.h[1] + ((le32(block, 3) >> 2) & MASK26);
        let h2 = self.h[2] + ((le32(block, 6) >> 4) & MASK26);
        let h3 = self.h[3] + ((le32(block, 9) >> 6) & MASK26);
        let h4 = self.h[4] + ((le32(block, 12) >> 8) | hibit);
        let d0 = narrow(h0, r0) + narrow(h1, s4) + narrow(h2, s3) + narrow(h3, s2) + narrow(h4, s1);
        let mut d1 =
            narrow(h0, r1) + narrow(h1, r0) + narrow(h2, s4) + narrow(h3, s3) + narrow(h4, s2);
        let mut d2 =
            narrow(h0, r2) + narrow(h1, r1) + narrow(h2, r0) + narrow(h3, s4) + narrow(h4, s3);
        let mut d3 =
            narrow(h0, r3) + narrow(h1, r2) + narrow(h2, r1) + narrow(h3, r0) + narrow(h4, s4);
        let mut d4 =
            narrow(h0, r4) + narrow(h1, r3) + narrow(h2, r2) + narrow(h3, r1) + narrow(h4, r0);
        let h0 = low32(d0) & MASK26;
        d1 += d0 >> 26;
        let h1 = low32(d1) & MASK26;
        d2 += d1 >> 26;
        let h2 = low32(d2) & MASK26;
        d3 += d2 >> 26;
        let h3 = low32(d3) & MASK26;
        d4 += d3 >> 26;
        let h4 = low32(d4) & MASK26;
        let h0 = h0 + low32(d4 >> 26) * 5;
        let h1 = h1 + (h0 >> 26);
        self.h = [h0 & MASK26, h1, h2, h3, h4];
    }

    pub(crate) fn reduced(&self) -> [u32; 5] {
        let [mut h0, mut h1, mut h2, mut h3, mut h4] = self.h;
        let mut pass = 0;
        // Bound: two passes.
        while pass < 2 {
            h2 += h1 >> 26;
            h1 &= MASK26;
            h3 += h2 >> 26;
            h2 &= MASK26;
            h4 += h3 >> 26;
            h3 &= MASK26;
            h0 += (h4 >> 26) * 5;
            h4 &= MASK26;
            h1 += h0 >> 26;
            h0 &= MASK26;
            pass += 1;
        }
        let g0 = h0 + 5;
        let g1 = h1 + (g0 >> 26);
        let g2 = h2 + (g1 >> 26);
        let g3 = h3 + (g2 >> 26);
        let g4 = (h4 + (g3 >> 26)).wrapping_sub(1 << 26);
        let keep_g = (g4 >> 31).wrapping_sub(1);
        let keep_h = !keep_g;
        [
            (h0 & keep_h) | (g0 & MASK26 & keep_g),
            (h1 & keep_h) | (g1 & MASK26 & keep_g),
            (h2 & keep_h) | (g2 & MASK26 & keep_g),
            (h3 & keep_h) | (g3 & MASK26 & keep_g),
            (h4 & keep_h) | (g4 & MASK26 & keep_g),
        ]
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "`Limbs26.tag_spec` proves every index in bounds"
    )]
    pub(crate) fn tag(&self) -> [u8; TAG_BYTES] {
        let [h0, h1, h2, h3, h4] = self.reduced();
        let words = [
            h0 | (h1 << 26),
            (h1 >> 6) | (h2 << 20),
            (h2 >> 12) | (h3 << 14),
            (h3 >> 18) | (h4 << 8),
        ];
        let mut out = [0u8; TAG_BYTES];
        let mut carry = 0u64;
        let mut i = 0;
        // Bound: four iterations.
        while i < 4 {
            let sum = u64::from(words[i]) + u64::from(self.s[i]) + carry;
            let bytes = low32(sum).to_le_bytes();
            out[4 * i] = bytes[0];
            out[4 * i + 1] = bytes[1];
            out[4 * i + 2] = bytes[2];
            out[4 * i + 3] = bytes[3];
            carry = sum >> 32;
            i += 1;
        }
        out
    }

    #[cfg(feature = "kat")]
    pub(crate) fn accumulator(&self) -> Wide {
        let h = self.reduced();
        Wide::from_limbs(&[
            (u64::from(h[0]), 0),
            (u64::from(h[1]), 26),
            (u64::from(h[2]), 52),
            (u64::from(h[3]), 78),
            (u64::from(h[4]), 104),
        ])
    }

    #[cfg(feature = "kat")]
    pub(crate) fn r(&self) -> Wide {
        let r = self.r;
        Wide::from_limbs(&[
            (u64::from(r[0]), 0),
            (u64::from(r[1]), 26),
            (u64::from(r[2]), 52),
            (u64::from(r[3]), 78),
            (u64::from(r[4]), 104),
        ])
    }
}

impl Drop for Limbs26 {
    fn drop(&mut self) {
        self.r.wipe();
        self.s.wipe();
        self.h.wipe();
    }
}

#[inline]
fn narrow(a: u32, b: u32) -> u64 {
    u64::from(a) * u64::from(b)
}

#[inline]
#[expect(
    clippy::cast_possible_truncation,
    reason = "keeps the low 32 bits on purpose"
)]
fn low32(x: u64) -> u32 {
    x as u32
}
