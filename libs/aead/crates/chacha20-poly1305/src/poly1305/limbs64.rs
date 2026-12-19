use ct_wipe::Wipe;

#[cfg(feature = "kat")]
use super::Wide;
use super::{BLOCK_BYTES, KEY_BYTES, TAG_BYTES};

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "`Limbs64.le64_spec` proves the range in bounds when `at + 8` octets are, as at every call"
)]
fn le64(bytes: &[u8], at: usize) -> u64 {
    let mut word = [0u8; 8];
    word.copy_from_slice(&bytes[at..at + 8]);
    u64::from_le_bytes(word)
}

const H2_MAX: u64 = 4;

#[derive(Clone)]
pub(crate) struct Limbs64 {
    r: [u64; 2],
    s1: u64,
    s: [u64; 2],
    h: [u64; 3],
}

impl Limbs64 {
    pub(crate) fn new(key: &[u8; KEY_BYTES]) -> Self {
        let r0 = le64(key, 0) & 0x0fff_fffc_0fff_ffff;
        let r1 = le64(key, 8) & 0x0fff_fffc_0fff_fffc;
        Self {
            r: [r0, r1],
            s1: r1 + (r1 >> 2),
            s: [le64(key, 16), le64(key, 24)],
            h: [0; 3],
        }
    }

    #[expect(
        clippy::inline_always,
        reason = "measured: inlined into the block loop, the limbs stay in registers"
    )]
    #[inline(always)]
    #[expect(
        clippy::indexing_slicing,
        reason = "`Limbs64.block_spec` proves every index in bounds"
    )]
    pub(crate) fn block(&mut self, data: &[u8], at: usize, full: bool) {
        assert!(self.h[2] <= H2_MAX, "h2 holds two bits and a carry");
        let block = &data[at..at + BLOCK_BYTES];
        let [r0, r1] = self.r;
        let sum = u128::from(self.h[0]) + u128::from(le64(block, 0));
        let h0 = low64(sum);
        let sum = u128::from(self.h[1]) + u128::from(le64(block, 8)) + (sum >> 64);
        let h1 = low64(sum);
        let h2 = self.h[2] + low64(sum >> 64) + u64::from(full);
        let d0 = wide(h0, r0) + wide(h1, self.s1);
        let d1 = wide(h0, r1) + wide(h1, r0) + wide(h2, self.s1) + (d0 >> 64);
        let d2 = h2 * r0 + low64(d1 >> 64);
        let fold = u128::from((d2 & !3) + (d2 >> 2));
        let sum = u128::from(low64(d0)) + fold;
        let h0 = low64(sum);
        let sum = u128::from(low64(d1)) + (sum >> 64);
        let h1 = low64(sum);
        self.h = [h0, h1, (d2 & 3) + low64(sum >> 64)];
    }

    fn reduced(&self) -> [u64; 3] {
        let [h0, h1, h2] = self.h;
        let sum = u128::from(h0) + 5;
        let g0 = low64(sum);
        let sum = u128::from(h1) + (sum >> 64);
        let g1 = low64(sum);
        let g2 = h2 + low64(sum >> 64);
        let keep_g = 0u64.wrapping_sub(g2 >> 2);
        let keep_h = !keep_g;
        [
            (h0 & keep_h) | (g0 & keep_g),
            (h1 & keep_h) | (g1 & keep_g),
            (h2 & keep_h) | (g2 & 3 & keep_g),
        ]
    }

    pub(crate) fn tag(&self) -> [u8; TAG_BYTES] {
        let [h0, h1, _] = self.reduced();
        let h = u128::from(h0) | (u128::from(h1) << 64);
        let s = u128::from(self.s[0]) | (u128::from(self.s[1]) << 64);
        h.wrapping_add(s).to_le_bytes()
    }

    #[cfg(feature = "kat")]
    pub(crate) fn accumulator(&self) -> Wide {
        let [h0, h1, h2] = self.reduced();
        Wide {
            low: u128::from(h0) | (u128::from(h1) << 64),
            high: u128::from(h2),
        }
    }

    #[cfg(feature = "kat")]
    pub(crate) fn r(&self) -> Wide {
        Wide {
            low: u128::from(self.r[0]) | (u128::from(self.r[1]) << 64),
            high: 0,
        }
    }
}

impl Drop for Limbs64 {
    fn drop(&mut self) {
        self.r.wipe();
        self.s1.wipe();
        self.s.wipe();
        self.h.wipe();
    }
}

#[inline]
fn wide(a: u64, b: u64) -> u128 {
    u128::from(a) * u128::from(b)
}

#[inline]
#[expect(
    clippy::cast_possible_truncation,
    reason = "keeps the low 64 bits on purpose"
)]
fn low64(x: u128) -> u64 {
    x as u64
}
