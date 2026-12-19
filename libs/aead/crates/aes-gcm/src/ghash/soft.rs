use ct_wipe::Wipe;

const M0: u64 = 0x1111_1111_1111_1111;
const M1: u64 = 0x2222_2222_2222_2222;
const M2: u64 = 0x4444_4444_4444_4444;
const M3: u64 = 0x8888_8888_8888_8888;

#[inline]
fn bmul64(x: u64, y: u64) -> u64 {
    let (x0, x1, x2, x3) = (x & M0, x & M1, x & M2, x & M3);
    let (y0, y1, y2, y3) = (y & M0, y & M1, y & M2, y & M3);
    let z0 = x0.wrapping_mul(y0) ^ x1.wrapping_mul(y3) ^ x2.wrapping_mul(y2) ^ x3.wrapping_mul(y1);
    let z1 = x0.wrapping_mul(y1) ^ x1.wrapping_mul(y0) ^ x2.wrapping_mul(y3) ^ x3.wrapping_mul(y2);
    let z2 = x0.wrapping_mul(y2) ^ x1.wrapping_mul(y1) ^ x2.wrapping_mul(y0) ^ x3.wrapping_mul(y3);
    let z3 = x0.wrapping_mul(y3) ^ x1.wrapping_mul(y2) ^ x2.wrapping_mul(y1) ^ x3.wrapping_mul(y0);
    (z0 & M0) | (z1 & M1) | (z2 & M2) | (z3 & M3)
}

#[inline]
fn clmul64(x: u64, y: u64, x_rev: u64, y_rev: u64) -> u128 {
    let low = bmul64(x, y);
    let high = bmul64(x_rev, y_rev).reverse_bits() >> 1;
    (u128::from(high) << 64) | u128::from(low)
}

pub(super) struct Key {
    h: [u64; 3],
    h_rev: [u64; 3],
}

impl Key {
    pub(super) fn new(h: u128) -> Self {
        let (h1, h0) = halves(h);
        let h = [h1, h0, h1 ^ h0];
        Self {
            h,
            h_rev: [
                h[0].reverse_bits(),
                h[1].reverse_bits(),
                h[2].reverse_bits(),
            ],
        }
    }
}

impl Drop for Key {
    fn drop(&mut self) {
        self.h.wipe();
        self.h_rev.wipe();
    }
}

#[expect(
    clippy::cast_possible_truncation,
    reason = "splits into the two 64-bit halves"
)]
pub(super) fn halves(x: u128) -> (u64, u64) {
    ((x >> 64) as u64, x as u64)
}

#[inline]
pub(super) fn clmul(x: u128, key: &Key) -> (u128, u128) {
    let (x1, x0) = halves(x);
    let x2 = x1 ^ x0;
    let (r1, r0) = (x1.reverse_bits(), x0.reverse_bits());
    let high = clmul64(x1, key.h[0], r1, key.h_rev[0]);
    let low = clmul64(x0, key.h[1], r0, key.h_rev[1]);
    let middle = clmul64(x2, key.h[2], r1 ^ r0, key.h_rev[2]) ^ high ^ low;
    (high ^ (middle >> 64), low ^ (middle << 64))
}
