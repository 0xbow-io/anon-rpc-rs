use zeroize::Zeroize;

use super::{keccak_f1600, read_bytes, xor_bytes, xor_padding};

#[inline]
pub fn keccak_f1600_x2(a: &mut [u64; 25], b: &mut [u64; 25]) {
    keccak_f1600(a);
    keccak_f1600(b);
}

pub(crate) struct SpongeX2<const RATE: usize> {
    a: [u64; 25],
    b: [u64; 25],
}

impl<const RATE: usize> SpongeX2<RATE> {
    pub(crate) fn absorb_final(inputs: [&[u8]; 2], ds: u8) -> Self {
        let mut a = [0u64; 25];
        let mut b = [0u64; 25];
        xor_bytes(&mut a, 0, inputs[0]);
        xor_padding(&mut a, inputs[0].len(), RATE, ds);
        xor_bytes(&mut b, 0, inputs[1]);
        xor_padding(&mut b, inputs[1].len(), RATE, ds);
        Self { a, b }
    }

    pub(crate) fn squeeze_blocks(&mut self, out_a: &mut [u8; RATE], out_b: &mut [u8; RATE]) {
        keccak_f1600_x2(&mut self.a, &mut self.b);
        read_bytes(&self.a, 0, out_a);
        read_bytes(&self.b, 0, out_b);
    }
}

impl<const RATE: usize> Drop for SpongeX2<RATE> {
    fn drop(&mut self) {
        self.a[..].zeroize();
        self.b[..].zeroize();
    }
}
