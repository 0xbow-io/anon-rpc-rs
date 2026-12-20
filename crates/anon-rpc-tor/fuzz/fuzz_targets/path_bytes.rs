use std::convert::Infallible;

use anon_rpc_tor::rng::Drbg;

pub struct ArtiRng(pub Drbg);

impl rand_core::TryRng for ArtiRng {
    type Error = Infallible;

    fn try_next_u32(&mut self) -> Result<u32, Infallible> {
        Ok(u32::from_le_bytes(self.0.array()))
    }

    fn try_next_u64(&mut self) -> Result<u64, Infallible> {
        Ok(u64::from_le_bytes(self.0.array()))
    }

    fn try_fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), Infallible> {
        self.0.fill(dst);
        Ok(())
    }
}

pub fn rng_pair(seed: &[u8; 64]) -> (Drbg, ArtiRng) {
    (Drbg::new(seed), ArtiRng(Drbg::new(seed)))
}

pub fn assert_same_stream(ours: &mut Drbg, arti: &mut ArtiRng) {
    assert_eq!(
        ours.array::<16>(),
        arti.0.array::<16>(),
        "the draws consumed different bytes"
    );
}

pub struct Bytes<'a>(pub &'a [u8]);

impl Bytes<'_> {
    pub fn u8(&mut self) -> u8 {
        let Some((&first, rest)) = self.0.split_first() else {
            return 0;
        };
        self.0 = rest;
        first
    }

    pub fn u16(&mut self) -> u16 {
        u16::from_le_bytes([self.u8(), self.u8()])
    }

    pub fn u32(&mut self) -> u32 {
        u32::from_le_bytes([self.u8(), self.u8(), self.u8(), self.u8()])
    }

    pub fn bool(&mut self) -> bool {
        self.u8() & 1 == 1
    }

    pub fn seed(&mut self) -> [u8; 64] {
        let mut seed = [0u8; 64];
        for byte in &mut seed {
            *byte = self.u8();
        }
        seed
    }
}
