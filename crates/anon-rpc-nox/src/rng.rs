use ct_wipe::Wipe;
use keccak_kmac::{Shake256, Shake256Reader};

pub const SEED_LEN: usize = 64;
const RETRIES_MAX: u32 = 64;

pub trait Entropy {
    fn fill(&mut self, out: &mut [u8]);
}

pub struct Drbg {
    stream: Shake256Reader,
}

impl Drbg {
    pub fn new(seed: &[u8; SEED_LEN]) -> Drbg {
        let mut xof = Shake256::new();
        xof.update(b"anon-rpc-nox drbg");
        xof.update(seed);
        Drbg {
            stream: xof.finalize(),
        }
    }

    pub fn reseed(&mut self, seed: &[u8; SEED_LEN]) {
        let mut carried = [0u8; SEED_LEN];
        self.stream.squeeze(&mut carried);
        let mut xof = Shake256::new();
        xof.update(b"anon-rpc-nox drbg reseed");
        xof.update(&carried);
        xof.update(seed);
        self.stream = xof.finalize();
        carried.wipe();
    }

    pub fn u64(&mut self) -> u64 {
        let mut word = [0u8; 8];
        self.stream.squeeze(&mut word);
        u64::from_le_bytes(word)
    }

    pub fn below(&mut self, bound: u64) -> u64 {
        assert!(bound > 0, "a draw below zero has no value");
        let zone = u64::MAX - (u64::MAX % bound);
        let mut value = self.u64();
        let mut tries = 0;
        // Bound: `RETRIES_MAX` draws; each one lands in the zone with probability above 1/2.
        while value >= zone && tries < RETRIES_MAX {
            value = self.u64();
            tries += 1;
        }
        value % bound
    }

    pub fn array<const N: usize>(&mut self) -> [u8; N] {
        let mut out = [0u8; N];
        self.stream.squeeze(&mut out);
        out
    }
}

impl Entropy for Drbg {
    fn fill(&mut self, out: &mut [u8]) {
        self.stream.squeeze(out);
    }
}
