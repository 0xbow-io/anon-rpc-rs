use keccak_kmac::{Shake256, Shake256Reader};

pub const SEED_LEN: usize = 64;

pub struct Drbg {
    stream: Shake256Reader,
}

impl Drbg {
    pub fn new(seed: &[u8; SEED_LEN]) -> Self {
        let mut xof = Shake256::new();
        xof.update(b"anon-rpc-tor drbg");
        xof.update(seed);
        Self {
            stream: xof.finalize(),
        }
    }

    pub fn reseed(&mut self, seed: &[u8; SEED_LEN]) {
        let mut carried = [0u8; SEED_LEN];
        self.stream.squeeze(&mut carried);
        let mut xof = Shake256::new();
        xof.update(b"anon-rpc-tor drbg reseed");
        xof.update(&carried);
        xof.update(seed);
        carried.fill(0);
        self.stream = xof.finalize();
    }

    pub fn fill(&mut self, out: &mut [u8]) {
        self.stream.squeeze(out);
    }

    pub fn array<const N: usize>(&mut self) -> [u8; N] {
        let mut out = [0u8; N];
        self.stream.squeeze(&mut out);
        out
    }

    pub fn below(&mut self, bound: u64) -> u64 {
        assert!(bound > 0);
        let zone = u64::MAX - (u64::MAX % bound);
        let mut draws = 0u32;
        // Bound: each draw lands in `zone` with probability above one half, and `RETRIES_MAX` caps the draws.
        loop {
            let value = u64::from_be_bytes(self.array());
            draws += 1;
            if value < zone || draws >= RETRIES_MAX {
                return value % bound;
            }
        }
    }
}

const RETRIES_MAX: u32 = 64;
