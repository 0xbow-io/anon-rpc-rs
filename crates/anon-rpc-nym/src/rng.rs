use chacha20_poly1305::chacha20;
use ct_wipe::Wipe;

pub const SEED_LEN: usize = 32;
const POOL_LEN: usize = 512;
const EXPONENT_BITS: u32 = 63;
const LN2_Q64: u128 = 0xb172_17f7_d1cf_79ab;
pub const RETRIES_MAX: u32 = 64;

pub struct Drbg {
    pool: [u8; POOL_LEN],
    used: usize,
}

impl Drbg {
    pub fn new(seed: &[u8; SEED_LEN]) -> Self {
        let mut pool = [0u8; POOL_LEN];
        if let Some(key) = pool.first_chunk_mut() {
            *key = *seed;
        }
        let mut drbg = Self {
            pool,
            used: SEED_LEN,
        };
        drbg.refill();
        drbg
    }

    pub fn reseed(&mut self, seed: &[u8; SEED_LEN]) {
        if let Some(key) = self.pool.first_chunk_mut::<SEED_LEN>() {
            for (to, from) in key.iter_mut().zip(seed) {
                *to ^= *from;
            }
        }
        self.refill();
    }

    fn refill(&mut self) {
        let mut key = [0u8; SEED_LEN];
        if let Some(head) = self.pool.first_chunk() {
            key = *head;
        }
        self.pool.fill(0);
        let fits = chacha20::apply_keystream(&key, 0, &[0; 12], &mut self.pool).is_ok();
        assert!(fits, "the pool is far below the cipher's limit");
        key.wipe();
        self.used = SEED_LEN;
    }

    pub fn fill(&mut self, out: &mut [u8]) {
        let mut rest = out;
        // Bound: each pass fills POOL_LEN - SEED_LEN bytes or ends.
        while !rest.is_empty() {
            if self.used == POOL_LEN {
                self.refill();
            }
            let (_, ready) = self.pool.split_at_mut(self.used);
            let take = ready.len().min(rest.len());
            let (from, _) = ready.split_at_mut(take);
            let (to, after) = rest.split_at_mut(take);
            to.copy_from_slice(from);
            from.fill(0);
            self.used += take;
            rest = after;
        }
    }

    pub fn array<const N: usize>(&mut self) -> [u8; N] {
        let mut out = [0u8; N];
        self.fill(&mut out);
        out
    }

    pub fn u64(&mut self) -> u64 {
        u64::from_le_bytes(self.array())
    }

    pub fn below(&mut self, bound: u64) -> u64 {
        assert!(bound > 0, "a draw needs at least one outcome");
        let zone = u64::MAX - u64::MAX % bound;
        for _ in 0..RETRIES_MAX {
            let word = self.u64();
            if word < zone {
                return word % bound;
            }
        }
        self.u64() % bound
    }

    pub fn index(&mut self, len: usize) -> usize {
        let bound = u64::try_from(len).unwrap_or(u64::MAX);
        usize::try_from(self.below(bound)).unwrap_or(0)
    }

    pub fn exponential(&mut self, mean_nanos: u64) -> u64 {
        exponential(self.u64(), mean_nanos)
    }
}

impl Drop for Drbg {
    fn drop(&mut self) {
        self.pool.wipe();
    }
}

pub fn exponential(word: u64, mean_nanos: u64) -> u64 {
    let uniform = word.max(1);
    let zeros = uniform.leading_zeros();
    let mantissa = uniform << zeros;
    let log = log2_fraction(mantissa);
    let whole = u128::from(zeros + 1) << EXPONENT_BITS;
    let bits = whole - u128::from(log);
    let nats = (bits * (LN2_Q64 >> 32)) >> 32;
    let nanos = (nats >> 31) * u128::from(mean_nanos);
    u64::try_from(nanos >> 32).unwrap_or(u64::MAX)
}

fn log2_fraction(mantissa: u64) -> u64 {
    let mut x = mantissa;
    let mut log = 0u64;
    // Bound: one pass per bit of the fraction kept, 40.
    for place in 1..=40u32 {
        let square = u128::from(x) * u128::from(x);
        let carry = square >> 127;
        if carry == 1 {
            log |= 1 << (EXPONENT_BITS - place);
            x = u64::try_from(square >> 64).unwrap_or(u64::MAX);
        } else {
            x = u64::try_from(square >> 63).unwrap_or(u64::MAX);
        }
    }
    log
}
