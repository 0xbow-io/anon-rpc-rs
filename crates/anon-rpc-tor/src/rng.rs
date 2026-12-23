use aes_gcm::ctr::Aes128Ctr;
use keccak_kmac::{Shake256, Shake256Reader};

pub const SEED_LEN: usize = 64;
const PADDING_KEY_LEN: usize = 32;
const PADDING_AES_KEY_LEN: usize = 16;
const PADDING_IV_LEN: usize = 16;

const _: () = assert!(PADDING_AES_KEY_LEN <= PADDING_KEY_LEN);

pub struct Drbg {
    stream: Shake256Reader,
    padding: Padding,
    timer: Shake256Reader,
}

fn timer_stream(seed: &[u8]) -> Shake256Reader {
    let mut xof = Shake256::new();
    xof.update(b"anon-rpc-tor drbg timer");
    xof.update(seed);
    xof.finalize()
}

fn below_from(stream: &mut Shake256Reader, bound: u64) -> Result<u64, RetriesExhausted> {
    assert!(bound > 0);
    let zone = u64::MAX - (u64::MAX % bound);
    for _ in 0..RETRIES_MAX {
        let mut word = [0u8; 8];
        stream.squeeze(&mut word);
        let value = u64::from_be_bytes(word);
        if value < zone {
            return Ok(value % bound);
        }
    }
    Err(RetriesExhausted)
}

struct Padding {
    aes: Aes128Ctr,
    xof: Shake256Reader,
}

fn padding_stream(stream: &mut Shake256Reader) -> Padding {
    let mut key = [0u8; PADDING_KEY_LEN];
    stream.squeeze(&mut key);
    let mut xof = Shake256::new();
    xof.update(b"anon-rpc-tor drbg padding");
    xof.update(&key);
    let mut aes_key = [0u8; PADDING_AES_KEY_LEN];
    if let Some(head) = key.get(..PADDING_AES_KEY_LEN) {
        aes_key.copy_from_slice(head);
    }
    let padding = Padding {
        aes: Aes128Ctr::new(&aes_key, &[0; PADDING_IV_LEN]),
        xof: xof.finalize(),
    };
    key.fill(0);
    aes_key.fill(0);
    padding
}

impl Drbg {
    pub fn new(seed: &[u8; SEED_LEN]) -> Self {
        let mut xof = Shake256::new();
        xof.update(b"anon-rpc-tor drbg");
        xof.update(seed);
        let mut stream = xof.finalize();
        let padding = padding_stream(&mut stream);
        let timer = timer_stream(seed);
        Self {
            stream,
            padding,
            timer,
        }
    }

    pub fn reseed(&mut self, seed: &[u8; SEED_LEN]) {
        let mut carried = [0u8; SEED_LEN];
        self.stream.squeeze(&mut carried);
        let mut xof = Shake256::new();
        xof.update(b"anon-rpc-tor drbg reseed");
        xof.update(&carried);
        xof.update(seed);
        self.timer = timer_stream(&carried);
        carried.fill(0);
        self.stream = xof.finalize();
        self.padding = padding_stream(&mut self.stream);
    }

    pub(crate) fn fill_padding(&mut self, out: &mut [u8]) {
        if self.padding.aes.accelerated() {
            out.fill(0);
            self.padding.aes.apply(out);
        } else {
            self.padding.xof.squeeze(out);
        }
    }

    pub fn fill(&mut self, out: &mut [u8]) {
        self.stream.squeeze(out);
    }

    pub fn array<const N: usize>(&mut self) -> [u8; N] {
        let mut out = [0u8; N];
        self.stream.squeeze(&mut out);
        out
    }

    pub fn below(&mut self, bound: u64) -> Result<u64, RetriesExhausted> {
        below_from(&mut self.stream, bound)
    }

    pub(crate) fn timer_below(&mut self, bound: u64) -> Result<u64, RetriesExhausted> {
        below_from(&mut self.timer, bound)
    }
}

pub const RETRIES_MAX: u32 = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RetriesExhausted;

impl RetriesExhausted {
    pub fn kind(self) -> crate::kind::Kind {
        crate::kind::Kind::Internal
    }
}
