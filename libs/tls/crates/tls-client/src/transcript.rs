use crate::provider::{Provider, TranscriptHash};
use crate::suite::{HashAlg, MAX_HASH_LEN};

pub const HELLO_RETRY_REQUEST_RANDOM: [u8; 32] = [
    0xcf, 0x21, 0xad, 0x74, 0xe5, 0x9a, 0x61, 0x11, 0xbe, 0x1d, 0x8c, 0x02, 0x1e, 0x65, 0xb8, 0x91,
    0xc2, 0xa2, 0x11, 0x16, 0x7a, 0xbb, 0x8c, 0x5e, 0x07, 0x9e, 0x09, 0xe2, 0xc8, 0xa8, 0x33, 0x9c,
];

pub const MESSAGE_HASH: u8 = 254;

#[derive(Clone, Copy)]
pub struct Digest {
    bytes: [u8; MAX_HASH_LEN],
    len: usize,
}

impl Digest {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `digest_bytes` proves every index in range"
    )]
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

#[derive(Clone)]
pub struct Transcript<H: TranscriptHash> {
    hash: H,
    alg: HashAlg,
}

impl<H: TranscriptHash> Transcript<H> {
    pub fn alg(&self) -> HashAlg {
        self.alg
    }

    pub fn update(&mut self, message: &[u8]) {
        self.hash.update(message);
    }

    pub fn current(&self) -> Digest {
        let mut bytes = [0; MAX_HASH_LEN];
        let len = self.hash.current(&mut bytes);
        assert!(
            len == self.alg.len(),
            "the provider's hash has the suite's length"
        );
        Digest { bytes, len }
    }
}

pub fn start<P: Provider>(p: &P, alg: HashAlg, first: &[u8]) -> Transcript<P::Hash> {
    let mut hash = p.hash(alg);
    hash.update(first);
    Transcript { hash, alg }
}

pub fn after_retry<P: Provider>(
    p: &P,
    alg: HashAlg,
    client_hello1: &[u8],
    hello_retry_request: &[u8],
) -> Transcript<P::Hash> {
    let first = start(p, alg, client_hello1).current();
    let mut hash = p.hash(alg);
    hash.update(&[MESSAGE_HASH, 0, 0, alg.len_u8()]);
    hash.update(first.as_bytes());
    hash.update(hello_retry_request);
    Transcript { hash, alg }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `is_hrr_spec` proves every index in range"
)]
pub fn is_hello_retry_request(server_hello_body: &[u8]) -> bool {
    server_hello_body.len() >= 34 && server_hello_body[2..34] == HELLO_RETRY_REQUEST_RANDOM
}
