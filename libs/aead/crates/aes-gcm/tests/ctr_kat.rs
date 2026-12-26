use aes_gcm::ctr::{Aes128Ctr, Aes256Ctr};

enum Ctr {
    Aes128(Box<Aes128Ctr>),
    Aes256(Box<Aes256Ctr>),
}

impl Ctr {
    fn new(key: &[u8], iv: &[u8; 16]) -> Self {
        match key.len() {
            16 => Self::Aes128(Box::new(Aes128Ctr::new(key.try_into().unwrap(), iv))),
            _ => Self::Aes256(Box::new(Aes256Ctr::new(key.try_into().unwrap(), iv))),
        }
    }

    #[cfg(feature = "kat")]
    fn portable(key: &[u8], iv: &[u8; 16]) -> Self {
        match key.len() {
            16 => Self::Aes128(Box::new(Aes128Ctr::portable(key, iv))),
            _ => Self::Aes256(Box::new(Aes256Ctr::portable(key, iv))),
        }
    }

    fn apply(&mut self, data: &mut [u8]) {
        match self {
            Self::Aes128(ctr) => ctr.apply(data),
            Self::Aes256(ctr) => ctr.apply(data),
        }
    }
}

type Keyed = fn(&[u8], &[u8; 16]) -> Ctr;

const ENGINES: &[Keyed] = &[
    Ctr::new,
    #[cfg(feature = "kat")]
    Ctr::portable,
];

fn hex(text: &str) -> Vec<u8> {
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap())
        .collect()
}

const IV: &str = "f0f1f2f3f4f5f6f7f8f9fafbfcfdfeff";
const PLAINTEXT: &str = "6bc1bee22e409f96e93d7e117393172aae2d8a571e03ac9c9eb76fac45af8e5130c81c46a35ce411e5fbc1191a0a52eff69f2445df4f9b17ad2b417be66c3710";

const SP800_38A: [(&str, &str); 2] = [
    (
        "2b7e151628aed2a6abf7158809cf4f3c",
        "874d6191b620e3261bef6864990db6ce9806f66b7970fdff8617187bb9fffdff5ae4df3edbd5d35e5b4f09020db03eab1e031dda2fbe03d1792170a0f3009cee",
    ),
    (
        "603deb1015ca71be2b73aef0857d77811f352c073b6108d72d9810a30914dff4",
        "601ec313775789a5b7a7f504bbf3d228f443e3ca4d62b59aca84e990cacaf5c52b0930daa23de94ce87017ba2d84988ddfc9c58db67aada613c2dd08457941a6",
    ),
];

#[test]
fn sp800_38a_f5() {
    let iv: [u8; 16] = hex(IV).try_into().unwrap();
    for keyed in ENGINES {
        for (key, ciphertext) in SP800_38A {
            let key = hex(key);
            let expected = hex(ciphertext);
            let mut whole = hex(PLAINTEXT);
            keyed(&key, &iv).apply(&mut whole);
            assert_eq!(whole, expected);
            for split in [1, 7, 15, 16, 17, 33, 63] {
                let mut pieces = hex(PLAINTEXT);
                let mut ctr = keyed(&key, &iv);
                for chunk in pieces.chunks_mut(split) {
                    ctr.apply(chunk);
                }
                assert_eq!(pieces, expected, "split {split}");
            }
        }
    }
}

#[test]
fn counter_wraps_at_two_to_the_128() {
    for keyed in ENGINES {
        for (key, _) in SP800_38A {
            let key = hex(key);
            let mut across = [0u8; 32];
            keyed(&key, &[0xff; 16]).apply(&mut across);
            let mut last = [0u8; 16];
            keyed(&key, &[0xff; 16]).apply(&mut last);
            let mut first = [0u8; 16];
            keyed(&key, &[0; 16]).apply(&mut first);
            assert_eq!(across[..16], last);
            assert_eq!(across[16..], first);
        }
    }
}

fn low_word_ivs() -> [[u8; 16]; 4] {
    let mut ivs = [[0x5a; 16]; 4];
    ivs[0][12..].copy_from_slice(&[0xff, 0xff, 0xff, 0xfd]);
    ivs[1][12..].copy_from_slice(&[0; 4]);
    ivs[2] = [0xff; 16];
    ivs[3][12..].copy_from_slice(&[0xff; 4]);
    ivs
}

#[test]
fn counter_carries_out_of_its_low_word() {
    for keyed in ENGINES {
        for (key, _) in SP800_38A {
            let key = hex(key);
            for iv in low_word_ivs() {
                let mut whole = [0u8; 509];
                keyed(&key, &iv).apply(&mut whole);
                for split in [5, 16, 27, 509] {
                    let mut pieces = [0u8; 509];
                    let mut ctr = keyed(&key, &iv);
                    for chunk in pieces.chunks_mut(split) {
                        ctr.apply(chunk);
                    }
                    assert_eq!(whole, pieces, "iv {iv:02x?} split {split}");
                }
                let mut counter = u128::from_be_bytes(iv);
                for chunk in whole.chunks(16) {
                    let mut one = [0u8; 16];
                    keyed(&key, &counter.to_be_bytes()).apply(&mut one);
                    assert_eq!(chunk, &one[..chunk.len()]);
                    counter = counter.wrapping_add(1);
                }
            }
        }
    }
}

#[test]
fn restart_matches_a_fresh_counter() {
    for keyed in ENGINES {
        for (key, _) in SP800_38A {
            let key = hex(key);
            for iv in low_word_ivs() {
                let mut fresh = [0u8; 509];
                keyed(&key, &iv).apply(&mut fresh);
                let mut reused = keyed(&key, &[0x33; 16]);
                let mut spent = [0u8; 21];
                reused.apply(&mut spent);
                let mut again = [0u8; 509];
                match &mut reused {
                    Ctr::Aes128(ctr) => ctr.restart(&iv),
                    Ctr::Aes256(ctr) => ctr.restart(&iv),
                }
                reused.apply(&mut again);
                assert_eq!(fresh, again, "iv {iv:02x?}");
            }
        }
    }
}

#[test]
fn a_stream_matches_one_block_at_a_time() {
    const CALLS: [usize; 12] = [509, 3, 128, 129, 17, 64, 1, 250, 15, 143, 0, 1024];
    const TOTAL: usize = 509 + 3 + 128 + 129 + 17 + 64 + 1 + 250 + 15 + 143 + 1024;
    for keyed in ENGINES {
        for (key, _) in SP800_38A {
            let key = hex(key);
            for iv in low_word_ivs() {
                let mut stream = [0u8; TOTAL];
                let mut ctr = keyed(&key, &iv);
                let mut at = 0;
                for len in CALLS {
                    ctr.apply(&mut stream[at..at + len]);
                    at += len;
                }
                let mut counter = u128::from_be_bytes(iv);
                for chunk in stream.chunks(16) {
                    let mut one = [0u8; 16];
                    keyed(&key, &counter.to_be_bytes()).apply(&mut one);
                    assert_eq!(chunk, &one[..chunk.len()], "iv {iv:02x?}");
                    counter = counter.wrapping_add(1);
                }
            }
        }
    }
}
