use std::fmt::Write as _;

use hkdf::SimpleHkdf;
use hmac::{KeyInit, Mac, SimpleHmac};

const BLAKE3_KEY: &[u8; 32] = b"whats the Elvish word for friend";
const BLAKE3_CONTEXT: &str = "BLAKE3 2019-12-27 16:29:52 test vectors context";
const BLAKE3_OUTPUT: usize = 131;
const BLAKE3_LENGTHS: [usize; 35] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 63, 64, 65, 127, 128, 129, 1023, 1024, 1025, 2048, 2049, 3072, 3073,
    4096, 4097, 5120, 5121, 6144, 6145, 7168, 7169, 8192, 8193, 16384, 31744, 102_400,
];

fn byte(i: usize) -> u8 {
    u8::try_from(i % 256).expect("below 256")
}

fn input(len: usize) -> Vec<u8> {
    (0..len).map(|i| byte(i % 251)).collect()
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().fold(String::new(), |mut s, b| {
        let _ = write!(s, "{b:02x}");
        s
    })
}

fn blake3_file() -> String {
    let mut out =
        String::from("# len hash keyed_hash derive_key, each 131 bytes of extended output\n");
    for len in BLAKE3_LENGTHS {
        let data = input(len);
        let mut hash = [0u8; BLAKE3_OUTPUT];
        official_blake3::Hasher::new()
            .update(&data)
            .finalize_xof()
            .fill(&mut hash);
        let mut keyed = [0u8; BLAKE3_OUTPUT];
        official_blake3::Hasher::new_keyed(BLAKE3_KEY)
            .update(&data)
            .finalize_xof()
            .fill(&mut keyed);
        let mut derived = [0u8; BLAKE3_OUTPUT];
        official_blake3::Hasher::new_derive_key(BLAKE3_CONTEXT)
            .update(&data)
            .finalize_xof()
            .fill(&mut derived);
        let _ = writeln!(
            out,
            "{len} {} {} {}",
            hex(&hash),
            hex(&keyed),
            hex(&derived)
        );
    }
    out
}

fn bytes(len: usize, seed: u8) -> Vec<u8> {
    (0..len)
        .map(|i| byte(i).wrapping_mul(7).wrapping_add(seed))
        .collect()
}

fn mac_file() -> String {
    let mut out = String::from(
        "# hmac key_len msg_len tag | hkdf salt_len|- ikm_len info_len okm_len okm\n\
         # key, salt, ikm, info and msg bytes are i*7+seed mod 256 with seeds 1, 2, 3, 4, 5\n",
    );
    for key_len in [0, 1, 32, 63, 64, 65, 200] {
        for msg_len in [0, 1, 64, 65, 960, 961, 4096] {
            let mut mac = SimpleHmac::<official_blake3::Hasher>::new_from_slice(&bytes(key_len, 1))
                .expect("any key length");
            mac.update(&bytes(msg_len, 5));
            let tag = mac.finalize().into_bytes();
            let _ = writeln!(out, "hmac {key_len} {msg_len} {}", hex(&tag));
        }
    }
    for salt in [None, Some(0), Some(32), Some(100)] {
        for (ikm_len, info_len, okm_len) in [(32, 0, 32), (32, 9, 64), (0, 3, 1), (64, 40, 8160)] {
            let salt_bytes = salt.map(|len| bytes(len, 2));
            let hkdf = SimpleHkdf::<official_blake3::Hasher>::new(
                salt_bytes.as_deref(),
                &bytes(ikm_len, 3),
            );
            let mut okm = vec![0u8; okm_len];
            hkdf.expand(&bytes(info_len, 4), &mut okm)
                .expect("at most 255 blocks");
            let salt = salt.map_or_else(|| "-".to_owned(), |len| len.to_string());
            let _ = writeln!(
                out,
                "hkdf {salt} {ikm_len} {info_len} {okm_len} {}",
                hex(&okm)
            );
        }
    }
    out
}

fn blake2b_line(out: &mut String, key_len: usize, out_len: usize, in_len: usize) {
    let key: Vec<u8> = (0..key_len).map(byte).collect();
    let data: Vec<u8> = (0..in_len).map(byte).collect();
    let digest = blake2b_simd::Params::new()
        .key(&key)
        .hash_length(out_len)
        .hash(&data);
    let _ = writeln!(
        out,
        "{key_len} {out_len} {in_len} {}",
        hex(digest.as_bytes())
    );
}

fn blake2b_file() -> String {
    let mut out = String::from(
        "# key_len out_len in_len digest; key bytes and input bytes are 0, 1, 2, ... mod 256\n",
    );
    for in_len in 0..=256 {
        blake2b_line(&mut out, 0, 64, in_len);
        blake2b_line(&mut out, 64, 64, in_len);
        blake2b_line(&mut out, 64, 32, in_len);
    }
    for key_len in 0..=64 {
        for out_len in [1, 32, 64] {
            for in_len in [0, 129] {
                blake2b_line(&mut out, key_len, out_len, in_len);
            }
        }
    }
    out
}

fn main() {
    let dir = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "../vectors".into());
    std::fs::write(format!("{dir}/blake3.txt"), blake3_file()).expect("write blake3.txt");
    std::fs::write(format!("{dir}/blake2b.txt"), blake2b_file()).expect("write blake2b.txt");
    std::fs::write(format!("{dir}/blake3-mac.txt"), mac_file()).expect("write blake3-mac.txt");
}
