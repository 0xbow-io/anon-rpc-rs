use std::path::Path;

use sha2_hmac::{
    HashFunction, Hmac, MaskTooLong, SHA224_IV, SHA256_IV, SHA384_IV, SHA512_224_IV, SHA512_256_IV,
    SHA512_IV, Sha224, Sha256, Sha384, Sha512, Sha512_224, Sha512_256, mgf1, sha256_compress,
    sha512_compress,
};

#[path = "../../../tests/kat_reader.rs"]
mod reader;
#[cfg(all(
    target_pointer_width = "64",
    any(target_os = "linux", target_os = "android", target_vendor = "apple")
))]
mod reserved;

use reader::{Fields, Outcome, PastUsize, Verdict, by_hash, bytes, length, sized};

const REACH: [(&str, usize); 16] = [
    ("constant", 6),
    ("finish", 5),
    ("hmac", 435),
    ("hmac-trunc", 105),
    ("mgf1", 258),
    ("pad1024", 8),
    ("pad512", 4),
    ("sha224", 345),
    ("sha256", 348),
    ("sha256-compress", 70),
    ("sha384", 347),
    ("sha512", 347),
    ("sha512-224", 338),
    ("sha512-256", 338),
    ("sha512-compress", 76),
    ("sha512-iv", 2),
];

#[cfg(all(
    target_pointer_width = "64",
    any(target_os = "linux", target_os = "android", target_vendor = "apple")
))]
const VEC_LEN_MAX: usize = 1 << 30;

const SKIPPED: usize = 384 + 889 + 2;

#[test]
fn known_answers() {
    reader::known_answers(&REACH, SKIPPED, evaluate);
    #[cfg(target_arch = "aarch64")]
    {
        assert_eq!(
            sha2_hmac::sha256_accelerated(),
            std::arch::is_aarch64_feature_detected!("sha2"),
            "the vectors run the SHA-256 instructions where the CPU has them"
        );
        assert_eq!(
            sha2_hmac::sha512_accelerated(),
            std::arch::is_aarch64_feature_detected!("sha3"),
            "the vectors run the SHA-512 instructions where the CPU has them"
        );
    }
    #[cfg(target_arch = "x86_64")]
    assert_eq!(
        sha2_hmac::sha256_accelerated(),
        std::arch::is_x86_feature_detected!("sha")
            && std::arch::is_x86_feature_detected!("sse2")
            && std::arch::is_x86_feature_detected!("ssse3")
            && std::arch::is_x86_feature_detected!("sse4.1"),
        "the vectors run SHA-NI where the CPU has it"
    );
}

#[test]
#[ignore = "hashes 12 messages of 0.5 to 1.6 GB"]
fn long_messages() {
    const PIECE: usize = 1 << 20;
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../lean/vectors-long/fips180-additional-long.txt");
    let text = std::fs::read_to_string(path).expect("the vector file is readable");
    let mut checked = 0;
    for line in text
        .lines()
        .filter(|l| !l.starts_with('#') && !l.trim().is_empty())
    {
        let mut words = line.split_whitespace();
        assert_eq!(words.next(), Some("stream"));
        let fields: Fields<'_> = words
            .map(|word| word.split_once('=').expect("a field is key=value"))
            .collect();
        let unit = bytes(fields["unit"]);
        let count: usize = fields["count"].parse().expect("a count");
        let piece = unit.repeat(PIECE);
        macro_rules! stream {
            ($hasher:ty) => {{
                let mut hasher = <$hasher>::new();
                let mut left = count;
                while left > 0 {
                    let take = left.min(PIECE);
                    hasher.update(&piece[..take]);
                    left -= take;
                }
                hasher.finalize().to_vec()
            }};
        }
        let got = match fields["hash"] {
            "sha224" => stream!(Sha224),
            "sha256" => stream!(Sha256),
            "sha384" => stream!(Sha384),
            "sha512" => stream!(Sha512),
            other => panic!("unknown hash {other}"),
        };
        assert_eq!(got, bytes(fields["md"]), "{line}");
        checked += 1;
    }
    assert_eq!(checked, 12, "every long message");
}

fn evaluate(function: &str, fields: &Fields<'_>) -> Verdict {
    let field = |key: &str| bytes(fields.get(key).unwrap_or_else(|| panic!("no field {key}")));
    let digest = |f: fn(&[u8]) -> Vec<u8>| (Some(f(&field("msg"))), Some(field("md")));
    Verdict::Checked(match function {
        "sha224" => digest(|m| sha2_hmac::sha224(m).to_vec()),
        "sha256" => digest(|m| sha2_hmac::sha256(m).to_vec()),
        "sha384" => digest(|m| sha2_hmac::sha384(m).to_vec()),
        "sha512" => digest(|m| sha2_hmac::sha512(m).to_vec()),
        "sha512-224" => digest(|m| sha2_hmac::sha512_224(m).to_vec()),
        "sha512-256" => digest(|m| sha2_hmac::sha512_256(m).to_vec()),
        "sha256-compress" => {
            let mut state = words32(&field("state"));
            sha256_compress(&mut state, &[block(&field("block"))]);
            (Some(be32(&state)), Some(field("out")))
        }
        "sha512-compress" => {
            let mut state = words64(&field("state"));
            sha512_compress(&mut state, &[block(&field("block"))]);
            (Some(be64(&state)), Some(field("out")))
        }
        "sha256-rounds" | "sha512-rounds" => return Verdict::Unchecked,
        "hkdf-extract" | "hkdf-expand" | "hkdf" => return Verdict::Elsewhere,
        "pad512" => padding(fields, 64),
        "pad1024" => padding(fields, 128),
        "constant" => {
            return constant(fields).map_or(Verdict::Unchecked, Verdict::Checked);
        }
        "sha512-iv" => (Some(sha512_iv(fields)), Some(field("iv"))),
        "finish" => (Some(finish(fields)), Some(field("md"))),
        "hmac" | "hmac-trunc" => {
            let tag = field("mac");
            let got = by_hash!(fields, H => hmac::<H>(&field("key"), &field("msg"), &tag));
            (Some(got), Some(tag))
        }
        "mgf1" => return sized(fields, by_hash!(fields, H => mask::<H>(fields)), "mask"),
        _ => panic!("unknown function {function}"),
    })
}

fn hmac<H: HashFunction>(key: &[u8], msg: &[u8], expected: &[u8]) -> Vec<u8> {
    let mut mac = Hmac::<H>::new(key);
    mac.update(msg);
    let tag = mac.clone().finalize();
    let mut split = Hmac::<H>::new(key);
    split.update(&msg[..msg.len() / 2]);
    split.update(&msg[msg.len() / 2..]);
    assert_eq!(split.finalize(), tag, "a split message gives the same tag");
    let got = tag.as_ref()[..expected.len().min(H::OUTPUT_LEN)].to_vec();
    if got == expected {
        let verify = |t: &[u8]| {
            if t.len() == H::OUTPUT_LEN {
                mac.clone().verify(t)
            } else {
                mac.clone().verify_truncated(t)
            }
        };
        assert!(verify(expected).is_ok(), "the matching tag verifies");
        let mut forged = expected.to_vec();
        forged[expected.len() - 1] ^= 1;
        assert!(verify(&forged).is_err(), "a flipped tag doesn't verify");
    }
    got
}

fn mask<H: HashFunction>(fields: &Fields<'_>) -> Result<Option<Vec<u8>>, PastUsize> {
    let len = length(fields)?;
    #[cfg(all(
        target_pointer_width = "64",
        any(target_os = "linux", target_os = "android", target_vendor = "apple")
    ))]
    if len > VEC_LEN_MAX {
        let seed = bytes(fields["seed"]);
        return Ok(reserved::with_reserved(len, |mask| {
            mgf1::<H>(&seed, mask).ok().map(|()| mask.to_vec())
        }));
    }
    let mut mask = vec![0u8; len];
    Ok(match mgf1::<H>(&bytes(fields["seed"]), &mut mask) {
        Ok(()) => Some(mask),
        Err(MaskTooLong) => None,
    })
}

fn padding(fields: &Fields<'_>, block_len: usize) -> Outcome {
    let msg = bytes(fields["msg"]);
    let blocks = bytes(fields["blocks"]);
    assert!(blocks.len().is_multiple_of(block_len), "whole blocks");
    if block_len == 64 {
        let mut state = SHA256_IV;
        let blocks: Vec<[u8; 64]> = blocks.chunks(64).map(block).collect();
        sha256_compress(&mut state, &blocks);
        (Some(be32(&state)), Some(sha2_hmac::sha256(&msg).to_vec()))
    } else {
        let mut state = SHA512_IV;
        let blocks: Vec<[u8; 128]> = blocks.chunks(128).map(block).collect();
        sha512_compress(&mut state, &blocks);
        (Some(be64(&state)), Some(sha2_hmac::sha512(&msg).to_vec()))
    }
}

fn constant(fields: &Fields<'_>) -> Option<Outcome> {
    let ours = match fields["name"] {
        "H0_224" => be32(&SHA224_IV),
        "H0_256" => be32(&SHA256_IV),
        "H0_384" => be64(&SHA384_IV),
        "H0_512" => be64(&SHA512_IV),
        "H0_512_224" => be64(&SHA512_224_IV),
        "H0_512_256" => be64(&SHA512_256_IV),
        "K256" | "K512" => return None,
        other => panic!("unknown constant {other}"),
    };
    Some((Some(ours), Some(bytes(fields["words"]))))
}

fn sha512_iv(fields: &Fields<'_>) -> Vec<u8> {
    let mut iv = SHA512_IV;
    for word in &mut iv {
        *word ^= 0xa5a5_a5a5_a5a5_a5a5;
    }
    let mut hasher = Sha512::from_state(iv, 0);
    hasher.update(format!("SHA-512/{}", fields["t"]).as_bytes());
    hasher.finalize().to_vec()
}

fn finish(fields: &Fields<'_>) -> Vec<u8> {
    let state = bytes(fields["state"]);
    let tail = bytes(fields["tail"]);
    let len: u64 = fields["len"].parse().expect("a length");
    let done = len - tail.len() as u64;
    macro_rules! resume {
        ($hasher:ty, $words:ident, $block:expr) => {{
            assert!(done.is_multiple_of($block), "whole blocks before the tail");
            let mut hasher = <$hasher>::from_state($words(&state), done / $block);
            hasher.update(&tail);
            hasher.finalize().to_vec()
        }};
    }
    match fields["hash"] {
        "sha224" => resume!(Sha224, words32, 64),
        "sha256" => resume!(Sha256, words32, 64),
        "sha384" => resume!(Sha384, words64, 128),
        "sha512" => resume!(Sha512, words64, 128),
        "sha512-224" => resume!(Sha512_224, words64, 128),
        "sha512-256" => resume!(Sha512_256, words64, 128),
        other => panic!("unknown hash {other}"),
    }
}

fn block<const N: usize>(bytes: &[u8]) -> [u8; N] {
    bytes.try_into().expect("a whole block")
}

fn words32(bytes: &[u8]) -> [u32; 8] {
    std::array::from_fn(|i| u32::from_be_bytes(bytes[4 * i..4 * i + 4].try_into().expect("4")))
}

fn words64(bytes: &[u8]) -> [u64; 8] {
    std::array::from_fn(|i| u64::from_be_bytes(bytes[8 * i..8 * i + 8].try_into().expect("8")))
}

fn be32(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_be_bytes()).collect()
}

fn be64(words: &[u64]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_be_bytes()).collect()
}
