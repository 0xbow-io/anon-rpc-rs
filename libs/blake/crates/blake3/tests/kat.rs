const VECTORS: &str = include_str!("../../../vectors/blake3.txt");
const MAC_VECTORS: &str = include_str!("../../../vectors/blake3-mac.txt");
const KEY: &[u8; 32] = b"whats the Elvish word for friend";
const CONTEXT: &str = "BLAKE3 2019-12-27 16:29:52 test vectors context";
const SPLITS: [usize; 6] = [1, 63, 64, 1023, 1024, 4097];

fn unhex(text: &str) -> Vec<u8> {
    assert!(text.len().is_multiple_of(2), "whole bytes of hex");
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).expect("hex digits"))
        .collect()
}

fn lines(text: &str) -> impl Iterator<Item = Vec<&str>> {
    text.lines()
        .filter(|line| !line.starts_with('#') && !line.is_empty())
        .map(|line| line.split(' ').collect())
}

fn input(len: usize) -> Vec<u8> {
    (0..len)
        .map(|i| u8::try_from(i % 251).expect("below 251"))
        .collect()
}

fn seeded(len: usize, seed: u8) -> Vec<u8> {
    (0..len)
        .map(|i| {
            u8::try_from(i % 256)
                .expect("below 256")
                .wrapping_mul(7)
                .wrapping_add(seed)
        })
        .collect()
}

fn check_reader(hasher: &blake3::Hasher, data: &[u8], expected: &[u8]) {
    let mut whole = vec![0u8; expected.len()];
    hasher
        .finalize_xof()
        .fill(&mut whole)
        .expect("short output");
    assert_eq!(whole, expected);
    assert_eq!(hasher.finalize().as_slice(), &expected[..32]);
    for offset in [1, 31, 64, 65, 100] {
        let mut reader = hasher.finalize_xof();
        reader.set_position(offset as u64);
        let mut tail = vec![0u8; expected.len() - offset];
        reader.fill(&mut tail).expect("short output");
        assert_eq!(tail, expected[offset..], "output read from offset {offset}");
    }
    for split in SPLITS.into_iter().filter(|&s| s < data.len()) {
        let mut pieces = hasher.clone();
        pieces.reset().update(&data[..split]).update(&data[split..]);
        assert_eq!(
            pieces.finalize().as_slice(),
            &expected[..32],
            "split at {split}"
        );
    }
}

#[test]
fn official_recipe_vectors() {
    let mut cases = 0;
    for fields in lines(VECTORS) {
        let [len, hash, keyed, derived] = fields[..] else {
            panic!("four fields in {fields:?}");
        };
        let data = input(len.parse().expect("a length"));
        let (hash, keyed, derived) = (unhex(hash), unhex(keyed), unhex(derived));
        assert_eq!(blake3::hash(&data).as_slice(), &hash[..32]);
        assert_eq!(blake3::keyed_hash(KEY, &data).as_slice(), &keyed[..32]);
        assert_eq!(
            blake3::derive_key(CONTEXT, &data).as_slice(),
            &derived[..32]
        );
        let mut xof = vec![0u8; hash.len()];
        blake3::hash_xof(&data, &mut xof);
        assert_eq!(xof, hash);
        let mut hasher = blake3::Hasher::new();
        hasher.update(&data);
        check_reader(&hasher, &data, &hash);
        let mut hasher = blake3::Hasher::new_keyed(KEY);
        hasher.update(&data);
        check_reader(&hasher, &data, &keyed);
        let mut hasher = blake3::Hasher::new_derive_key(CONTEXT);
        hasher.update(&data);
        check_reader(&hasher, &data, &derived);
        cases += 1;
    }
    assert_eq!(cases, 35);
}

#[test]
fn published_empty_input_digest() {
    let expected = unhex("af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262");
    assert_eq!(blake3::hash(b"").as_slice(), expected);
}

#[test]
fn hmac_and_hkdf_vectors() {
    let mut cases = 0;
    for fields in lines(MAC_VECTORS) {
        match fields[..] {
            ["hmac", key_len, msg_len, tag] => {
                let key = seeded(key_len.parse().expect("a length"), 1);
                let msg = seeded(msg_len.parse().expect("a length"), 5);
                let tag = unhex(tag);
                assert_eq!(blake3::hmac(&key, &msg).as_slice(), tag);
                let mut mac = blake3::Hmac::new(&key);
                mac.update(&msg);
                assert!(mac.verify(&tag).is_ok());
                assert!(blake3::hmac_verify(&key, &msg, &tag[..31]).is_err());
            }
            ["hkdf", salt, ikm_len, info_len, okm_len, okm] => {
                let salt = (salt != "-").then(|| seeded(salt.parse().expect("a length"), 2));
                let ikm = seeded(ikm_len.parse().expect("a length"), 3);
                let info = seeded(info_len.parse().expect("a length"), 4);
                let mut out = vec![0u8; okm_len.parse().expect("a length")];
                blake3::hkdf(salt.as_deref(), &ikm, &info, &mut out).expect("in bounds");
                assert_eq!(out, unhex(okm));
            }
            _ => panic!("unknown line {fields:?}"),
        }
        cases += 1;
    }
    assert_eq!(cases, 65);
}
