const VECTORS: &str = include_str!("../../../vectors/blake2b.txt");
const RFC_7693_ABC: &str = "ba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d1\
                            7d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923";
const RFC_7693_SELFTEST: &str = "c23a7800d98123bd10f506c61e29da5603d763b8bbad2e737f5e765a7bccd475";

fn unhex(text: &str) -> Vec<u8> {
    assert!(text.len().is_multiple_of(2), "whole bytes of hex");
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).expect("hex digits"))
        .collect()
}

fn counting(len: usize) -> Vec<u8> {
    (0..len)
        .map(|i| u8::try_from(i % 256).expect("below 256"))
        .collect()
}

fn streamed(key: &[u8], out_len: usize, data: &[u8], split: usize) -> Vec<u8> {
    let mut hasher = blake2::Blake2b::new_keyed(key, out_len).expect("valid lengths");
    hasher.update(&data[..split]).update(&data[split..]);
    let mut out = vec![0u8; out_len];
    hasher.finalize_into(&mut out).expect("the declared length");
    out
}

#[test]
fn reference_vectors() {
    let mut cases = 0;
    for line in VECTORS.lines().filter(|line| !line.starts_with('#')) {
        let fields: Vec<&str> = line.split(' ').collect();
        let [key_len, out_len, in_len, digest] = fields[..] else {
            panic!("four fields in {line}");
        };
        let key = counting(key_len.parse().expect("a length"));
        let data = counting(in_len.parse().expect("a length"));
        let digest = unhex(digest);
        let mut out = vec![0u8; out_len.parse().expect("a length")];
        blake2::blake2b(&mut out, &key, &data).expect("valid lengths");
        assert_eq!(out, digest, "key {key_len} out {out_len} in {in_len}");
        for split in [0, data.len() / 2, data.len()] {
            assert_eq!(
                streamed(&key, out.len(), &data, split),
                digest,
                "split at {split}"
            );
        }
        if key.is_empty() && out.len() == 64 {
            assert_eq!(blake2::blake2b_512(&data).as_slice(), digest);
        }
        if let (Ok(key), 32) = (<&[u8; 64]>::try_from(key.as_slice()), out.len()) {
            assert_eq!(blake2::blake2b_mac_256(key, &data).as_slice(), digest);
        }
        cases += 1;
    }
    assert_eq!(cases, 3 * 257 + 65 * 3 * 2);
}

#[test]
fn rfc_7693_appendix_a() {
    assert_eq!(blake2::blake2b_512(b"abc").as_slice(), unhex(RFC_7693_ABC));
}

fn selftest_sequence(len: usize, seed: u32) -> Vec<u8> {
    let mut a = 0xDEAD_4BAD_u32.wrapping_mul(seed);
    let mut b = 1u32;
    (0..len)
        .map(|_| {
            let t = a.wrapping_add(b);
            a = b;
            b = t;
            t.to_be_bytes()[0]
        })
        .collect()
}

#[test]
fn rfc_7693_appendix_e_selftest() {
    let mut outer = blake2::Blake2b::new(32).expect("a valid length");
    for out_len in [20, 32, 48, 64] {
        for in_len in [0, 3, 128, 129, 255, 1024] {
            let data = selftest_sequence(in_len, u32::try_from(in_len).expect("small"));
            let mut digest = vec![0u8; out_len];
            blake2::blake2b(&mut digest, &[], &data).expect("valid lengths");
            outer.update(&digest);
            let key = selftest_sequence(out_len, u32::try_from(out_len).expect("small"));
            blake2::blake2b(&mut digest, &key, &data).expect("valid lengths");
            outer.update(&digest);
        }
    }
    let mut result = [0u8; 32];
    outer
        .finalize_into(&mut result)
        .expect("the declared length");
    assert_eq!(result.as_slice(), unhex(RFC_7693_SELFTEST));
}

#[test]
fn rejected_lengths() {
    let mut out = [0u8; 65];
    assert_eq!(
        blake2::blake2b(&mut out, &[], b""),
        Err(blake2::ParamError::OutputLength)
    );
    assert_eq!(
        blake2::blake2b(&mut out[..0], &[], b""),
        Err(blake2::ParamError::OutputLength)
    );
    let key = [0u8; 65];
    assert_eq!(
        blake2::blake2b(&mut out[..32], &key, b""),
        Err(blake2::ParamError::KeyLength)
    );
}
