use sha2_hmac::{
    SHA224_IV, SHA256_BLOCK_LEN, SHA256_IV, SHA384_IV, SHA512_BLOCK_LEN, SHA512_IV, Sha224, Sha256,
    Sha384, Sha512, hmac, mgf1, sha256_compress, sha256_compress_pair, sha256_compress_portable,
    sha512_compress, sha512_compress_portable,
};

const CASES: usize = 20_000;
const MAX_BLOCKS: u64 = 4;
const MAC_CASES: usize = 4_000;
const MAX_INPUT: u64 = 300;
const MAX_MASK: u64 = 520;

fn next(seed: &mut u64) -> u64 {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    *seed
}

fn blocks<const N: usize>(seed: &mut u64) -> Vec<[u8; N]> {
    let count = 1 + next(seed) % MAX_BLOCKS;
    (0..count)
        .map(|_| core::array::from_fn(|_| next(seed).to_le_bytes()[0]))
        .collect()
}

fn main() {
    let mut seed = 0x9e37_79b9_7f4a_7c15_u64;
    for case in 0..CASES {
        compare_compressions(case, &mut seed);
    }
    for case in 0..MAC_CASES {
        compare_macs(case, &mut seed);
    }
    println!(
        "{CASES} cases: the dispatched and paired compressions match the portable ones; \
         {MAC_CASES} cases: HMAC and MGF1 match references on the portable compressions"
    );
}

fn compare_compressions(case: usize, seed: &mut u64) {
    let data = blocks::<SHA256_BLOCK_LEN>(seed);
    let start: [u32; 8] =
        core::array::from_fn(|_| u32::try_from(next(seed) >> 32).expect("32 bits"));
    let (mut dispatched, mut portable) = (start, start);
    sha256_compress(&mut dispatched, &data);
    sha256_compress_portable(&mut portable, &data);
    assert_eq!(dispatched, portable, "case {case}: SHA-256 compression");

    let block_a: [u8; SHA256_BLOCK_LEN] = core::array::from_fn(|_| next(seed).to_le_bytes()[0]);
    let block_b: [u8; SHA256_BLOCK_LEN] = core::array::from_fn(|_| next(seed).to_le_bytes()[0]);
    let other: [u32; 8] =
        core::array::from_fn(|_| u32::try_from(next(seed) >> 32).expect("32 bits"));
    let (mut pair_a, mut pair_b) = (start, other);
    sha256_compress_pair(&mut pair_a, &block_a, &mut pair_b, &block_b);
    let (mut portable_a, mut portable_b) = (start, other);
    sha256_compress_portable(&mut portable_a, &[block_a]);
    sha256_compress_portable(&mut portable_b, &[block_b]);
    assert_eq!(
        (pair_a, pair_b),
        (portable_a, portable_b),
        "case {case}: paired SHA-256 compression"
    );

    let data = blocks::<SHA512_BLOCK_LEN>(seed);
    let start: [u64; 8] = core::array::from_fn(|_| next(seed));
    let (mut dispatched, mut portable) = (start, start);
    sha512_compress(&mut dispatched, &data);
    sha512_compress_portable(&mut portable, &data);
    assert_eq!(dispatched, portable, "case {case}: SHA-512 compression");
}

fn compare_macs(case: usize, seed: &mut u64) {
    let key = bytes(seed, MAX_INPUT);
    let text = bytes(seed, MAX_INPUT);
    let mask_len = usize::try_from(next(seed) % MAX_MASK).expect("small");
    assert_eq!(
        hmac::<Sha256>(&key, &text).to_vec(),
        reference_hmac(Iv::Sha256(SHA256_IV), 32, &key, &text),
        "case {case}: HMAC-SHA-256"
    );
    assert_eq!(
        hmac::<Sha512>(&key, &text).to_vec(),
        reference_hmac(Iv::Sha512(SHA512_IV), 64, &key, &text),
        "case {case}: HMAC-SHA-512"
    );
    assert_eq!(
        hmac::<Sha384>(&key, &text).to_vec(),
        reference_hmac(Iv::Sha512(SHA384_IV), 48, &key, &text),
        "case {case}: HMAC-SHA-384"
    );
    for (name, iv, len) in [
        ("SHA-256", Iv::Sha256(SHA256_IV), 32),
        ("SHA-224", Iv::Sha256(SHA224_IV), 28),
        ("SHA-512", Iv::Sha512(SHA512_IV), 64),
        ("SHA-384", Iv::Sha512(SHA384_IV), 48),
    ] {
        let mut mask = vec![0u8; mask_len];
        match name {
            "SHA-256" => mgf1::<Sha256>(&key, &mut mask),
            "SHA-224" => mgf1::<Sha224>(&key, &mut mask),
            "SHA-512" => mgf1::<Sha512>(&key, &mut mask),
            _ => mgf1::<Sha384>(&key, &mut mask),
        }
        .expect("within the bound");
        assert_eq!(
            mask,
            reference_mgf1(&iv, len, &key, mask_len),
            "case {case}: MGF1 with {name}"
        );
    }
}

fn bytes(seed: &mut u64, max: u64) -> Vec<u8> {
    let len = next(seed) % max;
    (0..len).map(|_| next(seed).to_le_bytes()[0]).collect()
}

#[derive(Clone, Copy)]
enum Iv {
    Sha256([u32; 8]),
    Sha512([u64; 8]),
}

fn reference_hash(iv: &Iv, len: usize, message: &[u8]) -> Vec<u8> {
    match *iv {
        Iv::Sha256(mut state) => {
            let mut padded = message.to_vec();
            padded.push(0x80);
            while padded.len() % SHA256_BLOCK_LEN != SHA256_BLOCK_LEN - 8 {
                padded.push(0);
            }
            padded.extend_from_slice(&(message.len() as u64 * 8).to_be_bytes());
            sha256_compress_portable(&mut state, padded.as_chunks().0);
            state
                .iter()
                .flat_map(|w| w.to_be_bytes())
                .take(len)
                .collect()
        }
        Iv::Sha512(mut state) => {
            let mut padded = message.to_vec();
            padded.push(0x80);
            while padded.len() % SHA512_BLOCK_LEN != SHA512_BLOCK_LEN - 16 {
                padded.push(0);
            }
            padded.extend_from_slice(&(message.len() as u128 * 8).to_be_bytes());
            sha512_compress_portable(&mut state, padded.as_chunks().0);
            state
                .iter()
                .flat_map(|w| w.to_be_bytes())
                .take(len)
                .collect()
        }
    }
}

fn reference_hmac(iv: Iv, len: usize, key: &[u8], text: &[u8]) -> Vec<u8> {
    let block = match iv {
        Iv::Sha256(_) => SHA256_BLOCK_LEN,
        Iv::Sha512(_) => SHA512_BLOCK_LEN,
    };
    let mut k0 = if key.len() > block {
        reference_hash(&iv, len, key)
    } else {
        key.to_vec()
    };
    k0.resize(block, 0);
    let mut inner: Vec<u8> = k0.iter().map(|b| b ^ 0x36).collect();
    inner.extend_from_slice(text);
    let mut outer: Vec<u8> = k0.iter().map(|b| b ^ 0x5c).collect();
    outer.extend_from_slice(&reference_hash(&iv, len, &inner));
    reference_hash(&iv, len, &outer)
}

fn reference_mgf1(iv: &Iv, len: usize, seed: &[u8], mask_len: usize) -> Vec<u8> {
    let mut mask = Vec::new();
    let mut counter: u32 = 0;
    while mask.len() < mask_len {
        let mut block = seed.to_vec();
        block.extend_from_slice(&counter.to_be_bytes());
        mask.extend_from_slice(&reference_hash(iv, len, &block));
        counter += 1;
    }
    mask.truncate(mask_len);
    mask
}
