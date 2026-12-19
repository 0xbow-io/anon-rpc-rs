use aes_gcm::ctr::Ctr;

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
    for (key, ciphertext) in SP800_38A {
        let key = hex(key);
        let expected = hex(ciphertext);
        let mut whole = hex(PLAINTEXT);
        Ctr::new(&key, &iv).apply(&mut whole);
        assert_eq!(whole, expected);
        for split in [1, 7, 15, 16, 17, 33, 63] {
            let mut pieces = hex(PLAINTEXT);
            let mut ctr = Ctr::new(&key, &iv);
            for chunk in pieces.chunks_mut(split) {
                ctr.apply(chunk);
            }
            assert_eq!(pieces, expected, "split {split}");
        }
    }
}

#[test]
fn counter_wraps_at_two_to_the_128() {
    let key = hex(SP800_38A[0].0);
    let mut across = [0u8; 32];
    Ctr::new(&key, &[0xff; 16]).apply(&mut across);
    let mut last = [0u8; 16];
    Ctr::new(&key, &[0xff; 16]).apply(&mut last);
    let mut first = [0u8; 16];
    Ctr::new(&key, &[0; 16]).apply(&mut first);
    assert_eq!(across[..16], last);
    assert_eq!(across[16..], first);
}

#[test]
fn counter_carries_out_of_its_low_word() {
    let key = hex(SP800_38A[0].0);
    let mut ivs = [[0x5a; 16]; 3];
    ivs[0][12..].copy_from_slice(&[0xff, 0xff, 0xff, 0xfd]);
    ivs[1][12..].copy_from_slice(&[0; 4]);
    ivs[2] = [0xff; 16];
    for iv in ivs {
        let mut whole = [0u8; 509];
        Ctr::new(&key, &iv).apply(&mut whole);
        let mut blocks = [0u8; 509];
        let mut ctr = Ctr::new(&key, &iv);
        for chunk in blocks.chunks_mut(16) {
            ctr.apply(chunk);
        }
        assert_eq!(whole, blocks, "iv {iv:02x?}");
        let mut counter = u128::from_be_bytes(iv);
        for chunk in blocks.chunks(16) {
            let mut one = [0u8; 16];
            Ctr::new(&key, &counter.to_be_bytes()).apply(&mut one);
            assert_eq!(chunk, &one[..chunk.len()]);
            counter = counter.wrapping_add(1);
        }
    }
}
