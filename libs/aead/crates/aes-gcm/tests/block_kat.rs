use aes_gcm::block::{Aes128Dec, Aes128Enc};
use aes_gcm::polyval::Polyval;

fn hex<const N: usize>(text: &str) -> [u8; N] {
    let bytes: Vec<u8> = (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap())
        .collect();
    bytes.try_into().unwrap()
}

type Ciphers = (fn(&[u8; 16]) -> Aes128Enc, fn(&[u8; 16]) -> Aes128Dec);

const ENGINES: &[Ciphers] = &[
    (Aes128Enc::new, Aes128Dec::new),
    #[cfg(feature = "kat")]
    (Aes128Enc::portable, Aes128Dec::portable),
];

const FIPS_197_C1: (&str, &str, &str) = (
    "000102030405060708090a0b0c0d0e0f",
    "00112233445566778899aabbccddeeff",
    "69c4e0d86a7b0430d8cdb78070b4c55a",
);

const SP800_38A_F1_KEY: &str = "2b7e151628aed2a6abf7158809cf4f3c";

const SP800_38A_F1: [(&str, &str); 4] = [
    (
        "6bc1bee22e409f96e93d7e117393172a",
        "3ad77bb40d7a3660a89ecaf32466ef97",
    ),
    (
        "ae2d8a571e03ac9c9eb76fac45af8e51",
        "f5d3d58503b9699de785895a96fdbaaf",
    ),
    (
        "30c81c46a35ce411e5fbc1191a0a52ef",
        "43b1cd7f598ece23881b00e3ed030688",
    ),
    (
        "f69f2445df4f9b17ad2b417be66c3710",
        "7b0c785e27e8ad3f8223207104725dd4",
    ),
];

fn check(enc: &Aes128Enc, dec: &Aes128Dec, plain: [u8; 16], cipher: [u8; 16]) {
    let mut block = plain;
    enc.encrypt(&mut block);
    assert_eq!(block, cipher);
    dec.decrypt(&mut block);
    assert_eq!(block, plain);
}

#[test]
fn aes128_fips_197_and_sp800_38a_ecb() {
    for (enc, dec) in ENGINES {
        let (key, plain, cipher) = FIPS_197_C1;
        let key = hex(key);
        check(&enc(&key), &dec(&key), hex(plain), hex(cipher));
        let key = hex(SP800_38A_F1_KEY);
        let (enc, dec) = (enc(&key), dec(&key));
        for (plain, cipher) in SP800_38A_F1 {
            check(&enc, &dec, hex(plain), hex(cipher));
        }
    }
}

#[test]
fn aes128_decrypt_inverts_encrypt_under_many_keys() {
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = || {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1);
        state.to_le_bytes()
    };
    for _ in 0..64 {
        let key: [u8; 16] = [next(), next()].concat().try_into().unwrap();
        let plain: [u8; 16] = [next(), next()].concat().try_into().unwrap();
        let mut expected = None;
        for (enc, dec) in ENGINES {
            let mut block = plain;
            enc(&key).encrypt(&mut block);
            assert_eq!(*expected.get_or_insert(block), block);
            dec(&key).decrypt(&mut block);
            assert_eq!(block, plain);
        }
    }
}

type Hashers = fn(&[u8; 16]) -> Polyval;

const POLYVALS: &[Hashers] = &[
    Polyval::new,
    #[cfg(feature = "kat")]
    Polyval::portable,
];

#[test]
fn polyval_rfc8452_appendix_a() {
    let h = hex("25629347589242761d31f826ba4b757b");
    let x = [
        hex("4f4f95668c83dfb6401762bb2d01a262"),
        hex("d1a24ddd2721d006bbe45f20d3c9f362"),
    ];
    for keyed in POLYVALS {
        let polyval = keyed(&h);
        assert_eq!(
            polyval.hash(&x),
            hex::<16>("f7a3b47b846119fae5b7866cf5e5b77e")
        );
        assert_eq!(polyval.hash(&[x[0]]), polyval.hash_one(&x[0]));
    }
}

#[test]
fn polyval_engines_agree_on_long_inputs() {
    let mut blocks = [[0u8; 16]; 32];
    for (i, block) in blocks.iter_mut().enumerate() {
        for (j, octet) in block.iter_mut().enumerate() {
            *octet = u8::try_from((i * 37 + j * 11 + 5) % 256).unwrap();
        }
    }
    let h = hex("25629347589242761d31f826ba4b757b");
    let first = Polyval::new(&h).hash(&blocks);
    for keyed in POLYVALS {
        assert_eq!(keyed(&h).hash(&blocks), first);
    }
    let mut running = [0u8; 16];
    let polyval = Polyval::new(&h);
    for block in &blocks {
        for (r, b) in running.iter_mut().zip(block) {
            *r ^= b;
        }
        running = polyval.hash_one(&running);
    }
    assert_eq!(running, first);
}

fn chained<const N: usize>(h: &[u8; 16]) {
    let mut blocks = [[0u8; 16]; N];
    for (i, block) in blocks.iter_mut().enumerate() {
        for (j, octet) in block.iter_mut().enumerate() {
            *octet = u8::try_from((i * 91 + j * 13 + 1) % 256).unwrap();
        }
    }
    let one = aes_gcm::polyval::PolyvalBlock::new(h);
    let mut running = [0u8; 16];
    for block in &blocks {
        for (r, b) in running.iter_mut().zip(block) {
            *r ^= b;
        }
        running = one.hash_one(&running);
    }
    for keyed in POLYVALS {
        assert_eq!(keyed(h).hash(&blocks), running, "{N} blocks");
    }
}

#[test]
fn polyval_every_group_length_matches_one_block_at_a_time() {
    let h = hex("25629347589242761d31f826ba4b757b");
    chained::<1>(&h);
    chained::<2>(&h);
    chained::<3>(&h);
    chained::<4>(&h);
    chained::<5>(&h);
    chained::<6>(&h);
    chained::<7>(&h);
    chained::<9>(&h);
    chained::<32>(&h);
}

#[test]
fn polyval_padded_matches_the_assembled_blocks() {
    let h = hex("25629347589242761d31f826ba4b757b");
    let text: Vec<u8> = (0..200u32)
        .map(|i| u8::try_from((i * 29 + 3) % 251).unwrap())
        .collect();
    for keyed in POLYVALS {
        let polyval = keyed(&h);
        for lead_count in 0..=3 {
            for rest_len in 0..=text.len() {
                let lead: Vec<[u8; 16]> = (0..lead_count)
                    .map(|i| [u8::try_from(i).unwrap() + 1; 16])
                    .collect();
                let mut whole: Vec<u8> = lead.as_flattened().to_vec();
                whole.extend_from_slice(&text[..rest_len]);
                whole.resize(whole.len().next_multiple_of(16), 0);
                let mut running = [0u8; 16];
                for block in whole.chunks(16) {
                    for (r, b) in running.iter_mut().zip(block) {
                        *r ^= b;
                    }
                    running = polyval.hash_one(&running);
                }
                assert_eq!(polyval.hash_padded(&lead, &text[..rest_len]), running);
            }
        }
    }
}
