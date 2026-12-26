mod common;

use common::{arr, hex, records};
use ml_kem::keccak::sha3_256;

fn sha3_hex(data: &[u8]) -> Vec<u8> {
    sha3_256(data).to_vec()
}

macro_rules! suites {
    ($name:ident, $set:ident, $suffix:literal, keygen = $keygen:literal, encaps = $encaps:literal,
     decaps = $decaps:literal, checks = $checks:literal, wp_keygen = $wp_keygen:literal,
     wp_mlkem = $wp_mlkem:literal, wp_valid = $wp_valid:literal, wp_encaps = $wp_encaps:literal,
     wp_semi = $wp_semi:literal) => {
        mod $name {
            use super::*;
            use ml_kem::$set::{
                CIPHERTEXT_LEN, DECAPSULATION_KEY_LEN, DecapsulationKey, ENCAPSULATION_KEY_LEN,
                EncapsulationKey, Error,
            };

            #[test]
            fn acvp_keygen() {
                let mut n = 0;
                for r in records(include_str!(concat!("data/acvp_keygen", $suffix, ".txt"))) {
                    let mut seed = [0u8; 64];
                    seed[..32].copy_from_slice(&hex(r[1]));
                    seed[32..].copy_from_slice(&hex(r[2]));
                    let dk = DecapsulationKey::from_seed(&seed);
                    let ek = dk.encapsulation_key().as_bytes();
                    assert_eq!(sha3_hex(ek), hex(r[3]), "tcId {}", r[0]);
                    assert_eq!(sha3_hex(&dk.to_bytes()), hex(r[4]), "tcId {}", r[0]);
                    n += 1;
                }
                assert_eq!(n, $keygen);
            }

            #[test]
            fn acvp_encaps() {
                let mut n = 0;
                for r in records(include_str!(concat!("data/acvp_encaps", $suffix, ".txt"))) {
                    let ek = EncapsulationKey::from_bytes(arr(&hex(r[1])).unwrap()).unwrap();
                    let (ct, ss) = ek.encapsulate_derand(arr(&hex(r[2])).unwrap());
                    assert_eq!(sha3_hex(&ct), hex(r[3]), "tcId {}", r[0]);
                    assert_eq!(ss.as_bytes().as_slice(), hex(r[4]), "tcId {}", r[0]);
                    n += 1;
                }
                assert_eq!(n, $encaps);
            }

            #[test]
            fn acvp_decaps() {
                let mut n = 0;
                for r in records(include_str!(concat!("data/acvp_decaps", $suffix, ".txt"))) {
                    let dk = DecapsulationKey::from_bytes(arr(&hex(r[1])).unwrap()).unwrap();
                    let ss = dk.decapsulate(arr(&hex(r[2])).unwrap());
                    assert_eq!(ss.as_bytes().as_slice(), hex(r[3]), "tcId {}", r[0]);
                    n += 1;
                }
                assert_eq!(n, $decaps);
            }

            #[test]
            fn acvp_key_checks() {
                let mut n = 0;
                let eks = include_str!(concat!("data/acvp_ek_check", $suffix, ".txt"));
                for r in records(eks) {
                    let ok = EncapsulationKey::from_bytes(arr(&hex(r[2])).unwrap()).is_ok();
                    assert_eq!(ok, r[1] == "1", "ek tcId {}", r[0]);
                    n += 1;
                }
                let dks = include_str!(concat!("data/acvp_dk_check", $suffix, ".txt"));
                for r in records(dks) {
                    let ok = DecapsulationKey::from_bytes(arr(&hex(r[2])).unwrap()).is_ok();
                    assert_eq!(ok, r[1] == "1", "dk tcId {}", r[0]);
                    n += 1;
                }
                assert_eq!(n, $checks);
            }

            #[test]
            fn wycheproof_keygen_seed() {
                let mut n = 0;
                let file = include_str!(concat!("data/wycheproof_keygen_seed", $suffix, ".txt"));
                for r in records(file) {
                    assert_eq!(r[1], "valid");
                    let dk = DecapsulationKey::from_seed(arr(&hex(r[2])).unwrap());
                    let ek = dk.encapsulation_key().as_bytes();
                    assert_eq!(sha3_hex(ek), hex(r[3]), "tcId {}", r[0]);
                    assert_eq!(sha3_hex(&dk.to_bytes()), hex(r[4]), "tcId {}", r[0]);
                    n += 1;
                }
                assert_eq!(n, $wp_keygen);
            }

            #[test]
            fn wycheproof_mlkem() {
                let (mut n, mut valid) = (0, 0);
                let file = include_str!(concat!("data/wycheproof_mlkem", $suffix, ".txt"));
                for r in records(file) {
                    n += 1;
                    let (seed, c) = (hex(r[2]), hex(r[4]));
                    let (Some(seed), Some(c)) = (arr::<64>(&seed), arr::<CIPHERTEXT_LEN>(&c))
                    else {
                        assert_eq!(r[1], "invalid", "tcId {}", r[0]);
                        continue;
                    };
                    assert_eq!(r[1], "valid", "tcId {}", r[0]);
                    let dk = DecapsulationKey::from_seed(seed);
                    let ek = dk.encapsulation_key().as_bytes();
                    assert_eq!(sha3_hex(ek), hex(r[3]), "tcId {}", r[0]);
                    let ss = dk.decapsulate(c);
                    assert_eq!(ss.as_bytes().as_slice(), hex(r[5]), "tcId {}", r[0]);
                    valid += 1;
                }
                assert_eq!((n, valid), ($wp_mlkem, $wp_valid));
            }

            #[test]
            fn wycheproof_encaps() {
                let mut n = 0;
                let file = include_str!(concat!("data/wycheproof_encaps", $suffix, ".txt"));
                for r in records(file) {
                    n += 1;
                    let ek = hex(r[2]);
                    match arr::<ENCAPSULATION_KEY_LEN>(&ek).map(EncapsulationKey::from_bytes) {
                        Some(Ok(ek)) => {
                            assert_eq!(r[1], "valid", "tcId {}", r[0]);
                            let (ct, ss) = ek.encapsulate_derand(arr(&hex(r[3])).unwrap());
                            assert_eq!(sha3_hex(&ct), hex(r[4]), "tcId {}", r[0]);
                            assert_eq!(ss.as_bytes().as_slice(), hex(r[5]), "tcId {}", r[0]);
                        }
                        Some(Err(e)) => {
                            assert_eq!(e, Error::InvalidEncapsulationKey);
                            assert_eq!(r[1], "invalid", "tcId {}", r[0]);
                        }
                        None => assert_eq!(r[1], "invalid", "tcId {}", r[0]),
                    }
                }
                assert_eq!(n, $wp_encaps);
            }

            #[test]
            fn wycheproof_semi_expanded_decaps() {
                let mut n = 0;
                let file = include_str!(concat!(
                    "data/wycheproof_semi_expanded_decaps",
                    $suffix,
                    ".txt"
                ));
                for r in records(file) {
                    n += 1;
                    let (dk, c) = (hex(r[2]), hex(r[3]));
                    let (Some(dk), Some(c)) =
                        (arr::<DECAPSULATION_KEY_LEN>(&dk), arr::<CIPHERTEXT_LEN>(&c))
                    else {
                        assert_eq!(r[1], "invalid", "tcId {}", r[0]);
                        continue;
                    };
                    match DecapsulationKey::from_bytes(dk) {
                        Ok(dk) => {
                            assert_eq!(r[1], "valid", "tcId {}", r[0]);
                            let ss = dk.decapsulate(c);
                            assert_eq!(ss.as_bytes().as_slice(), hex(r[4]), "tcId {}", r[0]);
                        }
                        Err(e) => {
                            assert_eq!(e, Error::InvalidDecapsulationKey);
                            assert_eq!(r[1], "invalid", "tcId {}", r[0]);
                        }
                    }
                }
                assert_eq!(n, $wp_semi);
            }
        }
    };
}

suites!(
    mlkem768,
    mlkem768,
    "",
    keygen = 25,
    encaps = 25,
    decaps = 10,
    checks = 20,
    wp_keygen = 100,
    wp_mlkem = 201,
    wp_valid = 161,
    wp_encaps = 265,
    wp_semi = 9
);
suites!(
    mlkem1024,
    mlkem1024,
    "_1024",
    keygen = 25,
    encaps = 25,
    decaps = 10,
    checks = 20,
    wp_keygen = 100,
    wp_mlkem = 202,
    wp_valid = 162,
    wp_encaps = 269,
    wp_semi = 9
);
