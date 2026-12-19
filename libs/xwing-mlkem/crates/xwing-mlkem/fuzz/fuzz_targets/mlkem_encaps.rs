#![no_main]

use libfuzzer_sys::fuzz_target;
use ml_kem::mlkem768 as mlkem;

fuzz_target!(|input: &[u8]| {
    let mut buf = [0u8; mlkem::ENCAPSULATION_KEY_LEN + 32];
    let len = input.len().min(buf.len());
    buf[..len].copy_from_slice(&input[..len]);
    let (ek, m) = buf
        .split_first_chunk::<{ mlkem::ENCAPSULATION_KEY_LEN }>()
        .unwrap();
    let m: &[u8; 32] = m.try_into().unwrap();
    let lc_ek = libcrux_ml_kem::mlkem768::MlKem768PublicKey::from(*ek);
    let valid = libcrux_ml_kem::mlkem768::validate_public_key(&lc_ek);
    match mlkem::EncapsulationKey::from_bytes(ek) {
        Ok(ours) => {
            assert!(valid);
            let (ct, ss) = ours.encapsulate_derand(m);
            let (lc_ct, lc_ss) = libcrux_ml_kem::mlkem768::encapsulate(&lc_ek, *m);
            assert_eq!(ct.as_slice(), lc_ct.as_slice());
            assert_eq!(ss.as_bytes(), &lc_ss);
        }
        Err(_) => assert!(!valid),
    }
});
