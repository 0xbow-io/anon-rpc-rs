#![no_main]

use libfuzzer_sys::fuzz_target;
use ml_kem::mlkem768 as mlkem;

fuzz_target!(|input: &[u8]| {
    let mut buf = [0u8; 64 + mlkem::CIPHERTEXT_LEN];
    let len = input.len().min(buf.len());
    buf[..len].copy_from_slice(&input[..len]);
    let (seed, ct) = buf.split_first_chunk::<64>().unwrap();
    let ct: &[u8; mlkem::CIPHERTEXT_LEN] = ct.try_into().unwrap();
    let dk = mlkem::DecapsulationKey::from_seed(seed);
    let lc = libcrux_ml_kem::mlkem768::generate_key_pair(*seed);
    assert_eq!(dk.to_bytes().as_slice(), lc.private_key().as_slice());
    let lc_ct = libcrux_ml_kem::mlkem768::MlKem768Ciphertext::from(*ct);
    let expected = libcrux_ml_kem::mlkem768::decapsulate(lc.private_key(), &lc_ct);
    assert_eq!(dk.decapsulate(ct).as_bytes(), &expected);
    let reloaded = mlkem::DecapsulationKey::from_bytes(&dk.to_bytes()).unwrap();
    assert_eq!(reloaded.decapsulate(ct).as_bytes(), &expected);
});
