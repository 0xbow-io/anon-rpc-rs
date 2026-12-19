#![no_main]

use libfuzzer_sys::fuzz_target;
use x_wing::{Decapsulate as _, Decapsulator as _, KeyExport as _};
use xwing_mlkem::xwing;

fuzz_target!(|input: &[u8]| {
    let mut buf = [0u8; 96];
    let len = input.len().min(buf.len());
    buf[..len].copy_from_slice(&input[..len]);
    let rest = &input[len..];
    let (seed, eseed) = buf.split_first_chunk::<32>().unwrap();
    let eseed: &[u8; 64] = eseed.try_into().unwrap();
    let dk = xwing::DecapsulationKey::from_seed(seed);
    let rc = x_wing::DecapsulationKey::from(*seed);
    assert_eq!(
        dk.encapsulation_key_bytes().as_slice(),
        rc.encapsulation_key().to_bytes().as_slice()
    );
    let (ct, ss) = dk.encapsulation_key().encapsulate_derand(eseed);
    let (rc_ct, rc_ss) = rc
        .encapsulation_key()
        .encapsulate_deterministic(&(*eseed).into());
    assert_eq!(ct.as_slice(), rc_ct.as_slice());
    assert_eq!(ss.as_bytes().as_slice(), rc_ss.as_slice());
    let mut bad = ct;
    for (b, x) in bad.iter_mut().zip(rest) {
        *b ^= x;
    }
    let rc_bad = x_wing::Ciphertext::try_from(&bad[..]).unwrap();
    assert_eq!(
        dk.decapsulate(&bad).as_bytes().as_slice(),
        rc.decapsulate(&rc_bad).as_slice()
    );
});
