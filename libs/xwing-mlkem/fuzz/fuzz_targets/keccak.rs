#![no_main]

use libfuzzer_sys::fuzz_target;
use ml_kem::keccak;
use sha3::Digest;
use shake::{ExtendableOutput, Update, XofReader};

fuzz_target!(|input: &[u8]| {
    let Some((&[split, out_len], data)) = input.split_first_chunk::<2>() else {
        return;
    };
    let split = usize::from(split).min(data.len());
    let out_len = usize::from(out_len) * 3;

    let mut h = keccak::Sha3_256::new();
    h.update(&data[..split]);
    h.update(&data[split..]);
    assert_eq!(h.finalize()[..], sha3::Sha3_256::digest(data)[..]);
    assert_eq!(keccak::sha3_512(data)[..], sha3::Sha3_512::digest(data)[..]);

    let mut ours = vec![0u8; out_len];
    let mut theirs = vec![0u8; out_len];
    let mut h = keccak::Shake128::new();
    h.update(&data[..split]);
    h.update(&data[split..]);
    let mut r = h.finalize();
    let (a, b) = ours.split_at_mut(out_len / 2);
    r.squeeze(a);
    r.squeeze(b);
    let mut x = shake::Shake128::default();
    x.update(data);
    x.finalize_xof().read(&mut theirs);
    assert_eq!(ours, theirs);

    keccak::shake256(data, &mut ours);
    let mut x = shake::Shake256::default();
    x.update(data);
    x.finalize_xof().read(&mut theirs);
    assert_eq!(ours, theirs);
});
