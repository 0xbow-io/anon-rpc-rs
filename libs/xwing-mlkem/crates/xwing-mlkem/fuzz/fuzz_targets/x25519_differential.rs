#![no_main]

use curve25519_dalek::montgomery::MontgomeryPoint;
use libfuzzer_sys::fuzz_target;
use xwing_mlkem::x25519::{x25519, x25519_base, x25519_batch};

fuzz_target!(|data: &[u8]| {
    let Some((scalar, rest)) = data.split_first_chunk::<32>() else {
        return;
    };
    let (points, _) = rest.as_chunks::<32>();
    let points = &points[..points.len().min(64)];

    assert_eq!(
        x25519_base(scalar),
        MontgomeryPoint::mul_base_clamped(*scalar).to_bytes()
    );
    let mut batch = vec![[0u8; 32]; points.len()];
    x25519_batch(scalar, points, &mut batch).expect("lengths match");
    for (point, batched) in points.iter().zip(&batch) {
        let want = x25519_dalek::x25519(*scalar, *point);
        assert_eq!(
            MontgomeryPoint(*point).mul_clamped(*scalar).to_bytes(),
            want
        );
        assert_eq!(x25519(scalar, point), want);
        assert_eq!(*batched, want);
    }
});
