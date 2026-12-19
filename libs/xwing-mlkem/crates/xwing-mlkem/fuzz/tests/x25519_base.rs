use curve25519_dalek::montgomery::MontgomeryPoint;
use xwing_mlkem::x25519::{BASE_POINT, x25519, x25519_base};

fn check(k: &[u8; 32]) {
    let want = x25519(k, &BASE_POINT);
    assert_eq!(x25519_base(k), want, "scalar {k:02x?}");
    assert_eq!(
        MontgomeryPoint::mul_base_clamped(*k).to_bytes(),
        want,
        "dalek disagrees for {k:02x?}"
    );
}

#[test]
fn edge_scalars_match_ladder_and_dalek() {
    let mut edges: Vec<[u8; 32]> = vec![[0; 32], [0xff; 32], [0x80; 32], [0x7f; 32]];
    for byte in [0x08, 0x88, 0x78, 0x87, 0x77, 0xf8, 0x8f, 0x07, 0x70] {
        edges.push([byte; 32]);
    }
    for i in 0..32 {
        let mut single = [0; 32];
        single[i] = 0x88;
        edges.push(single);
        let mut top = [0xff; 32];
        top[i] = 0x08;
        edges.push(top);
    }
    for k in &edges {
        check(k);
    }
}
