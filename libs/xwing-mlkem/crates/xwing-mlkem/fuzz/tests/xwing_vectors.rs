#[path = "../../../ml-kem/tests/common/mod.rs"]
mod common;

use common::{arr, hex, records};

const VECTORS: &str = include_str!("../../tests/data/xwing_draft11.txt");

#[test]
fn rustcrypto_x_wing_passes_draft_vectors() {
    use x_wing::{Decapsulator as _, KeyExport as _};
    for r in records(VECTORS) {
        let seed: [u8; 32] = *arr(&hex(r[0])).unwrap();
        let dk = x_wing::DecapsulationKey::from(seed);
        assert_eq!(dk.encapsulation_key().to_bytes().as_slice(), hex(r[2]));
        let eseed: [u8; 64] = *arr(&hex(r[3])).unwrap();
        let (ct, ss) = dk
            .encapsulation_key()
            .encapsulate_deterministic(&eseed.into());
        assert_eq!(ct.as_slice(), hex(r[4]));
        assert_eq!(ss.as_slice(), hex(r[5]));
    }
}
