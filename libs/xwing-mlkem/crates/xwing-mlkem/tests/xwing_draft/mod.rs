use xwing_mlkem::xwing::{DecapsulationKeyWith, EncapsulationKeyWith, X25519};

use crate::common::{arr, hex, records};

pub const VECTORS: &str = include_str!("../data/xwing_draft11.txt");

pub fn check<D: X25519>() {
    let mut n = 0;
    for r in records(VECTORS) {
        let seed = hex(r[0]);
        assert_eq!(seed, hex(r[1]), "sk is the seed");
        let dk = DecapsulationKeyWith::<D>::from_seed(arr(&seed).unwrap());
        let pk = dk.encapsulation_key_bytes();
        assert_eq!(pk.as_slice(), hex(r[2]));
        assert_eq!(dk.encapsulation_key().to_bytes(), pk);
        let ek = EncapsulationKeyWith::<D>::from_bytes(&pk).unwrap();
        let (ct, ss) = ek.encapsulate_derand(arr(&hex(r[3])).unwrap());
        assert_eq!(ct.as_slice(), hex(r[4]));
        assert_eq!(ss.as_bytes().as_slice(), hex(r[5]));
        assert_eq!(dk.decapsulate(&ct).as_bytes().as_slice(), hex(r[5]));
        n += 1;
    }
    assert_eq!(n, 3);
}
