#[path = "../../ml-kem/tests/common/mod.rs"]
mod common;

use common::{arr, hex, records};
use ecc_p384::hybrid::{GENERATOR, exp, random_scalar};
use ml_kem::keccak::shake256;
use ml_kem::mlkem1024;
use xwing_mlkem::{mlkem1024_p384, xwing};

#[test]
fn mlkem1024_p384() {
    let mut n = 0;
    for r in records(include_str!("data/hybrid_kems04_mlkem1024_p384.txt")) {
        let (seed, randomness, ek, dk) = (hex(r[0]), hex(r[1]), hex(r[2]), hex(r[3]));
        let (dk_pq, dk_t, ct, ss) = (hex(r[4]), hex(r[5]), hex(r[6]), hex(r[7]));
        let key = mlkem1024_p384::DecapsulationKey::from_seed(arr(&seed).unwrap()).unwrap();
        assert_eq!(key.seed().as_slice(), dk, "seed {}", r[0]);
        assert_eq!(
            key.encapsulation_key_bytes().as_slice(),
            ek,
            "seed {}",
            r[0]
        );

        let mut expanded = [0u8; 112];
        shake256(&seed, &mut expanded);
        assert_eq!(&expanded[..64], dk_pq.as_slice(), "seed {}", r[0]);
        let scalar = random_scalar(&expanded[64..]).unwrap();
        let mut scalar_bytes = [0u8; 48];
        scalar.write_be_bytes(&mut scalar_bytes);
        assert_eq!(scalar_bytes.as_slice(), dk_t, "seed {}", r[0]);
        let pq = mlkem1024::DecapsulationKey::from_seed(arr(&dk_pq).unwrap());
        assert_eq!(
            pq.encapsulation_key().as_bytes(),
            &ek[..1568],
            "seed {}",
            r[0]
        );
        assert_eq!(exp(&GENERATOR, &scalar).unwrap().as_slice(), &ek[1568..]);

        let ek = mlkem1024_p384::EncapsulationKey::from_bytes(arr(&ek).unwrap()).unwrap();
        let (got_ct, got_ss) = ek.encapsulate_derand(arr(&randomness).unwrap()).unwrap();
        assert_eq!(got_ct.as_slice(), ct, "seed {}", r[0]);
        assert_eq!(got_ss.as_bytes().as_slice(), ss, "seed {}", r[0]);
        let decapsulated = key.decapsulate(arr(&ct).unwrap()).unwrap();
        assert_eq!(decapsulated.as_bytes().as_slice(), ss, "seed {}", r[0]);

        let ct: mlkem1024_p384::Ciphertext = *arr(&ct).unwrap();
        let (mut rejected, mut invalid) = (ct, ct);
        rejected[0] ^= 1;
        invalid[mlkem1024_p384::CIPHERTEXT_LEN - 1] ^= 1;
        let cts = [ct, rejected, invalid];
        let batch = key.decapsulate_batch(&cts);
        let bytes = |r: &Result<mlkem1024_p384::SharedSecret, mlkem1024_p384::Error>| {
            r.as_ref().map(|ss| *ss.as_bytes()).map_err(|e| *e)
        };
        assert_eq!(bytes(&batch[0]).unwrap().as_slice(), ss, "seed {}", r[0]);
        assert_eq!(
            bytes(&batch[2]),
            Err(mlkem1024_p384::Error::InvalidCiphertext),
            "seed {}",
            r[0]
        );
        for (got, ct) in batch.iter().zip(&cts) {
            assert_eq!(bytes(got), bytes(&key.decapsulate(ct)), "seed {}", r[0]);
        }
        n += 1;
    }
    assert_eq!(n, 10);
}

#[test]
fn mlkem768_x25519_as_xwing() {
    let mut n = 0;
    for r in records(include_str!("data/hybrid_kems04_mlkem768_x25519.txt")) {
        let (seed, randomness, ek, dk) = (hex(r[0]), hex(r[1]), hex(r[2]), hex(r[3]));
        let (dk_pq, dk_t, ct, ss) = (hex(r[4]), hex(r[5]), hex(r[6]), hex(r[7]));
        let key = xwing::DecapsulationKey::from_seed(arr(&seed).unwrap());
        assert_eq!(key.seed().as_slice(), dk, "seed {}", r[0]);
        assert_eq!(
            key.encapsulation_key_bytes().as_slice(),
            ek,
            "seed {}",
            r[0]
        );

        let mut expanded = [0u8; 96];
        shake256(&seed, &mut expanded);
        assert_eq!(&expanded[..64], dk_pq.as_slice(), "seed {}", r[0]);
        assert_eq!(&expanded[64..], dk_t.as_slice(), "seed {}", r[0]);

        let ek = xwing::EncapsulationKey::from_bytes(arr(&ek).unwrap()).unwrap();
        let (got_ct, got_ss) = ek.encapsulate_derand(arr(&randomness).unwrap());
        assert_eq!(got_ct.as_slice(), ct, "seed {}", r[0]);
        assert_eq!(got_ss.as_bytes().as_slice(), ss, "seed {}", r[0]);
        assert_eq!(key.decapsulate(arr(&ct).unwrap()).as_bytes().as_slice(), ss);
        n += 1;
    }
    assert_eq!(n, 10);
}
