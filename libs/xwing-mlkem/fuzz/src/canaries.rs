use ml_kem::mlkem1024;

use crate::checks::{T_BYTES, corrupted_ct};
use crate::input::{Corruption, Input, corrupt_pq};
use crate::{CANARIES, Counts, outcome};

const IMPLICIT_REJECTION_SKIPPED: usize = 0;
const MODULUS_CHECK_SKIPPED: usize = 1;

const _: () = assert!(CANARIES.len() == 2, "every canary has an index above");

pub fn run(input: &Input, counts: &mut Counts) {
    mlkem(input, counts);
}

fn mlkem(input: &Input, counts: &mut Counts) {
    let dk = mlkem1024::DecapsulationKey::from_seed(&input.seed);
    let (ct, ss) = dk.encapsulation_key().encapsulate_derand(&input.m);
    let bad = corrupted_ct(input, &ct);
    let expected = oracle_or!(
        {
            let lc = libcrux_ml_kem::mlkem1024::generate_key_pair(input.seed);
            let lc_bad = libcrux_ml_kem::mlkem1024::MlKem1024Ciphertext::from(bad);
            libcrux_ml_kem::mlkem1024::decapsulate(lc.private_key(), &lc_bad)
        },
        *dk.decapsulate(&bad).as_bytes()
    );
    counts.canary(
        IMPLICIT_REJECTION_SKIPPED,
        input.ct.0 != Corruption::None,
        ss.as_bytes(),
        &expected,
    );
    let mut key = *dk.encapsulation_key().as_bytes();
    corrupt_pq(&mut key, input.ek.0, input.ek.1, T_BYTES);
    let valid = oracle_or!(
        libcrux_ml_kem::mlkem1024::validate_public_key(
            &libcrux_ml_kem::mlkem1024::MlKem1024PublicKey::from(key)
        ),
        mlkem1024::EncapsulationKey::from_bytes(&key).is_ok()
    );
    counts.canary(
        MODULUS_CHECK_SKIPPED,
        !valid,
        &outcome(Some([])),
        &outcome(valid.then_some([])),
    );
}
