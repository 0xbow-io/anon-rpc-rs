use ecc_p384::hybrid;
use ml_kem::keccak::Sha3_256;
use ml_kem::mlkem1024;
use xwing_mlkem::mlkem1024_p384;

use crate::checks::{T_BYTES, corrupted_ct, corrupted_hybrid_ct, decaps_randomness};
use crate::input::{Corruption, Input, corrupt_pq};
use crate::{CANARIES, Counts, oracle, outcome};

const IMPLICIT_REJECTION_SKIPPED: usize = 0;
const MODULUS_CHECK_SKIPPED: usize = 1;
const COMBINER_DROPS_LABEL: usize = 2;
const SHARED_SECRET_IS_Y: usize = 3;
const ELEMENT_CHECK_SKIPPED: usize = 4;
const RANDOM_SCALAR_REDUCES: usize = 5;

const _: () = assert!(CANARIES.len() == 6, "every canary has an index above");

pub fn run(input: &Input, counts: &mut Counts) {
    mlkem(input, counts);
    hybrid_combiner(input, counts);
    element_check_skipped(input, counts);
    random_scalar_reduces(input, counts);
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

fn hybrid_combiner(input: &Input, counts: &mut Counts) {
    let Ok(ours) = mlkem1024_p384::DecapsulationKey::from_seed(&input.hybrid_seed) else {
        return;
    };
    #[cfg(feature = "oracle")]
    let Some(theirs) = oracle::key_pair(&input.hybrid_seed) else {
        return;
    };
    let randomness = decaps_randomness(input);
    #[cfg_attr(
        feature = "oracle",
        expect(
            unused_variables,
            reason = "the oracle decapsulates the ciphertext instead"
        )
    )]
    let (ct, ss) = ours
        .encapsulation_key()
        .encapsulate_derand(&randomness)
        .expect("the scalar seed is in [1, n - 1]");
    let expected = oracle_or!(
        oracle::decapsulate_with(&theirs, &ct).expect("a valid ciphertext"),
        *ss.as_bytes()
    );
    let (ct_pq, ct_t) = ct.split_at(mlkem1024::CIPHERTEXT_LEN);
    let ek = ours.encapsulation_key_bytes();
    let ek_t = &ek[mlkem1024::ENCAPSULATION_KEY_LEN..];
    let pq_ct: &mlkem1024::Ciphertext = ct_pq.try_into().expect("layout");
    let sk_e = hybrid::random_scalar(&randomness[32..]).expect("a valid scalar seed");
    let point = hybrid::exp(ek_t, &sk_e).expect("ek_T is an element");
    let ss_pq = mlkem_shared_secret(input, pq_ct);
    let combine = |ss_t: &[u8], label: &[u8]| {
        let mut kdf = Sha3_256::new();
        for part in [&ss_pq[..], ss_t, ct_t, ek_t, label] {
            kdf.update(part);
        }
        kdf.finalize()
    };
    counts.canary(
        COMBINER_DROPS_LABEL,
        true,
        &combine(&point[1..49], &[]),
        &expected,
    );
    counts.canary(
        SHARED_SECRET_IS_Y,
        true,
        &combine(&point[49..], &mlkem1024_p384::LABEL),
        &expected,
    );
}

fn mlkem_shared_secret(input: &Input, ct: &mlkem1024::Ciphertext) -> [u8; 32] {
    let mut expanded = [0u8; 112];
    ml_kem::keccak::shake256(&input.hybrid_seed, &mut expanded);
    let seed: &[u8; 64] = expanded.first_chunk().expect("112 octets");
    *mlkem1024::DecapsulationKey::from_seed(seed)
        .decapsulate(ct)
        .as_bytes()
}

fn element_check_skipped(input: &Input, counts: &mut Counts) {
    let Ok(ours) = mlkem1024_p384::DecapsulationKey::from_seed(&input.hybrid_seed) else {
        return;
    };
    #[cfg(feature = "oracle")]
    let Some(theirs) = oracle::key_pair(&input.hybrid_seed) else {
        return;
    };
    let (ct, ss) = ours
        .encapsulation_key()
        .encapsulate_derand(&decaps_randomness(input))
        .expect("the scalar seed is in [1, n - 1]");
    let bad = corrupted_hybrid_ct(input, &ct);
    let expected = oracle_or!(
        oracle::decapsulate_with(&theirs, &bad),
        ours.decapsulate(&bad).ok().map(|ss| *ss.as_bytes())
    );
    counts.canary(
        ELEMENT_CHECK_SKIPPED,
        expected.is_none(),
        &outcome(Some(ss.as_bytes())),
        &outcome(expected),
    );
}

fn random_scalar_reduces(input: &Input, counts: &mut Counts) {
    let window = &input.randomness[32..];
    let expected = oracle::random_scalar_bytes(window);
    let mut padded = [0u8; 48];
    padded.copy_from_slice(window);
    let (reduced, _) = ecc_p384::Scalar::from_be_bytes(&padded);
    let mut planted = [0u8; 48];
    reduced.write_be_bytes(&mut planted);
    counts.canary(
        RANDOM_SCALAR_REDUCES,
        expected.is_none(),
        &outcome(Some(planted)),
        &outcome(expected),
    );
}
