use ml_kem::mlkem1024;
#[cfg(feature = "oracle")]
use ml_kem_reference::{Decapsulate as _, KeyExport as _};
use xwing_mlkem::mlkem1024_p384;

use crate::input::{Input, corrupt_element, corrupt_pq};
use crate::oracle;
use crate::{
    Counts, HYBRID_DECAPS, HYBRID_DECAPS_BATCH, HYBRID_ENCAPS, HYBRID_KEY_CHECK, HYBRID_KEYGEN,
    MLKEM_DECAPS, MLKEM_ENCAPS, MLKEM_KEY_CHECK, MLKEM_KEYGEN, MLKEM_RELOAD, agree, outcome,
};

pub const T_BYTES: usize = mlkem1024::ENCAPSULATION_KEY_LEN - 32;

pub fn corrupted_ct(input: &Input, ct: &mlkem1024::Ciphertext) -> mlkem1024::Ciphertext {
    let mut bad = *ct;
    corrupt_pq(&mut bad, input.ct.0, input.ct.1, 0);
    bad
}

pub fn mlkem1024(input: &Input, counts: &mut Counts) {
    counts.evaluate(MLKEM_KEYGEN);
    let dk = mlkem1024::DecapsulationKey::from_seed(&input.seed);
    let ek = dk.encapsulation_key();
    #[cfg(feature = "oracle")]
    let lc = libcrux_ml_kem::mlkem1024::generate_key_pair(input.seed);
    #[cfg(feature = "oracle")]
    let rc = ml_kem_reference::DecapsulationKey1024::from_seed(input.seed.into());
    let ek_bytes = ek.as_bytes();
    agree(
        counts,
        MLKEM_KEYGEN,
        "libcrux",
        ek_bytes,
        oracle_or!(lc.public_key().as_slice(), ek_bytes),
    );
    let dk_bytes = dk.to_bytes();
    agree(
        counts,
        MLKEM_KEYGEN,
        "libcrux",
        &dk_bytes,
        oracle_or!(lc.private_key().as_slice(), &dk_bytes),
    );
    let rc_ek = oracle_or!(
        rc.encapsulation_key().to_bytes().to_vec(),
        ek_bytes.to_vec()
    );
    agree(counts, MLKEM_KEYGEN, "ml-kem", ek_bytes, &rc_ek);

    counts.evaluate(MLKEM_ENCAPS);
    let (ct, ss) = ek.encapsulate_derand(&input.m);
    let ours = [ct.as_slice(), ss.as_bytes()].concat();
    let lc_encaps = oracle_or!(
        {
            let (lc_ct, lc_ss) = libcrux_ml_kem::mlkem1024::encapsulate(lc.public_key(), input.m);
            [lc_ct.as_slice(), lc_ss.as_slice()].concat()
        },
        ours.clone()
    );
    agree(counts, MLKEM_ENCAPS, "libcrux", &ours, &lc_encaps);
    let rc_encaps = oracle_or!(
        {
            let (rc_ct, rc_ss) = rc
                .encapsulation_key()
                .encapsulate_deterministic(&input.m.into());
            [rc_ct.as_slice(), &rc_ss].concat()
        },
        ours.clone()
    );
    agree(counts, MLKEM_ENCAPS, "ml-kem", &ours, &rc_encaps);

    counts.evaluate(MLKEM_DECAPS);
    let bad = corrupted_ct(input, &ct);
    let ours = dk.decapsulate(&bad);
    let expected = oracle_or!(
        libcrux_ml_kem::mlkem1024::decapsulate(
            lc.private_key(),
            &libcrux_ml_kem::mlkem1024::MlKem1024Ciphertext::from(bad)
        ),
        *ours.as_bytes()
    );
    agree(counts, MLKEM_DECAPS, "libcrux", ours.as_bytes(), &expected);
    let rc_ss = oracle_or!(
        {
            let rc_bad =
                ml_kem_reference::Ciphertext::<ml_kem_reference::MlKem1024>::try_from(&bad[..])
                    .expect("length");
            rc.decapsulate(&rc_bad).to_vec()
        },
        ours.as_bytes().to_vec()
    );
    agree(counts, MLKEM_DECAPS, "ml-kem", ours.as_bytes(), &rc_ss);

    counts.evaluate(MLKEM_RELOAD);
    let reloaded = mlkem1024::DecapsulationKey::from_bytes(&dk.to_bytes()).ok();
    let reloaded_ss = reloaded.map(|key| *key.decapsulate(&bad).as_bytes());
    agree(
        counts,
        MLKEM_RELOAD,
        "libcrux",
        &outcome(reloaded_ss),
        &outcome(Some(expected)),
    );

    counts.evaluate(MLKEM_KEY_CHECK);
    let mut key = *ek_bytes;
    corrupt_pq(&mut key, input.ek.0, input.ek.1, T_BYTES);
    #[cfg(feature = "oracle")]
    let lc_key = libcrux_ml_kem::mlkem1024::MlKem1024PublicKey::from(key);
    #[cfg(feature = "oracle")]
    let lc_valid = libcrux_ml_kem::mlkem1024::validate_public_key(&lc_key);
    let ours = mlkem1024::EncapsulationKey::from_bytes(&key).ok();
    let ours_ct = ours.as_ref().map(|k| {
        let (ct, ss) = k.encapsulate_derand(&input.m);
        [ct.as_slice(), ss.as_bytes()].concat()
    });
    let lc_ct = oracle_or!(
        lc_valid.then(|| {
            let (ct, ss) = libcrux_ml_kem::mlkem1024::encapsulate(&lc_key, input.m);
            [ct.as_slice(), ss.as_slice()].concat()
        }),
        ours_ct.clone()
    );
    agree(
        counts,
        MLKEM_KEY_CHECK,
        "libcrux",
        &outcome(ours_ct.clone()),
        &outcome(lc_ct),
    );
    let rc_ct = oracle_or!(
        ml_kem_reference::EncapsulationKey1024::new(&key.into())
            .ok()
            .map(|k| {
                let (ct, ss) = k.encapsulate_deterministic(&input.m.into());
                [ct.as_slice(), ss.as_slice()].concat()
            }),
        ours_ct.clone()
    );
    agree(
        counts,
        MLKEM_KEY_CHECK,
        "ml-kem",
        &outcome(ours_ct),
        &outcome(rc_ct),
    );
}

pub fn decaps_randomness(input: &Input) -> [u8; mlkem1024_p384::RANDOMNESS_LEN] {
    let mut randomness = [0u8; mlkem1024_p384::RANDOMNESS_LEN];
    randomness[..32].copy_from_slice(&input.m);
    randomness[32..].copy_from_slice(&input.seed[..48]);
    randomness[32] &= 0x7f;
    randomness[79] |= 1;
    randomness
}

pub fn corrupted_hybrid_ek(
    input: &Input,
    ek: &[u8; mlkem1024_p384::ENCAPSULATION_KEY_LEN],
) -> [u8; mlkem1024_p384::ENCAPSULATION_KEY_LEN] {
    let (pq, element, position) = input.hybrid_ek;
    let mut bad = *ek;
    let (ek_pq, ek_t) = bad.split_at_mut(mlkem1024::ENCAPSULATION_KEY_LEN);
    corrupt_pq(ek_pq, pq, position, T_BYTES);
    corrupt_element(
        ek_t.try_into().expect("97 octets"),
        element,
        position,
        &input.raw,
    );
    bad
}

pub fn corrupted_hybrid_ct(
    input: &Input,
    ct: &mlkem1024_p384::Ciphertext,
) -> mlkem1024_p384::Ciphertext {
    let (pq, element, position) = input.hybrid_ct;
    let mut bad = *ct;
    let (ct_pq, ct_t) = bad.split_at_mut(mlkem1024::CIPHERTEXT_LEN);
    corrupt_pq(ct_pq, pq, position, 0);
    corrupt_element(
        ct_t.try_into().expect("97 octets"),
        element,
        position,
        &input.raw,
    );
    bad
}

pub fn hybrid(input: &Input, counts: &mut Counts) {
    counts.evaluate(HYBRID_KEYGEN);
    let ours = mlkem1024_p384::DecapsulationKey::from_seed(&input.hybrid_seed).ok();
    #[cfg(feature = "oracle")]
    let theirs = oracle::key_pair(&input.hybrid_seed);
    let ours_ek = ours
        .as_ref()
        .map(mlkem1024_p384::DecapsulationKey::encapsulation_key_bytes);
    agree(
        counts,
        HYBRID_KEYGEN,
        "composition",
        &outcome(ours_ek),
        &oracle_or!(
            outcome(theirs.as_ref().map(oracle::KeyPair::encapsulation_key)),
            outcome(ours_ek)
        ),
    );
    #[cfg(feature = "oracle")]
    let (Some(ours), Some(theirs)) = (ours, theirs) else {
        return;
    };
    #[cfg(not(feature = "oracle"))]
    let Some(ours) = ours else {
        return;
    };

    counts.evaluate(HYBRID_KEY_CHECK);
    let ek = corrupted_hybrid_ek(input, &ours.encapsulation_key_bytes());
    let ours_key = mlkem1024_p384::EncapsulationKey::from_bytes(&ek).ok();
    let pq_valid = oracle::pq_key_valid(&ek);
    let element_valid = oracle::element(&ek[oracle::PQ_EK..]).is_some();
    agree(
        counts,
        HYBRID_KEY_CHECK,
        "composition",
        &outcome(ours_key.as_ref().map(|_| [])),
        &outcome((pq_valid && element_valid).then_some([])),
    );

    counts.evaluate(HYBRID_ENCAPS);
    let encapsulates =
        element_valid && oracle::random_scalar_bytes(&input.randomness[32..]).is_some();
    #[cfg(feature = "oracle")]
    let theirs_encaps = oracle::encapsulate_derand(&ek, &input.randomness)
        .map(|(ct, ss)| [ct, ss.to_vec()].concat());
    #[cfg(feature = "oracle")]
    assert_eq!(
        theirs_encaps.is_some(),
        encapsulates,
        "the composition encapsulates to any ML-KEM key with a valid element and scalar seed"
    );
    match &ours_key {
        Some(key) => {
            let ours_encaps = key
                .encapsulate_derand(&input.randomness)
                .ok()
                .map(|(ct, ss)| [ct.as_slice(), ss.as_bytes()].concat());
            agree(
                counts,
                HYBRID_ENCAPS,
                "composition",
                &outcome(ours_encaps.clone()),
                &outcome(oracle_or!(theirs_encaps, ours_encaps)),
            );
        }
        None if !pq_valid && encapsulates => {
            counts.modulus_refusals += 1;
            counts.absorb(&[0xee]);
        }
        None => agree(
            counts,
            HYBRID_ENCAPS,
            "composition",
            &outcome(None::<[u8; 0]>),
            &outcome(oracle_or!(theirs_encaps, None::<Vec<u8>>)),
        ),
    }

    counts.evaluate(HYBRID_DECAPS);
    let (ct, _) = ours
        .encapsulation_key()
        .encapsulate_derand(&decaps_randomness(input))
        .expect("the scalar seed is in [1, n - 1]");
    let bad = corrupted_hybrid_ct(input, &ct);
    let ours_ss = ours.decapsulate(&bad).ok();
    let ours_ss = ours_ss.as_ref().map(mlkem1024_p384::SharedSecret::as_bytes);
    agree(
        counts,
        HYBRID_DECAPS,
        "composition",
        &outcome(ours_ss),
        &oracle_or!(
            outcome(oracle::decapsulate_with(&theirs, &bad)),
            outcome(ours_ss)
        ),
    );

    counts.evaluate(HYBRID_DECAPS_BATCH);
    let batch = ours.decapsulate_batch(&[ct, bad]);
    #[cfg_attr(
        not(feature = "oracle"),
        expect(
            unused_variables,
            reason = "only the oracle decapsulates each ciphertext again"
        )
    )]
    for (ours_ss, ct) in batch.iter().zip([&ct, &bad]) {
        let ours_ss = ours_ss
            .as_ref()
            .ok()
            .map(mlkem1024_p384::SharedSecret::as_bytes);
        agree(
            counts,
            HYBRID_DECAPS_BATCH,
            "composition",
            &outcome(ours_ss),
            &oracle_or!(
                outcome(oracle::decapsulate_with(&theirs, ct)),
                outcome(ours_ss)
            ),
        );
    }
}
