use ml_kem::mlkem1024;
#[cfg(feature = "oracle")]
use ml_kem_reference::{Decapsulate as _, KeyExport as _};

use crate::input::{Input, corrupt_pq};
use crate::{
    Counts, MLKEM_DECAPS, MLKEM_ENCAPS, MLKEM_KEY_CHECK, MLKEM_KEYGEN, MLKEM_RELOAD, agree, outcome,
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
