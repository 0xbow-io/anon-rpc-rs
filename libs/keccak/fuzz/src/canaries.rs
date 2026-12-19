use keccak_kmac as ours;
use sha3::Digest as _;

use crate::checks::{chunked, le, shake128_oracle, state_from};
use crate::{CANARIES, Counts, Input, same, spec};

const KECCAK256_SHA3_DOMAIN: usize = 0;
const UPDATE_DROPS_A_BYTE: usize = 1;
const KMAC_AS_KMACXOF: usize = 2;
const F1600_23_ROUNDS: usize = 3;
const X2_LANES_SWAPPED: usize = 4;
const SHAKE_SKIPS_A_BYTE: usize = 5;

fn canary(counts: &mut Counts, index: usize, armed: bool, planted: &[u8], oracle: &[u8]) {
    if !armed {
        return;
    }
    counts.armed[index] += 1;
    if !same(planted, oracle) {
        counts.fired[index] += 1;
    }
    assert_eq!(
        counts.armed[index], counts.fired[index],
        "canary {} was armed and the comparison passed its bug",
        CANARIES[index]
    );
}

pub(crate) fn run(input: &Input<'_>, counts: &mut Counts) {
    let m = input.message;

    let mut planted = ours::Absorbing::<{ ours::SHA3_256_RATE }>::new();
    planted.absorb(m);
    let mut planted_out = [0u8; 32];
    planted
        .finalize(ours::Domain::SHA3)
        .squeeze(&mut planted_out);
    canary(
        counts,
        KECCAK256_SHA3_DOMAIN,
        true,
        &planted_out,
        &sha3::Keccak256::digest(m),
    );

    let armed = input.split < m.len();
    let mut dropped = ours::Sha3_256::new();
    dropped.update(&m[..input.split]);
    dropped.update(m.get(input.split + 1..).unwrap_or_default());
    canary(
        counts,
        UPDATE_DROPS_A_BYTE,
        armed,
        &dropped.finalize(),
        &sha3::Sha3_256::digest(m),
    );

    kmac_as_kmacxof(input, counts);
    permutation_canaries(input, counts);

    let len = input.out_len;
    let mut stream = vec![0u8; len + 1];
    shake128_oracle(m, &mut stream);
    let armed = len > input.chunk && stream[input.chunk..len] != stream[input.chunk + 1..];
    let mut absorber = ours::Shake128::new();
    absorber.update(m);
    let mut reader = absorber.finalize();
    let mut skipped = vec![0u8; len];
    let (first, rest) = skipped.split_at_mut(input.chunk.min(len));
    reader.squeeze(first);
    reader.squeeze(&mut [0u8; 1]);
    chunked(rest, input.chunk, |piece| reader.squeeze(piece));
    canary(counts, SHAKE_SKIPS_A_BYTE, armed, &skipped, &stream[..len]);
}

fn kmac_as_kmacxof(input: &Input<'_>, counts: &mut Counts) {
    let len = input.out_len;
    let mut planted = vec![0u8; len];
    ours::kmacxof256(input.key, input.message, input.customization, &mut planted);
    let (key, custom) = (input.key, input.customization);
    let mut expected = vec![0u8; len];
    spec::kmac(
        spec::KMAC256_RATE,
        key,
        input.message,
        custom,
        false,
        &mut expected,
    );
    let mut xof = vec![0u8; len];
    spec::kmac(
        spec::KMAC256_RATE,
        key,
        input.message,
        custom,
        true,
        &mut xof,
    );
    canary(
        counts,
        KMAC_AS_KMACXOF,
        expected != xof,
        &planted,
        &expected,
    );
    assert!(
        same(&planted, &xof),
        "KMACXOF256 agrees with SP 800-185's construction"
    );
}

fn permutation_canaries(input: &Input<'_>, counts: &mut Counts) {
    let s = state_from(input.message, 0);
    let mut short = s;
    ours::keccak_p1600(&mut short, 23);
    let mut full = s;
    crate::checks::rustcrypto_f1600(&mut full);
    canary(counts, F1600_23_ROUNDS, true, &le(&short), &le(&full));

    let (a0, b0) = (s, state_from(input.message, 0xa5));
    let (mut a, mut b) = (a0, b0);
    ours::x2::keccak_f1600_x2(&mut a, &mut b);
    let (mut pa, mut pb) = (a0, b0);
    ours::keccak_f1600_portable(&mut pa);
    ours::keccak_f1600_portable(&mut pb);
    let swapped = [le(&b), le(&a)].concat();
    canary(
        counts,
        X2_LANES_SWAPPED,
        a0 != b0,
        &swapped,
        &[le(&pa), le(&pb)].concat(),
    );
}
