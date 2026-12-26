use ml_dsa_verify::KeyError;

use crate::encode::{self, Table1};
use crate::harness::{
    Counts, FIXED_LENGTH_KEY, FIXED_LENGTH_SIGNATURE, KEYS_FIPS204, KEYS_LIBCRUX, NO_INTERFACE,
    OURS_FIPS204, OURS_LIBCRUX, OURS_RUSTCRYPTO, SIGNATURES_LIBCRUX, UNMUTATED_ACCEPTED, agree,
};
use crate::input::{CONTEXT_TOO_LONG, Input, Interface, Mutation, PRE_HASHES};
use crate::oracles::{self, Ours, Presented};

pub struct Case {
    pub input: Input,
    pub signed: oracles::Signed,
    pub presented: Presented,
    pub mutated: bool,
}

pub struct Outcome {
    pub ours: Ours,
    pub rustcrypto: Option<bool>,
}

impl Case {
    pub fn build(input: &Input) -> Self {
        let signed = match input.interface {
            Interface::Mu => {
                oracles::sign_mu(input.set, &input.seed, &encode::mu_of(&input.message))
            }
            Interface::Pure => oracles::sign(
                input.set,
                &input.seed,
                &encode::pure_message(&input.message, &input.context),
                &input.rnd,
            ),
            Interface::PreHash(ph) => oracles::sign(
                input.set,
                &input.seed,
                &encode::prehash_message(ph, &input.message, &input.context, true),
                &input.rnd,
            ),
            Interface::Internal => {
                oracles::sign(input.set, &input.seed, &input.message, &input.rnd)
            }
        };
        let mut presented = Presented {
            set: input.set,
            interface: input.interface,
            public_key: signed.public_key.clone(),
            message: input.message.clone(),
            context: input.context.clone(),
            signature: signed.signature.clone(),
        };
        let mutated = mutate(&mut presented, input.mutation, &input.seed);
        Self {
            input: input.clone(),
            signed,
            presented,
            mutated,
        }
    }
}

fn mutate(p: &mut Presented, mutation: Mutation, seed: &[u8; 32]) -> bool {
    let t = Table1::of(p.set);
    match mutation {
        Mutation::None => false,
        Mutation::SignatureBit { index, bit } => flip(&mut p.signature, index, bit),
        Mutation::ChallengeBit { index, bit } => flip(&mut p.signature[..t.c_tilde], index, bit),
        Mutation::ZBoundary { index, which } => z_boundary(&t, &mut p.signature, index, which),
        Mutation::HintCountDecreases { row } => hint_count_decreases(&t, hint(&t, p), row),
        Mutation::HintCountAboveOmega { value } => {
            let last = t.omega + t.k - 1;
            let above = t.omega + 1 + usize::from(value) % (255 - t.omega);
            hint(&t, p)[last] = u8::try_from(above).expect("below 256");
            true
        }
        Mutation::HintPositionsSwapped { index } => hint_swap(&t, hint(&t, p), index),
        Mutation::HintTrailingNonzero { index, value } => {
            hint_trailing(&t, hint(&t, p), index, value)
        }
        Mutation::HintExtra => hint_extra(&t, hint(&t, p)),
        Mutation::MessageBit { index, bit } => flip_or_push(&mut p.message, index, bit),
        Mutation::ContextBit { index, bit } => flip_or_push(&mut p.context, index, bit),
        Mutation::PreHashOff => match p.interface {
            Interface::PreHash(ph) => {
                let at = PRE_HASHES.iter().position(|&h| h == ph).expect("listed");
                p.interface = Interface::PreHash(PRE_HASHES[(at + 1) % PRE_HASHES.len()]);
                true
            }
            _ => false,
        },
        Mutation::KeyBit { index, bit } => flip(&mut p.public_key, index, bit),
        Mutation::SignatureLonger => {
            p.signature.push(0);
            true
        }
        Mutation::SignatureShorter => p.signature.pop().is_some(),
        Mutation::KeyShorter => p.public_key.pop().is_some(),
        Mutation::ContextTooLong => {
            p.context = (0..CONTEXT_TOO_LONG).map(|i| seed[i % 32]).collect();
            true
        }
        Mutation::RandomSignature { value } => {
            let mut state = u64::from(value) ^ u64::from_le_bytes(seed[..8].try_into().expect("8"));
            for byte in &mut p.signature {
                state = state
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1);
                *byte = state.to_le_bytes()[7];
            }
            true
        }
    }
}

fn hint<'a>(t: &Table1, p: &'a mut Presented) -> &'a mut [u8] {
    &mut p.signature[t.hint_offset()..]
}

fn flip(bytes: &mut [u8], index: usize, bit: u8) -> bool {
    if bytes.is_empty() {
        return false;
    }
    let len = bytes.len();
    bytes[index % len] ^= bit;
    true
}

fn flip_or_push(bytes: &mut Vec<u8>, index: usize, bit: u8) -> bool {
    if bytes.is_empty() {
        bytes.push(0);
        true
    } else {
        flip(bytes, index, bit)
    }
}

fn z_boundary(t: &Table1, signature: &mut [u8], index: usize, which: u8) -> bool {
    let bound = t.gamma1 - t.beta;
    let values = [
        t.gamma1,
        bound,
        bound - 1,
        -bound,
        -bound + 1,
        -t.gamma1 + 1,
    ];
    let z = values[usize::from(which) % values.len()];
    let raw = u32::try_from(t.gamma1 - z).expect("γ1 - z lies in [0, 2γ1)");
    let index = index % (t.l * 256);
    encode::set_field(&mut signature[t.z_offset()..], t.z_bits(), index, raw);
    true
}

fn counts(t: &Table1, hint: &[u8]) -> Vec<usize> {
    hint[t.omega..t.omega + t.k]
        .iter()
        .map(|&c| usize::from(c))
        .collect()
}

fn hint_count_decreases(t: &Table1, hint: &mut [u8], row: usize) -> bool {
    let i = 1 + row % (t.k - 1);
    let before = hint[t.omega + i - 1];
    if before == 0 {
        return false;
    }
    hint[t.omega + i] = before - 1;
    true
}

fn hint_swap(t: &Table1, hint: &mut [u8], index: usize) -> bool {
    let ends = counts(t, hint);
    let mut pairs = Vec::new();
    let mut start = 0;
    for &end in &ends {
        pairs.extend(start..end.saturating_sub(1));
        start = end;
    }
    if pairs.is_empty() {
        return false;
    }
    let j = pairs[index % pairs.len()];
    hint.swap(j, j + 1);
    true
}

fn hint_trailing(t: &Table1, hint: &mut [u8], index: usize, value: u8) -> bool {
    let last = usize::from(hint[t.omega + t.k - 1]);
    if last >= t.omega {
        return false;
    }
    hint[last + index % (t.omega - last)] = value | 1;
    true
}

fn hint_extra(t: &Table1, hint: &mut [u8]) -> bool {
    let ends = counts(t, hint);
    let last = ends[t.k - 1];
    let start = if t.k > 1 { ends[t.k - 2] } else { 0 };
    if last >= t.omega {
        return false;
    }
    let position = if last > start {
        usize::from(hint[last - 1]) + 1
    } else {
        0
    };
    let Ok(position) = u8::try_from(position) else {
        return false;
    };
    hint[last] = position;
    hint[t.omega + t.k - 1] = u8::try_from(last + 1).expect("at most ω");
    true
}

pub fn compare(case: &Case, counts: &mut Counts) -> Outcome {
    let p = &case.presented;
    let ours = oracles::ours(p);
    counts.verdict(ours);
    let accepted = [u8::from(ours.accepted())];
    if !case.mutated {
        agree(counts, UNMUTATED_ACCEPTED, (&accepted, &[1]), p);
    }
    let rustcrypto_answers = ours != Ours::Key(KeyError::Length);
    let rustcrypto = oracle_or!(
        oracles::rustcrypto(p),
        rustcrypto_answers.then_some(ours.accepted())
    );
    assert_eq!(
        rustcrypto.is_some(),
        rustcrypto_answers,
        "RustCrypto answers exactly where the key has its length, on {p:?}"
    );
    match rustcrypto {
        Some(theirs) => agree(counts, OURS_RUSTCRYPTO, (&accepted, &[u8::from(theirs)]), p),
        None => fixed_length(p, ours, counts),
    }
    for (check, answers) in [
        (OURS_LIBCRUX, oracles::libcrux_answers(p)),
        (OURS_FIPS204, oracles::fips204_answers(p)),
    ] {
        let answer = oracle_or!(
            if check == OURS_LIBCRUX {
                oracles::libcrux(p)
            } else {
                oracles::fips204(p)
            },
            answers.then_some(ours.accepted())
        );
        assert_eq!(
            answer.is_some(),
            answers,
            "{} answers exactly where its lengths and interface allow, on {p:?}",
            crate::CHECKS[check]
        );
        match answer {
            Some(theirs) => agree(counts, check, (&accepted, &[u8::from(theirs)]), p),
            None => not_compared(p, ours, counts),
        }
    }
    compare_keys(case, counts);
    Outcome { ours, rustcrypto }
}

fn fixed_length(p: &Presented, ours: Ours, counts: &mut Counts) {
    assert_eq!(
        ours,
        Ours::Key(KeyError::Length),
        "only a key of the wrong length escapes RustCrypto's ml-dsa, and ml-dsa-verify refuses it, on {p:?}"
    );
    counts.class(FIXED_LENGTH_KEY);
}

fn not_compared(p: &Presented, ours: Ours, counts: &mut Counts) {
    let t = Table1::of(p.set);
    if p.public_key.len() != t.public_key {
        assert_eq!(ours, Ours::Key(KeyError::Length), "on {p:?}");
        counts.class(FIXED_LENGTH_KEY);
    } else if p.signature.len() != t.signature() {
        assert!(
            !ours.accepted(),
            "a signature of the wrong length, on {p:?}"
        );
        counts.class(FIXED_LENGTH_SIGNATURE);
    } else {
        assert!(
            matches!(
                p.interface,
                Interface::PreHash(_) | Interface::Mu | Interface::Internal
            ),
            "every oracle takes ML-DSA.Verify, on {p:?}"
        );
        counts.class(NO_INTERFACE);
    }
}

fn compare_keys(case: &Case, counts: &mut Counts) {
    let input = &case.input;
    let fips204 = oracle_or!(
        oracles::fips204_public_key(input.set, &input.seed),
        case.signed.public_key.clone()
    );
    agree(
        counts,
        KEYS_FIPS204,
        (&case.signed.public_key, &fips204),
        &input.set,
    );
    if input.interface != Interface::Pure {
        let libcrux = oracle_or!(
            oracles::libcrux_public_key(input.set, &input.seed),
            case.signed.public_key.clone()
        );
        agree(
            counts,
            KEYS_LIBCRUX,
            (&case.signed.public_key, &libcrux),
            &input.set,
        );
        return;
    }
    let libcrux = oracle_or!(
        oracles::libcrux_sign(
            input.set,
            &input.seed,
            &input.message,
            &input.context,
            &input.rnd,
        ),
        oracles::Signed {
            public_key: case.signed.public_key.clone(),
            signature: case.signed.signature.clone(),
        }
    );
    agree(
        counts,
        KEYS_LIBCRUX,
        (&case.signed.public_key, &libcrux.public_key),
        &input.set,
    );
    agree(
        counts,
        SIGNATURES_LIBCRUX,
        (&case.signed.signature, &libcrux.signature),
        &(input.set, &input.message, &input.context),
    );
}
