use crate::checks::{Case, Outcome};
use crate::encode;
use crate::harness::{CANARIES, Counts};
use crate::input::{Interface, Mutation};
use crate::oracles;

const ACCEPTS_EVERYTHING: usize = 0;
const CONTEXT_DROPPED: usize = 1;
const PRE_HASH_OID_DROPPED: usize = 2;
const HINT_TRAILING_UNCHECKED: usize = 3;

const _: () = assert!(CANARIES.len() == 4, "every canary has an index above");

const ACCEPT: [u8; 1] = [1];

pub fn run(case: &Case, outcome: &Outcome, counts: &mut Counts) {
    accepts_everything(outcome, counts);
    accepted_like_unmutated(case, outcome, counts);
    pre_hash_oid_dropped(case, outcome, counts);
}

fn accepts_everything(outcome: &Outcome, counts: &mut Counts) {
    let Some(theirs) = outcome.rustcrypto else {
        return;
    };
    counts.canary(ACCEPTS_EVERYTHING, !theirs, &ACCEPT, &[u8::from(theirs)]);
}

fn accepted_like_unmutated(case: &Case, outcome: &Outcome, counts: &mut Counts) {
    let canary = match case.input.mutation {
        Mutation::ContextBit { .. } if case.input.interface == Interface::Pure => CONTEXT_DROPPED,
        Mutation::HintTrailingNonzero { .. } => HINT_TRAILING_UNCHECKED,
        _ => return,
    };
    let Some(theirs) = outcome.rustcrypto else {
        return;
    };
    counts.canary(canary, case.mutated, &ACCEPT, &[u8::from(theirs)]);
}

fn pre_hash_oid_dropped(case: &Case, outcome: &Outcome, counts: &mut Counts) {
    let (Interface::PreHash(ph), false) = (case.presented.interface, case.mutated) else {
        return;
    };
    let p = &case.presented;
    let m_prime = encode::prehash_message(ph, &p.message, &p.context, false);
    let planted = oracles::rustcrypto_internal(p.set, &p.public_key, &m_prime, &p.signature);
    counts.canary(
        PRE_HASH_OID_DROPPED,
        true,
        &[u8::from(planted)],
        &[u8::from(outcome.ours.accepted())],
    );
}
