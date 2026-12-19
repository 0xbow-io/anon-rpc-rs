use num_bigint_dig::BigUint;

use crate::checks::{Case, Outcome, i2osp};
use crate::encode;
use crate::harness::{CANARIES, Counts};
use crate::input::{Mutation, Scheme};
use crate::keys::signer;

const ACCEPTS_EVERYTHING: usize = 0;
const PKCS1_PREFIX_DROPPED: usize = 1;
const UNREDUCED_ACCEPTED: usize = 2;
const TOP_OCTET_DROPPED: usize = 3;

const _: () = assert!(CANARIES.len() == 4, "every canary has an index above");

const ACCEPT: [u8; 1] = [1];

pub fn run(case: &Case, outcome: &Outcome, counts: &mut Counts) {
    accepts_everything(outcome, counts);
    pkcs1_prefix_dropped(case, outcome, counts);
    accepted_like_baseline(case, outcome, counts);
}

fn accepts_everything(outcome: &Outcome, counts: &mut Counts) {
    let Some(theirs) = outcome.rustcrypto else {
        return;
    };
    counts.canary(ACCEPTS_EVERYTHING, !theirs, &ACCEPT, &[u8::from(theirs)]);
}

fn pkcs1_prefix_dropped(case: &Case, outcome: &Outcome, counts: &mut Counts) {
    let (Some(signature), Scheme::Pkcs1 { hash }) =
        (&outcome.rustcrypto_signature, case.sign_scheme)
    else {
        return;
    };
    let key = signer(case.key);
    let k = key.n.len();
    let m = BigUint::from_bytes_be(signature).modpow(&BigUint::from_bytes_be(&key.e), &key.modulus);
    let planted = encode::pkcs1_unprefixed(hash, &case.message, k);
    counts.canary(PKCS1_PREFIX_DROPPED, true, &planted, &i2osp(&m, k));
}

fn accepted_like_baseline(case: &Case, outcome: &Outcome, counts: &mut Counts) {
    let canary = match case.mutation {
        Mutation::SignaturePlusModulus => UNREDUCED_ACCEPTED,
        Mutation::TopOctet { .. } => TOP_OCTET_DROPPED,
        _ => return,
    };
    let (Some(baseline), Some(theirs)) = (outcome.baseline_accepted, outcome.aws_lc) else {
        return;
    };
    counts.canary(canary, baseline, &ACCEPT, &[u8::from(theirs)]);
}
