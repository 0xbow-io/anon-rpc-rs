#![no_main]

use anon_rpc_nym::dir::ics23::{self, IAVL, PROOF_PATH_DEPTH_MAX, Spec, TENDERMINT};
use ics23_upstream::{
    CommitmentProof, HostFunctionsManager, ProofSpec, calculate_existence_root, commitment_proof,
    iavl_spec, tendermint_spec, verify_membership,
};
use libfuzzer_sys::fuzz_target;
use prost::Message;

fn upstream_accepts(proof: &CommitmentProof, spec: &ProofSpec, root: &[u8]) -> bool {
    let Some(commitment_proof::Proof::Exist(exist)) = &proof.proof else {
        return false;
    };
    verify_membership::<HostFunctionsManager>(proof, spec, &root.to_vec(), &exist.key, &exist.value)
}

fn ours_accepts(bytes: &[u8], spec: Spec) -> Option<[u8; 32]> {
    let proof = ics23::decode_commitment(bytes).ok()?;
    let root = ics23::existence_root(&proof).ok()?;
    ics23::verify_existence(&proof, spec, &root, proof.key, proof.value).ok()?;
    Some(root)
}

fn check(bytes: &[u8], ours_spec: Spec, spec: &ProofSpec) {
    let upstream = CommitmentProof::decode(bytes);
    if let Some(root) = ours_accepts(bytes, ours_spec) {
        let proof = upstream
            .as_ref()
            .expect("prost decodes every proof we accept");
        assert!(
            upstream_accepts(proof, spec, &root),
            "we accept a proof ics23 rejects"
        );
    }
    let Ok(proof) = upstream else {
        return;
    };
    let Some(commitment_proof::Proof::Exist(exist)) = &proof.proof else {
        return;
    };
    let Ok(root) = calculate_existence_root::<HostFunctionsManager>(exist) else {
        return;
    };
    if !upstream_accepts(&proof, spec, &root) || exist.path.len() > PROOF_PATH_DEPTH_MAX {
        return;
    }
    let canonical = proof.encode_to_vec();
    assert_eq!(
        ours_accepts(&canonical, ours_spec).map(Vec::from),
        Some(root),
        "we reject a proof ics23 accepts"
    );
}

fuzz_target!(|input: &[u8]| {
    let Some((&which, bytes)) = input.split_first() else {
        return;
    };
    if which & 1 == 0 {
        check(bytes, IAVL, &iavl_spec());
    } else {
        check(bytes, TENDERMINT, &tendermint_spec());
    }
});
