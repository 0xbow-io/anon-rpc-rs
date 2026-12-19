# Changelog

## [Unreleased]

The ml-dsa library has no release, and its API might change before 0.1.0.

### Added

- `ml-dsa-verify`: `VerifyingKey`, with `verify` and `verify_prehash`, ML-DSA.Verify and HashML-DSA.Verify of FIPS 204 for ML-DSA-44, ML-DSA-65 and ML-DSA-87. HashML-DSA takes any of the 12 pre-hash functions of `PreHash`. A `Refusal` gives the check that stopped a verification.
- `ml-dsa-verify`: `ParameterSet::oid` and `ParameterSet::from_oid`, the DER-encoded object identifiers of the three parameter sets.
- `ml-dsa-verify`: Lean proofs that `verify` and `verify_prehash` give the answers of FIPS 204's ML-DSA.Verify and HashML-DSA.Verify for every input, within the crate's limits on the sampling loops.
