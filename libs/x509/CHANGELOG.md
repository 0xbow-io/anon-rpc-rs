# Changelog

## [Unreleased]

The x509 library has no release, and its API might change before 0.1.0.

### Added

- `x509-verify`: a DER decoder under named bounds; X.509 certificate and extension decoding; signature verification by algorithm identifier for ECDSA, Ed25519, RSASSA-PKCS1-v1_5, RSASSA-PSS and ML-DSA through the `Verifier` trait; RFC 5280 path validation with a bounded path search; RFC 9525 server identity; and Merkle Tree Certificate verification (draft-ietf-plants-merkle-tree-certs-09).
- `x509-verify-rustls`: a `Verifier` over the algorithms rustls's aws-lc-rs crypto provider verifies certificates with.
- `fuzz`: a differential fuzz target against rustls-webpki 0.103.17 on generated and mutated server chains, with a seeded replay.
- `crates/x509-verify/lean`: the Charon and Aeneas extraction of the crate, with proofs that its DER decoders, certificate and extension decoding, name matching, signature dispatch, Merkle Tree Certificate checks, path validation and `verify_server` accept exactly what the Lean specification accepts and refuse the rest with its error. The theorem on `verify_server` holds for a `Verifier` whose answers are its primitives' specifications', which tls-client-floor's proofs show of its own. `crates/x509-verify/lean/check.sh` checks the extraction against the source and compiles the proofs.
- `scan` is public: its loops take their body as a trait's method, and tls-client runs its loops over certificates through them, so that the extraction covers those too.
- `bench`: instruction, cycle, heap and size counts against rustls-webpki 0.103.17.
- `path::MAX_NAME_CONSTRAINT_CHECKS` and `names::MAX_MATCHED_RDN_ATTRIBUTES` bound the name constraint and RDN comparisons of one verification, and the path search stops once its candidate budget is spent.
- x509-limbo's denial-of-service cases in the known-answer test, and `fuzz/examples/worst.rs`, which times the chains that reach the work bounds.
- The Lean specification's `Bounds`: the four work bounds as explicit parameters over RFC 5280's unbounded algorithm, with `validatePath` and `verifyServer` under the crate's values, and `generated-bounds.txt`, which pins each bound at and one past its limit.
- x509-limbo's server-validation cases from `lean/vectors-official/` in the known-answer test, with the specification's 37 scope cases.

### Changed

- `x509-verify` applies RFC 4055's RSA identifier rules through rsa-verify's `x509` module and drops its own `rsa` module. `Error::RsaAlgorithm` and `Error::RsaUse` carry rsa-verify's `AlgorithmError` and `UseError`, `PublicKey::Rsa` carries its `KeyAlgorithm`, and `SignatureAlgorithm` takes a lifetime for its `Rsa` variant. The verdicts and refusal names are unchanged.

### Fixed

- `Certificate::decode` refuses a `signatureValue` that isn't whole octets with `Error::BadSignature` (RFC 5280 section 4.1.1.3), so a trust anchor certificate, whose signature is never verified, is refused for it as rustls-webpki refuses it. The specification's `Certificate.decode` does the same, `lean/vectors/fuzz-differential.txt` holds the fuzz target's minimized finding, and `generated-mtc.txt` a Merkle Tree Certificate refused the same way before its `MTCProof` is read.
- `PublicKey::decode` and `SignatureAlgorithm::decode` refuse an `RSAPublicKey`, and the `HashAlgorithm` and `MaskGenAlgorithm` in RSASSA-PSS parameters, with the first refusal in octet order, as the specification does. Octets after one of them hid a refusal inside it behind `der.trailingData`. Both refused such a key or algorithm.
- `MtcCa::from_certificate` refuses an `MTCCertificationAuthority` extension with the first refusal in octet order, as the specification does. Octets after its SEQUENCE hid a refusal inside it behind `der.trailingData`. Both refused such a certificate.
- `BitString::bit` and `DateTime::seconds` no longer panic on values that a caller can build. An octet string whose bits overflow a 32-bit `usize` counts octets instead, and a day of 0 saturates.
