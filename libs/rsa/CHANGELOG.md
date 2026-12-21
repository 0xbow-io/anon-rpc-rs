# Changelog

## [Unreleased]

The rsa library has no release, and its API might change before 0.1.0.

### Added

- `rsa-verify`: `verify_pss` and `verify_pkcs1v15`, RSASSA-PSS-VERIFY and RSASSA-PKCS1-V1_5-VERIFY of RFC 8017 for moduli of up to 8,192 bits. `PublicKey` makes the checks of section 3.1, and a `Refusal` gives the step that stopped a verification.
- `rsa-verify`: `Hashes`, the hash functions a verification calls, and `Sha2`, which provides the six SHA-2 functions of `sha2-hmac`.
- `rsa-verify`: `x509`, RFC 4055's constraints on RSA key and signature algorithm identifiers and on their `RSASSA-PSS-params`, over the decoded values of `asn1`; and `tls`, the RSASSA-PSS and RSASSA-PKCS1-v1_5 signature schemes of TLS 1.3.
- `rsa-verify`: Lean proofs that `verify_pss`, `verify_pkcs1v15`, `x509` and `tls` return the specification's verdict for every input. The theorems state the two inputs the crate refuses and RFC 8017 allows.
- `rsa-verify`: `verify_pkcs1v15_unprefixed`, PKCS #1 v1.5 verification of padding around the bare signed data without a DigestInfo, as Tor signs its directory documents.

### Changed

- `rsa-verify`: RSAVP1 runs on `pow_vartime` of `ecc-field` in place of `Modulus::new_public` and `Modulus::pow_public`, at seven limb counts in place of sixteen, and an RSASSA-PSS verification retires fewer instructions and cycles than `aws-lc-rs` at 2,048 to 8,192 bits.
