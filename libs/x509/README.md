# x509

The certificate layer of a TLS 1.3 client, in the `no_std` crate `x509-verify`, which allocates nothing:

- DER (X.690) under named bounds, with a generic decoder for any encoding.
- X.509 certificates and the extensions a TLS client processes (RFC 5280).
- Signature verification by algorithm identifier: ECDSA on P-256 and P-384, Ed25519, RSASSA-PKCS1-v1_5 and RSASSA-PSS under RFC 4055's identifier rules, and ML-DSA-44, -65 and -87 (RFC 9881).
- Path validation (RFC 5280 section 6.1) with a bounded path search, and server identity (RFC 9525).
- Merkle Tree Certificates (draft-ietf-plants-merkle-tree-certs-09): the Merkle subtree proofs and section 7.2's verification of a certificate whose signature is an `MTCProof`.

The crate follows the Lean specification under `lean/` (`X509.Spec`) function by function, and each module names the part it implements. The signature primitives sit behind the `Verifier` trait. The `x509-verify-rustls` crate fills it with the algorithms that rustls's aws-lc-rs crypto provider verifies certificates with, from rustls-webpki 0.103; it is the reference the fuzz targets and benchmarks compare against, and no released crate depends on it.

```rust
use x509_verify::DateTime;
use x509_verify::cert::Certificate;
use x509_verify::path::{ReferenceId, TrustAnchor, verify_server};
use x509_verify_rustls::AwsLcRs;

fn check(root: &[u8], leaf: &[u8], intermediate: &[u8], now: DateTime) -> Result<(), x509_verify::Error> {
    let root = Certificate::decode(root)?;
    let anchors = [TrustAnchor::from_certificate(&root)?];
    verify_server(&AwsLcRs, &anchors, leaf, &[intermediate], now, ReferenceId::Dns(b"example.com"))
}
```

Every refusal is a variant of `x509_verify::Error`, with the specification's constructor names from `Error::name` and `Error::detail`.

## Specifications

| Module | Specification |
|---|---|
| `der`, `generic`, `reader` | DER, ITU-T X.690 (02/2021) clauses 8, 10 and 11, with each refusal naming the clause it breaks. |
| `cert` | RFC 5280 sections 4.1 and 4.2; the fields a `TBSCertificateLogEntry` copies, draft-ietf-plants-merkle-tree-certs-09 section 5.2.1. |
| `extensions` | RFC 5280 section 4.2.1. The module is `IMPLICIT TAGS` (RFC 5280 appendix A.2), so the tags of `GeneralName` replace those of its alternatives, except `directoryName`, whose `Name` is a CHOICE and keeps its tag (X.680 section 31.2.7). An `iPAddress` constraint's mask must be RFC 4632 section 3.1's prefix form. |
| `names` | Distinguished name matching, RFC 5280 section 7.1, with RFC 4518 section 2's preparation and RFC 3454 appendix B.2's case folding on ASCII; DNS names, RFC 1034 section 3.5 as RFC 1123 section 2.1 relaxes it, at most 253 octets (RFC 1034 section 3.1); server identity, RFC 9525 sections 6.3 and 6.4; name constraints, RFC 5280 section 4.2.1.10. |
| `signature` | ECDSA, RFC 5758 section 3.2 and RFC 5480 section 2; Ed25519, RFC 8410 sections 3 and 6; RSASSA-PSS and RSASSA-PKCS1-v1_5, RFC 4055 sections 3 and 5 and RFC 8017; ML-DSA, RFC 9881 sections 2 to 5, over FIPS 204 Table 1's parameter sets. |
| `path` | RFC 5280 section 6.1, with RFC 4158's depth-first path building under the work bounds below, and the end-entity checks of RFC 8446 section 4.4.2.2 and RFC 9525 section 6. |
| `mtc` | draft-ietf-plants-merkle-tree-certs-09 sections 4.1, 4.3.2, 4.4.3, 4.5.1 and 7.2, with SHA-256 as `HASH`; trust anchor IDs, draft-ietf-tls-trust-anchor-ids-08 section 4, as RELATIVE-OIDs under `1.3.6.1.4.1`. |

## Limits

The DER decoder and the path search refuse input past these bounds:

| Constant | Value | Refusal |
|---|---|---|
| `der::MAX_DEPTH` | 32 nested constructed values | `der.depthExceeded` |
| `der::MAX_ELEMENTS` | 4,096 components in one constructed value or list | `der.tooManyElements` |
| `der::MAX_TAG_NUMBER_OCTETS` | 4 octets of high tag number | `der.tagNumberOverflow` |
| `der::MAX_ARC_BITS` | 128 bits per object identifier arc | `der.oidArcOverflow` |
| `path::MAX_PATH_INTERMEDIATES` | 6 intermediates in one path, as in rustls-webpki | the search stops at that depth |
| `path::MAX_CANDIDATE_PATHS` | 32 candidate paths validated per chain | `pathBudget` |
| `path::MAX_PRESENTED_INTERMEDIATES` | 16 decodable intermediates in one chain | `pathBudget` |
| `path::MAX_SEARCH_NODES` | 65,536 partial chains visited per chain | `pathBudget` |
| `path::MAX_NAME_CONSTRAINT_CHECKS` | 250,000 comparisons of a name with a subtree per chain, as in rustls-webpki | `nameConstraintBudget` |
| `names::MAX_MATCHED_RDN_ATTRIBUTES` | 16 attributes of one RDN compared one by one | larger RDNs match only with equal encodings |
| `mtc::MAX_TRUST_ANCHOR_ID_OCTETS` | 32 octets of trust anchor ID | `mtcIssuer` |

`der::MAX_DEPTH` leaves room over X.509's deepest structure, a certificate's extensions down to a name constraint's `directoryName` attributes, which nests under 16 levels. `der::MAX_ELEMENTS` is far above a certificate's longest lists in the web PKI, its `subjectAltName` names and a name's attributes, and caps the work an input can ask for.

The last four bounds are the specification's `Bounds.profile`, explicit parameters over RFC 5280's unbounded algorithm (`Bounds.rfc5280`), so the crate and the specification refuse the same inputs. With the candidate paths, they bound the whole of one verification's work:

- At most 32 candidate paths of at most 7 certificates each, so at most 224 signature checks. The search stops at the first candidate past the budget, because no path can validate after it.
- At most 65,536 search nodes. For 16 intermediates whose names all issue each other, the unbounded search visits about 5.8 million partial chains (16 x 15 x 14 x 13 x 12 x 11), and more intermediates raise the count further; rustls-webpki bounds the same work at 200,000 calls of its chain builder. Names are compared once per chain, including each certificate's issuer with the trust anchors, so a node costs a few bit tests.
- At most 250,000 name constraint comparisons, every subtree visited counting one. A CA with thousands of subtrees over a certificate with thousands of names asks the unbounded algorithm for millions.
- Two RDNs compare in time linear in their size. Each attribute of one RDN is compared with each of the other, so the comparison stops at 16 attributes, past which an RDN matches only an identical encoding, as every name does in rustls-webpki.

`fuzz/examples/worst.rs` times chains built to reach the bounds. These are the shortest of 15 runs of a release build on an Apple M5 Max. Sixteen intermediates that all issue each other and none of which reaches a trust anchor take 349 microseconds to refuse with `pathBudget`, with no signature checked. The same with one issued by the trust anchor take 4.1 milliseconds and 222 Ed25519 signature checks to refuse for the reference identifier. x509-limbo's denial-of-service cases are in `crates/x509-verify/tests/limbo/`, which the known-answer test runs with a limit of one second each in a debug build; the slowest takes 11 milliseconds in a release build.

Decoding is strict DER. An explicitly encoded `DEFAULT` value, such as `version` v1, an extension's `critical` FALSE, `cA` FALSE or RSASSA-PSS's SHA-1 parameters, is refused with `der.explicitDefault` (X.690 section 11.5). A certificate's `signatureValue` must be whole octets, as every signature algorithm's value is (RFC 5280 section 4.1.1.3, RFC 8410 section 6), and is refused with `badSignature` otherwise: the check is in decoding because a trust anchor's signature is never verified. Distinguished names compare under RFC 4518's preparation, with insignificant space handling, for ASCII text only. Other code points compare exactly, without the NFKC normalization and the non-ASCII case folding and mappings that RFC 5280 section 7.1 asks for, which need Unicode tables. Names that differ only there don't match: a chain whose issuer name is spelled so is refused, and a `directoryName` in `excludedSubtrees` spelled so doesn't exclude the name. RFC 5280 section 4.1.2.6 has a CA encode its subject as its certificates encode their issuer, so conforming chains still build.

## Signature verification

`signature::PublicKey::decode` checks a subject public key's algorithm, parameters and encoding: uncompressed points on P-256 and P-384, 32-octet Ed25519 keys, ML-DSA keys of the parameter set's length, and RSA keys of 2048 to 8192 bits with a public exponent at most 2^33 - 1, as ring and rustls-webpki require. `signature::verify_signature` decodes the signature algorithm, pairs it with the key, applies RFC 4055 section 3.3's restrictions on keys limited to RSASSA-PSS, and passes the scheme, the key octets, the message and the signature octets to the `Verifier`. RSASSA-PSS is accepted with SHA-256, SHA-384 or SHA-512, MGF1 on the same hash and a salt as long as the hash, the parameter sets of TLS 1.3's `rsa_pss_*` schemes.

The `Verifier` runs the primitive: RFC 8017's verification for RSA, SEC 1's ECDSA verification over the DER `Ecdsa-Sig-Value`, RFC 8032 section 5.1.7 for Ed25519, and FIPS 204's ML-DSA.Verify with an empty context.

## Path validation and server identity

`path::validate_path` is RFC 5280 section 6.1 from a trust anchor over a prospective path, which it takes as indices into a slice of decoded certificates. It leaves certificate policies and revocation to the caller, requires each issuer to be a version 3 CA with `keyCertSign` when it has `keyUsage`, and applies name constraints to `dNSName`, `iPAddress` and `directoryName`. A trust anchor carries the name constraints RFC 5937 section 3 allows. `TrustAnchor::with_applied_constraints` adds constraints the relying party applies beside the certificate's own, as Mozilla limits a root whose certificate has none, and a name must meet both.

`path::verify_server` decodes the server's certificates, skips intermediates that don't decode, and searches depth first for a path to a trust anchor in the specification's order: matching trust anchors first, then each unused intermediate whose subject matches. The first valid path wins, and otherwise the first refusal met is returned. The end entity must be version 3 and not a CA, with `digitalSignature` and `id-kp-serverAuth` when it has `keyUsage` and `extKeyUsage`, and a `subjectAltName` matching the reference identifier. The subject's common name is never an identifier (RFC 9525 section 6.3). An issuer's `extKeyUsage`, when present, must allow `id-kp-serverAuth`, which is the CA/Browser Forum Baseline Requirements section 7.1.2.2 as Chromium, NSS and rustls-webpki chain it.

DNS names follow the readings that deployed clients share:

- A label can hold an underscore, as `mozilla::pkix` and rustls-webpki accept, because deployed certificates carry it. A name's last label isn't all digits (RFC 3696 section 2), so an IPv4 literal never reads as a name.
- A presented wildcard is the whole left-most label with at least two labels after it. NSS, rustls-webpki and Chromium refuse `*.tld`, and RFC 9525 section 7.1 leaves the limit to the client.
- A `dNSName` constraint with a leading dot matches only names with at least one more label, as `mozilla::pkix`, NSS and rustls-webpki read it. The empty constraint matches every name.
- A wildcard stands for one label. Against an excluded subtree it matches when it stands for any name in the subtree (CVE-2025-61727), and against a permitted subtree only when every name it stands for is in the subtree.
- A presented DNS name the profile can't read is never permitted and always excluded.

## Merkle Tree Certificates

A trust anchor can be a Merkle Tree CA, built from its CA certificate with `mtc::MtcCa::from_certificate` and extended with cosigners, a cosigner policy, trusted subtrees and revoked serial ranges. The certificate it issues is checked by `mtc::verify_mtc_signature` in place of a signature: the serial number's log and index, the issuer's CA ID, the inclusion proof of the certificate's log entry in a subtree, and either a trusted subtree hash or cosignatures that meet the policy. `mtc` also holds section 4's subtree checks: `valid_subtree`, `evaluate_inclusion_proof`, `verify_consistency_proof` and `covering_subtrees`.

## Public data

Every value the crate reads is public: certificates, trust anchors, reference identifiers, times, proofs and cosignatures. It holds no key and computes nothing from a secret, so its timing reveals nothing that the peer doesn't already have.

## Test vectors

`crates/x509-verify/tests/kat.rs` runs every line of the Lean specification's vector files under `lean/vectors/` through the crate, 751 cases in 13 files: X.690's DER rules, Chromium's signed-data cases, rustls-webpki's and rustls-platform-verifier's chains, rustls's name-matching tables, RFC 9881's ML-DSA certificates, the NIST PKITS paths, generated certificates and chains, each work bound at and one past its limit, generated Merkle Tree Certificates, Appendix C's Merkle tree vectors with their negative checks, and the differential fuzz target's minimized findings with the chains around them. Each DER case must decode and re-encode to the same octets, and the test checks each file's case count against the Lean runner's. It verifies signatures with tls-client-floor's first-party `Verifier`, so it runs in the root workspace's test build:

```sh
cargo test -p x509-verify --locked --test kat
```

The same test runs C2SP x509-limbo's server-validation cases from `lean/vectors-official/`, 79 cases, as the specification's runner does: a disagreement with limbo fails unless the specification's `scopeList` names the case, and a listed case that agrees with limbo fails too. Of the 79, 13 are listed; `X509_KAT_LIMBO_FULL=1` adds the 9,661 cases of `lean/vectors-full/` when `official.py --full` has written them. limbo's denial-of-service cases stay out of both runs by name.

The fuzz workspace, which has its own lock, runs the same test with `x509-verify-rustls` as the `Verifier`, so the signature algorithms of rustls's aws-lc-rs provider must give the same verdicts. `cargo test --manifest-path libs/x509/fuzz/Cargo.toml --locked` runs it.

## Differences from rustls-webpki

The differential fuzz target in `fuzz/` compares `path::verify_server` with rustls-webpki 0.103.17, the certificate verifier rustls uses, on generated TLS server chains. Each input builds a self-signed root, up to three intermediates presented in any order, and an end entity, signed with Ed25519 keys from fixed seeds. The input picks each certificate's version, name spelling, validity, `basicConstraints`, `keyUsage`, `extKeyUsage`, `subjectAltName`, name constraints and critical extensions, a wrong signing key, and the reference identifier. About one input in seven then has one octet of one certificate changed. Both verifiers judge the chain for server authentication at the same time, and their verdicts must agree or fall in one of these classes:

| Class | `x509-verify` | rustls-webpki |
|---|---|---|
| End-entity `keyUsage` | Refuses an end entity whose `keyUsage` lacks `digitalSignature`, which TLS 1.3's `CertificateVerify` needs (RFC 8446 section 4.4.2.2) | Doesn't read an end entity's `keyUsage` |
| Issuer `keyUsage` | Refuses an issuer whose `keyUsage` lacks `keyCertSign` (RFC 5280 section 6.1.4 n) | Doesn't read an issuer's `keyUsage` |
| Name matching | Chains an issuer name that matches the issuing certificate's subject under RFC 5280 section 7.1, such as a different case or UTF8String against PrintableString | Compares the encodings octet for octet, so the issuer is unknown |
| Explicit `DEFAULT` | Refuses `cA` FALSE spelled out in `basicConstraints` (X.690 section 11.5) | Reads it as absent |
| Trust anchor decoding | Decodes the whole trust anchor certificate as DER | Reads the anchor's subject, key and name constraints |

Any other disagreement fails the target.

One more difference lies outside the chains the target builds, whose only constraints are on `example.com`: a wildcard name no longer than an excluded constraint with a leading dot, such as `*.example.com` under `.x.example.com`. rustls-webpki drops the constraint's first label and refuses the name as excluded. `x509-verify` accepts it, as Go's `crypto/x509` and OpenSSL do, because no name the wildcard stands for lies within the subtree. `lean/vectors/generated-chains.txt` holds the case.

x509-limbo's 37 cases on which the specification disagrees with limbo fall outside these classes: rustls-webpki 0.103.17 agrees with `x509-verify` on all of them. It doesn't check the RFC 5280 profile rules on issuing CAs that section 6.1 leaves out (13 cases), reads a trust anchor certificate's subject, key and name constraints only (5), applies none of the CA/Browser Forum rules limbo tests (17), and refuses a CA certificate as the end entity (2). A planted verifier that accepts every signature must be caught wherever both verifiers refuse a bad signature, and the target checks that the comparison flags an accept against a refusal. The replay runs 2,000 inputs from each of two seeds, twice per seed. It requires both runs to agree, every class and the canary to be reached, and each seed's digest of the verdict pairs to equal the committed one. Run both seeds from the repository root:

```sh
cargo run --release --locked --manifest-path libs/x509/fuzz/Cargo.toml --example replay -- --seed 1 --inputs 2000 --digest 28e4c2529d2230b9
cargo run --release --locked --manifest-path libs/x509/fuzz/Cargo.toml --example replay -- --seed 2 --inputs 2000 --digest 9401d6a2a2215551
```

Each input that made the target fail stays in `fuzz/corpus/differential/` beside its minimized form. `fuzz/examples/chain.rs` prints the chain an input generates, which `lean/vectors/sources/fuzz-differential.txt` records for each, and `lean/vectors/generate.py` turns into the `fuzz-differential.txt` known answers.

## Proofs

The Lean specification is under `lean/`, and its vector runner checks the same files as the known-answer test. `crates/x509-verify/lean/check.sh` extracts the library to Lean with Charon and Aeneas. It checks that the committed extraction matches the source, and compiles it with the proofs against the specification's `X509.Spec.Der`. The proofs show that `decode_tag`, `decode_length` and `read_tlv` return what `decodeTag`, `decodeLength` and `readTlv` return on the octets from the same position, with a length greater than `usize::MAX` saturated to it. `decode_boolean`, `check_integer`, `decode_bit_string`, `decode_null`, `check_oid` and `check_relative_oid` refuse exactly what the specification's decoders refuse, with the same refusal, and `decode_boolean` and `decode_bit_string` return the value it decodes. `BitString::octets`, `BitString::bit` and `BitString::named_bits_minimal` equal the specification's accessors on a bit string `decode_bit_string` returns. `padded_le` is the specification's `paddedLe`, and `integer_to_u128` returns the value `decodeInteger` decodes when it fits in a `u128`. `decode_utc_time` and `decode_generalized_time` are `decodeUtcTime` and `decodeGeneralizedTime`, and `DateTime::seconds` counts the specification's seconds. `check_string` is `decodeString`: it accepts exactly the contents the specification decodes, UTF-8 included, and refuses the rest with its error. `generic::decode_universal` is `decodeUniversal`: its `Primitive` stands for the specification's `Value`, and `primitive_only` is `primitiveOnly`. The stack of frames in `generic::decode_with` is the recursive `decode`: it accepts exactly what the specification decodes, refuses the rest with its error, and reports the decoded value to the visitor in encoding order, for every visitor whose callbacks are functions. `generic::decode` and `decode_element` follow from it.

`Certificate::decode` is the specification's `Certificate.decode`: it accepts exactly the octets the specification accepts, returns the certificate it returns, and refuses the rest with its error. A decoded certificate borrows its input and keeps every list as its contents octets, so the theorem relates each field to what the specification parses from the same octets. `Extensions::find` is the specification's lookup of an extension by its object identifier, and `Decoded::decode` is its `Extensions.decode`: the same basic constraints, key usage, extended key usage, subject alternative names and name constraints, the same answer on an unrecognized critical extension, and the same error on a refusal. Name matching, the DNS identifier rules and the IP address constraint each return what the specification's `matchesUpTo`, `withinUpTo`, `dnsMatches`, `dnsWithin` and `ipWithin` return, with the attribute bound at 16.

`PublicKey::decode`, `SignatureAlgorithm::decode` and `verify_signature` are the specification's `PublicKey.decode`, `SignatureAlgorithm.decode` and `verifySignature`, with the same error on a refusal. `verify_signature` hands the signature to the caller's `Verifier`, so its theorem holds for every verifier that answers as each primitive's specification does on the keys `PublicKey::decode` accepts. `TlsClientFloor.VerifyP.sound` (`libs/tls/crates/tls-client-floor/lean/TlsClientFloor/Proofs/Verify.lean`) shows that rsa-verify, ml-dsa-verify, ed25519, ecc-p256 and ecc-p384 do, called as tls-client-floor's `Verifier` calls them, from those crates' own correctness theorems.

`mtc::valid_subtree`, `covering_subtrees`, `evaluate_inclusion_proof` and `verify_consistency_proof` are the specification's functions of the same names, over SHA-256 as sha2-hmac's proofs state it. `MtcCa::from_certificate` is `MtcCa.ofCertificate`, and `verify_mtc_signature` is `verifyMtcSignature` for every CA and certificate that decoded: the same verdict, with the same error on a refusal. The specification checks every cosignature and then asks the policy, and the library checks only the cosigners the policy lists. The proof shows that both reach the same answer, because the cosigner IDs in a decoded `MTCProof` are distinct.

`validate_path` is `validatePath`, and `verify_server` is `verifyServer`: each accepts exactly the paths or chains the specification accepts, and refuses every other with the specification's error, under the same four work bounds. `verify_server_spec` covers every end entity, list of intermediates, time and reference identifier, with trust anchors built by `TrustAnchor::from_certificate` or `TrustAnchor::from_mtc_ca`, with or without `TrustAnchor::with_applied_constraints`. Its one hypothesis is that the caller's `Verifier` answers as each primitive's specification does. `TlsClientFloor.shipped` applies it to tls-client-floor's `Verifier` through `TlsClientFloor.VerifyP.sound`, so it has no hypothesis about the first-party primitives. The specification's search is recursive and the library's is a loop over the chain. The proof shows that both visit the same partial chains in the same order, and that the search can stop once the candidate budget is spent.

The extraction doesn't model a loop that holds a reference to a value with borrows in it. So `scan` holds the library's loops over borrowed certificate data, each taking its body as a trait's method, and the proofs state one theorem for each loop.

The check also extracts the library as wasm32 with simd128, 32-bit ARM, i686 and x86_64 compile it, each over rsa-verify's and sha2-hmac's builds for the same target, and proves every function equal to the host's (`X509Verify/Proofs/<target>.lean`), so the theorems above hold on each.

`x509-verify-rustls` has no proofs. It maps each `Scheme` to a rustls-webpki algorithm and calls it, and those algorithms run in aws-lc-rs, which is C and assembly. The fuzz workspace's run of the known-answer test and the differential fuzz target exercise the mapping.

## Benchmarks

`bench/` counts the instructions retired, cycles, heap allocations and peak memory of decoding an end entity and of verifying a TLS server chain, against rustls-webpki 0.103.17, under `/usr/bin/time -l` on macOS. Each chain is a root, one intermediate and an end entity from `lean/vectors/generated-chains.txt`, and both libraries verify signatures with aws-lc-rs. It is a workspace of its own, so its build profile stays out of the repository's lockfile:

```sh
cargo build --release --manifest-path libs/x509/bench/Cargo.toml
libs/x509/bench/target/release/measure
```

On an Apple M5 Max, verifying the P-256 chain takes 1,109,567 instructions against rustls-webpki's 1,088,223, 2.0 percent more, and neither library allocates. Decoding one certificate takes 12,322 instructions against 2,340, because `x509-verify` checks every field as DER when it decodes, and rustls-webpki checks only the fields it reads. `x509-verify` also counts each component of verification on its own: the DER walk (`der`), matching the issuer's name and the reference identifier (`names`), building and validating the path with a verifier that accepts every signature (`path`), and dispatching one signature to that verifier (`signature`). On the P-256 chain these take 10,322, 1,197, 30,142 and 96 instructions. The `size-ours` and `size-webpki` binaries each verify one chain, for the size a binary takes with each library.

## License

MIT or Apache-2.0, at your option.
