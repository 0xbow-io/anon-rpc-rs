# Changelog

## [Unreleased]

The tls library has no release, and its API might change before 0.1.0.

### Added

- `LinkClient`, `LinkConfig` and `LinkVerifier`: a client for Tor's link handshake whose ClientHello is Arti 0.49's on rustls 0.23.46 and ring 0.17.14, octet for octet, extension order included. It offers no ML-KEM. `LinkVerifier` accepts a relay's self-signed certificate and gives the SHA-256 of its DER through `leaf_sha256`. The handshake still checks the server's signature, over TLS 1.3 only in a scheme its own hello offers. Over TLS 1.3 it accepts a stapled OCSP response in a Certificate entry and ignores it, as rustls does. `messages::decode_certificate` now takes the extension types the hello offered.
- TLS 1.2 for `LinkClient`, in the modules `tls12` and `prf`: ECDHE with X25519, P-256 or P-384, AES-128-GCM, AES-256-GCM and ChaCha20-Poly1305, ECDSA, Ed25519, RSASSA-PKCS1-v1_5 and RSASSA-PSS server signatures, and the extended master secret, which it requires (RFC 7627). It has no renegotiation, resumption, CBC or static RSA. It adds `Reason::ExtendedMasterSecret`, `Reason::Renegotiation` and `Reason::PointFormat`, and the trait `prf::PrfProvider`, which the provider of a `LinkClient` implements: `AwsLc` with aws-lc's PRF, `Floor` with the default over its hash.
- Interoperability tests of `LinkClient` against a rustls 0.23.46 server: 81 TLS 1.2 and 54 TLS 1.3 handshakes over every suite, group and signature scheme, and the TLS 1.2 refusals. A known-answer test compares its hello with Arti's captured hello.
- The Lean specification's TLS 1.2 key schedule, `Tls.Spec.Tls12`: RFC 5246's PRF, key block and verify_data, and RFC 7627's extended master secret, with 9 rustls-generated key schedules under `lean/vectors/tls12`.
- `AlertDescription::GeneralError`, RFC 9846's `general_error(117)`. The client read that code as `AlertDescription::Unknown(117)`.
- `tls-client`: a sans-I/O TLS 1.3 client (RFC 9846) with typestate handshake states, the hybrid key shares SecP384r1MLKEM1024, X25519MLKEM768 and SecP256r1MLKEM768 (RFC 10024) beside P-384, X25519 and P-256, a per-endpoint cache of the server's group, AES-128-GCM, AES-256-GCM and ChaCha20-Poly1305, certificates through `x509-verify` (Ed25519, ECDSA P-256 and P-384, RSA-PSS, ML-DSA and Merkle Tree Certificates), ML-DSA in CertificateVerify (draft-ietf-tls-mldsa-06), ALPN, KeyUpdate and the exporter, behind the `Provider` trait.
- `tls-client-aws-lc`: a `Provider` over aws-lc-rs, the primitives rustls's default provider runs. It refuses a P-256 or P-384 key share in SEC 1's hybrid form, which aws-lc-rs takes and RFC 9846 section 4.3.8.2 rules out.
- `tls-client-floor`: a `no_std` `Provider` over the first-party libraries sha2-hmac, aes-gcm, chacha20-poly1305, ml-kem, ecc-p256, ecc-p384, x25519, ed25519, rsa-verify and ml-dsa-verify, with randomness from the `Entropy` source the caller passes: a function, or a type that implements the trait.
- `Client::new` takes the `Config` by value and keeps a copy of the server name, and `Client::has_plaintext` says whether received data waits.
- `Config` and `Client` take the trust store's type, any `verify::ServerVerifier`: a borrow, or on targets with pointer-width atomics an `Arc`, for a client that outlives the caller's borrows, such as one kept in a connection pool. `ServerVerifier::verify_chain` is generic in the provider's signature verifier.
- `roots::Roots`: a `ServerVerifier` that owns its root certificates and decodes only the ones a chain names as its issuer. `verify::Either` accepts a chain that either of two trust stores accepts.
- `CipherSuite::DEFAULT`: the suites the client offers by default.
- `tls-testkit`: generated certificate chains and Merkle Tree Certificates, rustls servers with every group the client offers (SecP384r1MLKEM1024 written for it, which rustls 0.23 lacks), and an in-memory pump.
- Known-answer tests over the Lean specification's vectors: RFC 8448's traces, the rustls-generated hybrid traces, and the refusal vectors.
- Interoperability tests against a rustls 0.23.46 server for every group, suite and certificate key kind, with and without a HelloRetryRequest, and with a Merkle Tree Certificate.
- `fuzz`: a differential fuzz target against the rustls 0.23.46 client on generated server flights, which also runs the client on both providers, and a `provider` target comparing the two providers primitive by primitive, each with a seeded replay. The client target also checks every call as a step: what holds between calls, what a call may change, and that a closed or failed client stays so.
- `bench`: instruction, cycle and heap counts of handshakes and records on both providers against the rustls client.
- `Config::key_shares` and `NamedGroup::DEFAULT_SHARES`: the first ClientHello can share up to three groups, and by default shares SecP384r1MLKEM1024, X25519MLKEM768 and X25519, so a server that takes any of them needs no HelloRetryRequest. A cached group is shared alone.
- `tls-client::machine`: appendix A.1's client state machine as one function, `machine::next`, which the handshake asserts each transition it takes against.
- Two Lean packages. `crates/tls-client/lean` extracts the client, its trust store and its cache and proves them against RFC 9846 and RFC 5280. `crates/tls-client-floor/lean` extracts the first-party provider, proves that its primitives meet what those theorems ask of a provider, and states the end-to-end theorem `TlsClientFloor.shipped` for the two crates.

### Fixed

- `Client::export` returns `Error::Config` for an output longer than 255 times the suite's hash length, the most HKDF-Expand produces (RFC 5869 section 2.3), where it panicked. `schedule::expand_label` returns `LabelError` for that length.
- The client's alert follows the specification where a message has two faults. An extension block that repeats a type and is also malformed is `decode_error`. A Certificate with a refused entry and a trailing byte gets the entry's alert. A KeyUpdate with a value other than 0 or 1 is `illegal_parameter` even with a trailing byte.
- A record received after the one numbered 2^64 - 1 under a key is refused with `bad_record_mac`, RFC 9846 section 6.2's alert for every record that can't be deprotected. It was `internal_error`, which a record the client would send past that number still gets.
- `Client::input` ignores the octets that follow `close_notify` in the same call, as it did those of later calls (RFC 9846 section 6.1). It processed them, so late data was delivered and late junk failed the connection.
- `Client::write` returns `Error::BufferFull` and leaves the connection open when the write key is due for an update and the output has no room for the KeyUpdate. It failed the connection, where `BufferFull` otherwise asks the caller to send the output and write again.
- The client ignores a NewSessionTicket without decoding it, as RFC 9846 section 4.7.1 requires of a client that doesn't resume. It decoded the message and refused a malformed one, such as one with an empty ticket, with `decode_error` or `illegal_parameter`. `messages::check_new_session_ticket` is gone.
- The client sends at most `MAX_KEY_UPDATES`, 2^48 - 1, KeyUpdates (RFC 9846 section 4.7.3). After the last one it ignores a server's `update_requested`, and a write that finds the key due for an update fails with `Error::Bound(InternalError, Bound::KeyUpdates)` rather than protect more records under it (section 5.5). It counted no updates. `Bound::KeyUpdates` is new.
- A CertificateRequest with an empty extension block is refused with `missing_extension`, as it lacks `signature_algorithms`. The decoder required at least 2 octets of extensions, RFC 8446's bound, and refused it with `decode_error`; RFC 9846 section 1.2 corrects the bound to 0.
