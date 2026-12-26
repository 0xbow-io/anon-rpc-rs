# tls

A TLS 1.3 client (RFC 9846) in the `no_std` crate `tls-client`, which needs `alloc` and leaves I/O to the caller: the caller moves bytes between the client and a transport. It offers:

- The hybrid key shares of RFC 10024, SecP384r1MLKEM1024 first and X25519MLKEM768 second, then P-384 and X25519, with SecP256r1MLKEM768 and P-256 available. `Config::key_shares` names the groups the first ClientHello shares, at most `group::MAX_KEY_SHARES`. With `NamedGroup::DEFAULT_SHARES` it shares SecP384r1MLKEM1024, X25519MLKEM768 and X25519 in a ClientHello of about 3.1 KB, so a server that takes any of them answers without a HelloRetryRequest. A HelloRetryRequest moves the client to the server's choice. `cache::FixedGroupCache` keeps the group each endpoint chose, and the next connection shares that group alone.
- TLS_AES_128_GCM_SHA256 and TLS_CHACHA20_POLY1305_SHA256 by default, and TLS_AES_256_GCM_SHA384.
- Certificates through `x509-verify`: Ed25519, ECDSA on P-256 and P-384, RSA-PSS, ML-DSA and Merkle Tree Certificates, with ML-DSA in CertificateVerify (draft-ietf-tls-mldsa-06).
- ALPN (RFC 7301), KeyUpdate in both directions, and the exporter (RFC 9846 section 7.5).
- A TLS 1.2 fallback for servers without TLS 1.3, through `Client::with_tls12`, described in [The TLS 1.2 fallback](#the-tls-12-fallback).

Each handshake state of RFC 9846 appendix A.1 is its own type, and a state's method consumes it and returns the next, so a message out of order has no method to call. The `machine` module gives appendix A.1's transitions as one function, `machine::next`, and the handshake asserts each transition it takes against it. The primitives sit behind the `Provider` trait: hashing, HMAC, the AEAD, ECDH, ML-KEM, randomness and signature verification. The `tls-client-aws-lc` crate fills it with aws-lc-rs, the primitives of rustls's default crypto provider. The `tls-client-floor` crate fills it with the first-party libraries: SHA-2 and HMAC from sha2-hmac, AES-GCM from aes-gcm, ChaCha20-Poly1305 from chacha20-poly1305, X25519 from x25519, ML-KEM from xwing-mlkem, P-256 and P-384 from ecc-p256 and ecc-p384, and signature verification from ed25519, ecc-p256, ecc-p384, rsa-verify and ml-dsa-verify. It is `no_std` and draws its randomness from the `Entropy` source, such as a function, that the caller passes to `Floor::new`. Its `known` module remembers a certificate chain that passed the path check: `Chains` is a `ServerVerifier` that asks a caller's `ChainMemo` for a `KnownChain` by a digest of the memo's partition, the server name and the certificate octets, skips the path check when the memo holds one under the same roots and inside every certificate's validity, and records a chain as soon as its path check passes. CertificateVerify still runs on every handshake. `tls-stream` and the browser worker both verify through it. HKDF and the key schedule are the crate's own, over the provider's HMAC, and follow the Lean specification under `lean/` (`Tls.Spec`).

```rust
use tls_client::verify::WebPkiVerifier;
use tls_client::{CipherSuite, Client, Config, NamedGroup, ServerName};
use tls_client_aws_lc::AwsLc;
use x509_verify::DateTime;
use x509_verify::path::TrustAnchor;

fn connect(anchors: &[TrustAnchor<'_>], now: DateTime) -> Result<(), tls_client::Error> {
    let verifier = WebPkiVerifier { anchors };
    let config = Config {
        cipher_suites: &CipherSuite::DEFAULT,
        groups: &NamedGroup::DEFAULT,
        key_shares: &NamedGroup::DEFAULT_SHARES,
        alpn: &[b"http/1.1"],
        verifier: &verifier,
        time: now,
    };
    let mut client = Client::new(&AwsLc, config, ServerName::Dns(b"example.com"), None)?;
    // Send client.output() to the server, call client.consume_output(n) for what was sent, and
    // pass what the server sends to client.input(). Once client.is_connected(), client.write()
    // and client.read() carry application data.
    client.close();
    Ok(())
}
```

A refusal is an `Error`. `Error::Local` carries the RFC's alert that the client sends and the reason, `Error::Peer` the alert the server sent, `Error::Certificate` the alert and the refusal from `x509-verify`, and `Error::Bound` the alert and one of the limits in the next section. `Error::Provider` is a failed primitive, which sends `internal_error`. `Error::BufferFull`, `Error::Closed` and `Error::Config` send no alert: the send buffer is full, the connection is closed, or the `Config` can't be used.

A Merkle Tree Certificate verifies when the anchors passed to `WebPkiVerifier` include its CA: build it with `MtcCa::from_certificate`, give it the subtree hashes it trusts, and wrap it in `TrustAnchor::from_mtc_ca`. `Roots`, the trust store a client consults before the system's trust, accepts only root certificates, so a client that takes its extra roots as DER certificates can't be configured to trust a Merkle Tree CA. `verify_server` builds paths only through the roots that a certificate of the chain names as its issuer, so the client decodes only those of a system's hundred or more, and the other roots can't change the answer. `Roots::add` also gives a root the name constraints Mozilla applies to it beside any its certificate carries, from `roots::MOZILLA_APPLIED`, so no loader can trust that root without them. The table holds the one such root in webpki-roots 1.0.12, the TUBITAK Kamu SM SSL root, limited to `.tr` names. The roots oracle in `crates/anon-rpc-tor-wasm/roots/oracle` checks every root of the native and browser bundles against webpki-roots and fails when a refresh changes a limit.

## The Tor link client

`LinkClient` is the client for Tor's link protocol: the TLS connection to a relay's ORPort. Its ClientHello is the one Arti 0.49 sends through rustls 0.23.46 on ring 0.17.14, octet for octet. It offers TLS 1.3 and 1.2 and the groups X25519, P-256 and P-384, with an X25519 share and no ML-KEM. It offers the three TLS 1.3 suites and the six TLS 1.2 ECDHE suites with AES-GCM or ChaCha20-Poly1305, and the `status_request`, `extended_master_secret` and `ec_point_formats` extensions. rustls draws a 16-bit seed for each connection and orders the extensions by a hash of each type and that seed. `LinkClient` draws the seed from the provider and orders them the same way. The caller passes the server name. Arti sends a random one, `www.` and 8 to 20 random letters and digits followed by `.com`, `.net` or `.org`, and a caller that wants the same hello does too.

A relay presents a self-signed certificate that the Tor protocol authenticates later, in its CERTS cell. `LinkVerifier` accepts any certificate whose key and extensions `x509-verify` decodes, and refuses one with a critical extension it doesn't recognize, as rustls does when Arti runs it. It keeps the SHA-256 of the end entity's DER for the caller to check against that cell's `SIGNING_V_TLS_CERT`: `client.verifier().leaf_sha256()`. The handshake still checks the server's CertificateVerify or ServerKeyExchange signature with that key. Over TLS 1.3, as in rustls, CertificateVerify must use one of the nine schemes the link hello offers, so an ML-DSA signature is `illegal_parameter`. A Certificate entry can carry a stapled OCSP response in the `status_request` extension the hello offered, and the client ignores it.

The server picks the version. Over TLS 1.3, `LinkClient` hands the ServerHello to the same handshake states as `Client`. Over TLS 1.2, the `tls12` module runs the handshake that rustls's client runs, ECDHE only, and also requires the extended master secret (RFC 7627). The server signs with ECDSA, Ed25519, RSASSA-PKCS1-v1_5 or RSASSA-PSS. It has no renegotiation, resumption, CBC suites or static RSA key exchange. A HelloRequest after the handshake gets a `no_renegotiation` warning, and the connection carries on.

`LinkClient` takes a provider that implements `prf::PrfProvider`, the TLS 1.2 PRF of RFC 5246 section 5. The trait's default method computes it with the provider's hash, keying HMAC once for each call. `AwsLc` overrides it with aws-lc's own PRF, the one rustls calls, and `Floor` spells out the default, a call of `prf::prf`. Charon leaves a trait's provided methods out of another crate's extraction, so the floor's Lean extraction holds the method only when the impl writes it. Another provider needs one line: `impl PrfProvider for MyProvider {}`. `Client::input` needs one too, because a client from `Client::with_tls12` can run TLS 1.2.

```rust
use tls_client::{LinkClient, LinkConfig, LinkVerifier};
use tls_client_aws_lc::AwsLc;
use x509_verify::DateTime;

fn link(name: &[u8], now: DateTime) -> Result<(), tls_client::Error> {
    let config = LinkConfig { verifier: LinkVerifier::new(), time: now };
    let mut client = LinkClient::new(&AwsLc, config, name)?;
    // Move bytes as with Client. Once client.is_connected(), compare
    // client.verifier().leaf_sha256() with the relay's CERTS cell.
    client.close();
    Ok(())
}
```

### Where the link client differs from Arti

Arti 0.49 runs rustls 0.23.46 on ring 0.17.14 for the link, and `LinkClient` gives a different verdict in a few cases. The `link12` classes under [Differential fuzzing](#differential-fuzzing) give the reason for each one that the fuzz target reaches. `LinkClient` refuses these servers, which rustls connects to:

- A TLS 1.2 server that doesn't negotiate the extended master secret. rustls requires it only when its provider is in FIPS mode, and ring's isn't. `LinkClient` refuses with `Reason::ExtendedMasterSecret`.
- A warning alert between the fragments of a handshake message (`InterleavedUserCanceled`).
- An end entity that `x509-verify` can't decode (`LeafDecode`).
- A TLS 1.2 ServerHello with an extension that a TLS 1.2 server doesn't send (`ServerHelloExtension`).

An RSA key under 2,048 bits fails in `x509-verify`, which needs a modulus of 2,048 to 8,192 bits, and ring refuses it later in the handshake, so only the alert differs.

`LinkClient` accepts a `change_cipher_spec` record before the ServerHello (`CcsBeforeHello`) and a run of up to `MAX_EMPTY_RECORDS` (32) empty records, handshake records included (`EmptyHandshake`). rustls refuses both.

`TlsClientFloor.shipped_link` covers `LinkClient` over the first-party provider. [Proofs](#proofs) says what it states and what it leaves out.

## The TLS 1.2 fallback

`Client::with_tls12` takes the same arguments as `Client::new` and returns a `Client` that offers TLS 1.3 and TLS 1.2 in one ClientHello, for servers that don't speak TLS 1.3. Its provider implements `prf::PrfProvider`. The TLS 1.3 part of the hello is the one `Client::new` sends for the same `Config`, and a server that picks TLS 1.3 gets the same handshake states. The TLS 1.2 part offers a subset of what rustls's client supports:

- ECDHE over the groups of `Config::groups` that have no ML-KEM part: X25519, P-256 and P-384, as the TLS 1.3 part offers them. The TLS 1.2 offer and the groups a ServerKeyExchange may pick are this one list. A `Config` with none of them is `Error::Config`.
- The six ECDHE suites with ECDSA or RSA signatures whose AEAD is one of the configured TLS 1.3 suites': AES-128-GCM, AES-256-GCM or ChaCha20-Poly1305.
- Server signatures in ECDSA, Ed25519, RSASSA-PKCS1-v1_5 and RSASSA-PSS.
- The extended master secret, which it requires (RFC 7627), and the `renegotiation_info` signaling suite (RFC 5746). It has no renegotiation, resumption, CBC suites or static RSA key exchange.

Over TLS 1.2 the client runs the `tls12` states that `LinkClient` runs, with the verifier of its `Config`. As over TLS 1.3, the chain must reach one of its roots and name the server. A TLS 1.2 ServerHello can echo `server_name` and select one ALPN protocol the hello offered. A ServerHello random that ends in RFC 8446 section 4.1.3's downgrade sentinel is `illegal_parameter`. After a HelloRetryRequest the second ClientHello offers both versions again.

Until the version is known, `inbox` buffers the server's records. An empty handshake record makes no progress, so it counts toward `MAX_EMPTY_RECORDS` as it does in a connection, and past the bound the client refuses with `unexpected_message` and `Bound::EmptyRecords`. The inbox picks a version only on a record that holds octets, and a connection that replays the buffer starts its own count after that record, so a run of empty records never picks TLS 1.3 and the bound applies once. A TLS 1.2 connection refuses an empty handshake record (`Reason::EmptyRecord`, RFC 5246 section 6.2.1), so a TLS 1.2 server that sends one before its ServerHello is refused. The TLS 1.3 states that the client hands a ServerHello to didn't encode its two-version hello, so they hold no offset of its key shares (`Prior::First` with `None`) and refuse a HelloRetryRequest with `unexpected_message`. A `Client` from `Client::new` holds the offset and accepts one as before. `copy_publics` checks that each share fits before it copies it and stops at the first that doesn't, so no hello can make it panic. A HelloRetryRequest's cookie can make the second ClientHello nearly a record long, and a caller may pass the server's flight before it takes the first ClientHello from `output`. The two-version client and `LinkClient` check that the second ClientHello fits the output buffer before they write it, and refuse with `Error::BufferFull` when it doesn't, as `Client::new`'s connection does.

`Client::version` gives 0x0304 or 0x0303 after the client connects, and `Client::suite_code` gives the suite's code over either version. `Client::cipher_suite` names TLS 1.3 suites only, so it gives `None` over TLS 1.2. `Client::export` is `Error::Config` over TLS 1.2, which has no RFC 9846 exporter. The two-version client is a second variant of `Client`, so a `Client` from `Client::new` runs only the TLS 1.3 client.

`TlsClientFloor.shipped_dual` covers a `Client` from `Client::with_tls12`, over the first-party provider and whichever version the server picks. [Proofs](#proofs) says what it states.

### Where the TLS 1.2 client is stricter than RFC 5246

The client refuses these inputs, which RFC 5246 allows. It accepts nothing that the RFC refuses.

| Input | RFC 5246 | Alert |
| --- | --- | --- |
| A HelloRequest before the server's Finished, or any handshake record while the client waits for the server's ChangeCipherSpec. rustls refuses it too. | Section 7.4.1.1 | `unexpected_message` |
| An alert record while a handshake message is partly read | Section 6.2.1 | `unexpected_message` |
| An application data record, after the handshake, while a handshake message is partly read | Section 6.2.1 | `unexpected_message` |
| An alert record whose fragment isn't exactly 2 octets. rustls refuses it too. | Sections 6.2.1 and 7.2 | `decode_error` |
| More than 32 empty application data records in a row | Section 6.2.1 | `unexpected_message` |
| More than 64 handshake messages completed by one record | Section 6.2.1 | `unexpected_message` |
| A handshake message whose header declares a body over 65,535 octets, refused at the header | Section 7.4 | `unexpected_message` |
| A Certificate message with more than 17 certificates | Section 7.4.2 | `bad_certificate` |

### Where the client of both versions is stricter than the RFCs

`Client::with_tls12` also refuses these inputs. `Refused`, in the theorem `TlsClient.DualP.dual_held`, gives the condition of every refusal that the RFCs don't have: these, those of the table above, and the bounds that `Client::new` has too.

| Input | Alert or error |
| --- | --- |
| More than 66,580 octets from the server before its first handshake message is whole | `unexpected_message` |
| A HelloRetryRequest in a record that takes the handshake octets past 65,539 | `unexpected_message` |
| A `change_cipher_spec` or an empty handshake record before a TLS 1.2 ServerHello, which RFC 5246 sections 6.2.1 and 7.1 don't let a server send | `unexpected_message` |
| `ec_point_formats` or `extended_master_secret` in a TLS 1.3 message. The client offers both for TLS 1.2 only. | `unsupported_extension` |
| A TLS 1.3 ServerHello or a HelloRetryRequest that selects a TLS 1.2 suite | `illegal_parameter` |
| An answer that doesn't fit the output buffer, because the caller hasn't taken what was in it | `Error::BufferFull` |
| A HelloRetryRequest whose cookie makes the second ClientHello longer than 2^14 octets | `Error::Config` |
| Any input, when the provider returns an error | `Error::Provider` |

`fuzz/examples/probe12.rs` connects to each server named on its input with `Client::with_tls12` and the roots of `/etc/ssl/cert.pem`, and sends a JSON-RPC `eth_chainId`. It offers SecP384r1MLKEM1024, X25519MLKEM768, X25519 and P-384; `--p256` adds P-256, and `--floor` runs the first-party provider. `fuzz/probe12-hosts.txt` lists 19 public RPC servers that a scan found to speak TLS 1.2 only. A run on 2026-12-19, whose TLS 1.2 offer didn't hold P-384, connected to 18 of them with P-256 on either provider, and each answered with an HTTP status line: 16 over TLS 1.2 and 2 over TLS 1.3. `node.expanse.tech` was refused, because it doesn't send the extended master secret. Without P-256, 9 of the 18 were refused: 8 chose P-256 though the hello didn't offer it, which the client refuses with `illegal_parameter`, and 1 failed the handshake. A `Config` for such servers lists `NamedGroup::Secp256r1`. To run it:

```sh
cd libs/tls/fuzz && cargo run --release --example probe12 -- --p256 < probe12-hosts.txt
```

## Data-independent timing

On aarch64 CPUs with `FEAT_DIT`, `Client` and `LinkClient` set PSTATE.DIT, through `ecc_field::dit::Guard`, for each call that handles a secret: construction, `input`, `read`, `write`, `export`, `release_buffers` and `close`. Arm guarantees data-independent timing for the instructions it lists only while DIT is on, and the AEAD, hash and key-exchange code runs on secrets. Each guard restores the caller's mode before the call returns, so DIT never stays set in the caller's code or across an `await` of `tls-stream`. Calls that only read state, such as `output` and `status`, don't set it. The TLS 1.2 record and handshake functions, the two-version hello and the link hello assert that DIT is set where the CPU has it, which costs one register read per record. The extracted TLS 1.3 modules don't, so that the extraction stays unchanged. In the library only `Client` and `LinkClient` call them, but they are public, and a direct caller such as a fuzz target or a bench sets no guard. `tls-stream` holds one guard for each poll of a session, so the calls inside it don't write the bit again. The browser has no DIT, so the browser worker's TLS isn't covered.

## Specifications

Each module of `tls-client` names the parts of the specifications it implements. Section numbers without an RFC are RFC 9846's.

| Module | Specification |
|---|---|
| `codec` | Section 3, the presentation language. |
| `messages` | Sections 4 and 4.3 and appendix B.3; `server_name` from RFC 6066 section 3; ALPN's `protocol_name_list` from RFC 7301 section 3.1. |
| `checks` | The checks on the server's first flight in sections 4.2.3, 4.2.4, 4.3, 4.3.1, 4.3.8 and 4.3.11, with the alert each names; ALPN's from RFC 7301 section 3.2. |
| `group` | Key shares in sections 4.3.8, 4.3.8.2 and 7.4.2; the hybrid groups of RFC 10024 sections 4.1 to 4.3; ML-KEM's shared secret length from FIPS 203 section 8. |
| `record` | The record layer of sections 5.1 to 5.4. |
| `suite` | Appendix B.4; the AEADs of RFC 5116 sections 5.1 and 5.2 and RFC 8439 section 2.8. |
| `transcript` | Section 4.1. |
| `schedule` | Sections 7.1 to 7.3, 7.5 and 4.5.3, over HKDF (RFC 5869 sections 2.2 and 2.3). |
| `verify` | CertificateVerify, section 4.5.2, and ML-DSA in it, draft-ietf-tls-mldsa-06. |
| `handshake`, `machine` | Appendix A.1's client states, with section 6.2's `unexpected_message`. |
| `connection` | Sections 4.7.1, 4.7.3, 5.1 and 5.5, and appendix E.4's compatibility records. |
| `error` | Section 6 and appendix B.2. |
| `roots` | RFC 5280 section 6.1's name chaining. |
| `prf` | RFC 5246 section 5's PRF, section 6.3's key block and section 7.4.9's verify_data; RFC 7627 section 4's extended master secret. |
| `tls12` | RFC 5246 sections 6.2.3.3, 7.4 and 8.1, RFC 8422 section 5, RFC 7627, the suites of RFC 5289 and RFC 7905, and RFC 5746 section 3.4's empty `renegotiation_info`. |
| `versions` | RFC 8446 section 4.2.1's `supported_versions` with TLS 1.3 and TLS 1.2 in one ClientHello, and section 4.1.3's downgrade check; the TLS 1.2 offer of RFC 8422 sections 5.1.1 and 5.1.2, RFC 7627 and RFC 5746. |
| `link` | tor-spec's TLS handshake, and the `SIGNING_V_TLS_CERT` whose subject is the SHA-256 of the relay's TLS certificate; the ClientHello is Arti's, captured under `lean/vectors/arti`. |
| `tls-client-floor` | X25519 (RFC 7748), ML-KEM (FIPS 203), P-256 and P-384 ECDH (SP 800-56A), ECDSA (FIPS 186-5), Ed25519 (RFC 8032), RSA (RFC 8017) and ML-DSA (FIPS 204). |

Some choices follow from these texts:

- A CertificateRequest's extension block can be empty. RFC 9846 section 1.2 corrects RFC 8446's lower bound of 2 to 0, so an empty block reaches the handshake's `missing_extension` check.
- A hybrid group's share and shared secret put the ML-KEM part first for X25519MLKEM768, which RFC 10024 keeps "for historical reasons", and the ECDHE part first for SecP256r1MLKEM768 and SecP384r1MLKEM1024. The length of a hybrid share is the client's only check on its ML-KEM part (RFC 10024 section 4.2). An ECDHE part that fails section 4.3.8.2 or 7.4.2 is `illegal_parameter`, and any other decapsulation failure is `internal_error`.
- A Certificate entry's extensions "MUST correspond to ones from the ClientHello message" (section 4.5.1), so one of a type the hello didn't offer is `unsupported_extension`. `Client` offers none that section 4.5.1 allows there, and `LinkClient` offers `status_request`.
- CertificateVerify takes ECDSA only on its own curve, RSASSA-PSS only on an rsaEncryption key (the `rsa_pss_rsae` schemes), and each ML-DSA set only on its own key, and never RSASSA-PKCS1-v1_5. A scheme the client didn't offer, or one that doesn't fit the end entity's key, is `illegal_parameter`: section 4.5.2 sets no alert for it, and section 6's note does.

## Limits

The client refuses input past these bounds, each a named constant:

| Constant | Value | Refusal |
|---|---|---|
| `record::MAX_PLAINTEXT` | 2^14 octets of content per record | `record_overflow` |
| `record::MAX_CIPHERTEXT` | 2^14 + 256 octets of protected record | `record_overflow` |
| `record::MAX_SEQUENCE` | 2^64 - 1, the last record under one key | `Bound::Sequence` |
| `messages::MAX_HANDSHAKE_MESSAGE` | 65,535 octets of handshake message body | `Bound::HandshakeMessage` |
| `inbox::MAX_HELLO_INPUT` | 66,580 octets of records before the server's first handshake message is whole, for a client that offers both versions | `Bound::HandshakeMessage` |
| `messages::MAX_CERTIFICATES` | 17 certificates: the end entity and the 16 presented intermediates that `x509-verify` accepts | `Bound::Certificates` |
| `messages::MAX_EXTENSIONS` | 32 extensions in one message | `Bound::Extensions` |
| `MAX_CHANGE_CIPHER_SPEC` | 2 compatibility records, one after each `ClientHello` (appendix E.4) | `Bound::ChangeCipherSpec` |
| `MAX_EMPTY_RECORDS` | 32 empty records in a row, of any content type under TLS 1.3 and of application data under TLS 1.2, which make no progress and could otherwise keep the client busy without end | `Bound::EmptyRecords` |
| `MAX_POST_HANDSHAKE_PER_RECORD` | 64 handshake messages in one record | `Bound::PostHandshakeMessages` |
| `MAX_KEY_UPDATES` | 2^48 - 1 KeyUpdates the client sends (section 4.7.3) | `Bound::KeyUpdates`, when the write key is due for another |
| `schedule::MAX_HKDF_BLOCKS` | 255 HKDF-Expand blocks (RFC 5869 section 2.3) | an assertion: the schedule's lengths stay below it; the exporter's length comes from the caller and is refused instead |

A second HelloRetryRequest is `unexpected_message` (section 4.2.4). A close_notify from the server after the handshake closes only its side: `Client::peer_closed` reports it, and the client can still write. During the handshake it fails the connection with `Error::Peer`. The client writes at most one record of 2^14 octets per `write` call and sends a KeyUpdate after `KEY_UPDATE_AFTER`, 2^24 records under one key. It answers a KeyUpdate with `update_requested` while it has one of its `MAX_KEY_UPDATES` left, and ignores the request after that, as section 4.7.3 advises. A write that finds the key due for an update with none left fails with `Bound::KeyUpdates` and sends `internal_error`, closing the connection as section 5.5 requires. The client doesn't count the server's KeyUpdates: section 4.7.3 has a receiver not enforce the sender's limit.

## Tests

The tests compare the client with RFC 8448's traces, with traces that rustls generated, and with a rustls server. The known answers run on the first-party provider in the root workspace's test build, `cargo test -p tls-client --locked --test kat`:

- `crates/tls-client/tests/kat.rs` replays the five traces of RFC 8448, 187 steps in all: key pairs, HKDF-Extract and HKDF-Expand with each `HkdfLabel`, transcript hashes, traffic keys, and Finished and PSK binder values. The record layer must seal each record to the trace's octets and open it again.
- The same test replays the 15 traces under `lean/vectors/generated`, which rustls 0.23.46 wrote with a key log: SecP384r1MLKEM1024, X25519MLKEM768 and SecP256r1MLKEM768 with each cipher suite and with a HelloRetryRequest, and the three classical groups. The client's key shares, key schedule and record layer must reach rustls's secrets and record octets. The 9 resumed traces then resume with the pre-shared key derived from each base trace's NewSessionTicket.
- The refusal vectors under `lean/vectors/refusals` must draw the same alert from the client as from the Lean specification: 126 lines on decoding, record protection, key exchange, the exporter's lengths, ServerHello, HelloRetryRequest and EncryptedExtensions. The 303 lines about the server's side of the protocol and about decoding a NewSessionTicket, which the client ignores, don't apply to a client and are counted but skipped. So are the 9 lines on the client's limit of 2^48 - 1 KeyUpdates, which no test can reach: `TlsClient.Proofs.Post` and `TlsClient.Proofs.Public` prove the client's `post_handshake` and `refresh_write_key` equal to the specification's `postHandshake` and `updateClient` that these lines check, and `MAX_KEY_UPDATES` equal to its limit.

- `crates/tls-client/tests/link_hello.rs` builds the hello of `LinkClient` with each of the 8 seeds under `lean/vectors/arti/link-hello.txt` and compares it with Arti's hello for that seed. It does the same for the second ClientHello after a HelloRetryRequest for P-256, with 8 more seeds. Only the random, the session ID and the key share are blanked. It also hashes the extension order for all 65,536 seeds and compares the hash with rustls's, which the generator took by forcing rustls's random source to give each seed.
- `crates/tls-client/tests/tls12.rs` recomputes the 9 TLS 1.2 key schedules under `lean/vectors/tls12`, one for each TLS 1.2 ECDSA suite with each of X25519, P-256 and P-384. From the premaster secret and session hash it must reach rustls's master secret, its write keys and IVs, and the verify_data that each side's Finished carried.

The comparisons with third-party code live in the fuzz workspace, which has its own lock, so rustls and aws-lc-rs stay out of the root workspace's test build. The handshake tests run once on each provider. `cargo test --manifest-path libs/tls/fuzz/Cargo.toml --locked` runs them:

- `fuzz/tests/kat.rs` runs the same known answers on the aws-lc-rs provider.
- `fuzz/tests/link.rs` connects `LinkClient` to a rustls 0.23.46 server that offers only the version under test. Over TLS 1.2, it connects 81 times: each suite with each group and each signature scheme. The schemes are ECDSA on P-256 and P-384, Ed25519, and RSASSA-PKCS1-v1_5 and RSASSA-PSS with SHA-256, SHA-384 and SHA-512. Over TLS 1.3 it connects 54 times, with a HelloRetryRequest for P-256 and P-384. Each echoes 20,000 octets and checks the end entity's hash. A server that staples an OCSP response connects too, over either version. Over TLS 1.3, a server that signs CertificateVerify with ML-DSA, which the link hello doesn't offer, is refused with `illegal_parameter`. The client must refuse, each with its alert, a server without the extended master secret, a suite it didn't offer, a bad ServerKeyExchange or CertificateVerify signature, and a server Finished re-sealed with one bit flipped. It must answer a HelloRequest with `no_renegotiation`, in a record whose explicit nonce is the one rustls would send: the key block's 8 octets after the IVs, XORed with the sequence number.
- `fuzz/tests/interop.rs` runs handshakes in process against a rustls 0.23.46 server. With one key share, each of the six groups connects with and without a HelloRetryRequest, and again with the cached choice, which saves the retry. With the default key shares, a server that takes SecP384r1MLKEM1024, X25519MLKEM768 or X25519 connects without one. Each cipher suite echoes 40,000 octets on the four default groups. A chain connects for each of the seven key kinds: Ed25519, ECDSA P-256 and P-384, RSA-PSS, and ML-DSA-44, -65 and -87. A Merkle Tree Certificate with an ECDSA P-256 or ML-DSA-44 key connects when the client trusts the hash of its subtree and is refused with `bad_certificate` when it doesn't. Key updates run in both directions, and the client refuses an untrusted root with `unknown_ca` and a wrong name with `bad_certificate`. `Client::with_tls12` connects over TLS 1.2 with each suite on X25519, P-256 and P-384, under ECDSA P-256 and P-384, Ed25519 and RSA certificates. Given a server that also speaks TLS 1.3, it takes TLS 1.3, with and without a HelloRetryRequest. Over TLS 1.2 it refuses an untrusted root with `unknown_ca` and a wrong name with `bad_certificate`. The hellos of `Client::new` and `Client::with_tls12` list the ML-DSA signature schemes after every classical one, as rustls does, so a server holding both kinds of certificate picks a classical one.

## Proofs

The Lean package `crates/tls-client/lean` extracts the client, its trust store and its cache of groups with Charon and Aeneas, and proves them against the specifications `Tls.Spec` and `X509.Spec`. These theorems take laws for the provider's primitives. The package `crates/tls-client-floor/lean` extracts the first-party provider, proves those laws from the proofs of each primitive library, and states the result for the two crates together. The extracted code keeps to the shapes Charon and Aeneas translate. Loops carry their error out instead of returning from inside, and take their element as a type parameter instead of looping over a slice of borrows. Messages keep offsets instead of borrows read out of a borrowed array. Each `Connection` call takes the `Env` it reads instead of holding it, because Aeneas can't extract a mutable borrow of a value that holds borrows of borrows. Closures, iterator adapters and `Drain` stay out. The TLS 1.2 modules, `prf`, `inbox` and `versions::dual` keep to the same shapes so that they extract too. `Offer12` names its signature schemes with the `Schemes` enum instead of a `&'static` slice, because Aeneas can't read a field through a shared borrow of a value that holds a borrow. `Client::input` is bounded by `PrfProvider`, so `Dual::input` calls `Core::step` directly: Aeneas translates no function pointer, which a `Provider` bound would need to reach the TLS 1.2 states. `Core::step` stays out of line, as the pointer kept it, because inlined it adds instructions to every call of a client from `Client::new`. `link::hello` writes its extensions through `Extensions`, a trait the hello implements. The loop takes the hello by value, because Aeneas can't join a loop over a shared borrow of a value that holds borrows. It sorts the extensions by insertion over precomputed keys, which gives the order `sort_unstable_by_key` gave, because `order_hash` is a bijection and no two keys are equal. `link::verify` can't be extracted: `LinkVerifier` records the leaf's digest in a `Cell` through a shared borrow, which a pure model can't carry. The checks it makes on the leaf are in `link::leaf`, which is extracted. Each package's `check.sh` checks its proofs. The theorems use Lean's three standard axioms only.

The main theorem is `TlsClientFloor.shipped`. It's stated over `client::Client`, the TLS 1.3 client that a `Client` from `Client::new` holds and passes each call to. `TlsClientFloor.shipped_public` states the same of the public `Client` itself. The extraction includes `versions`, and `held_used` shows that every public client that `Client::new` and the calls below return holds such an inner client, which the same calls return. Aeneas can't translate a shared borrow into an enum variant whose payload holds a lifetime, so `versions::Mode` is generic over its two clients and the `&self` methods go through the private `View` trait, where the payload is a type parameter. `ecc_field::dit::Guard` stays opaque: the theorems over the public `Client` take only that `Guard::set` returns (`DitReturns`). The theorem covers every such inner client that `new` and then any calls to `input`, `write`, `read` and `consume_output` return. When such a client reports that it's connected:

- RFC 9846's client, given the same octets from the server, is connected too. Both use the same traffic secrets.
- The server signed the transcript with the key of its certificate, and its Finished authenticates the whole handshake.
- RFC 5280's path validation accepts the server's chain under the trust anchors of the `RootStore` for the server's name, or the second trust store accepts it.

Until then, `read` returns no application data.

Every package calls `Client::with_tls12`. `TlsClientFloor.shipped_dual` states the same for the client it returns, after any calls to `input`, `write`, `read`, `consume_output` and `release_buffers`, those that failed included. When such a client reports that it's connected:

- The first octets it queued are the record of one ClientHello that offers both versions. `TlsClientFloor.shipped_dual_sent` proves that it carries the server's DNS name and the suites, groups and ALPN list of the `Config`.
- The octets it has taken lead the specification of the two-version client, `Tls.Spec.Dual`, to a connected session. The server's first ServerHello picks the version there, as RFC 8446 section 4.2.1 says.
- Over TLS 1.3, the session is authenticated as above. Over TLS 1.2, `Tls.Spec.Tls12.Authentic12` holds: the server's key signed its ServerKeyExchange over both randoms, and its Finished authenticates the handshake (RFC 5246 sections 7.4.2, 7.4.3 and 7.4.9).
- Path validation or the second trust store accepts the server's chain for its name, over either version.

A client that isn't connected and hasn't failed has given the caller no application data. `TlsClient.DualP.dual_held` adds why a client failed: the specification refuses the octets, or one of the cases under [The TLS 1.2 fallback](#the-tls-12-fallback) holds. `TlsClient.DualP.dual_facts` and `dual_accessors` say that `is_connected`, `version`, `suite_code`, `alpn_protocol`, `peer_closed` and the data that waits for `read` agree with the specification's state. `TlsClient.DualP.dual_write` says that a write queues the specification's record under the client's keys, at their next sequence number.

`TlsClientFloor.shipped_link` states this for `LinkClient`, after any calls to `input`, `write`, `read` and `consume_output`. The specification is again `Tls.Spec.Dual`, at the ClientHello of the link. A Tor link authenticates the relay through its CERTS cell after the handshake, so the theorem asks of the TLS handshake that the server signed with the key of the certificate it presented first, and nothing about the chain or a name. It's stated for `linkAuthenticator`, which returns what `link::leaf::leaf_key` returns. `LinkVerifier::authenticate` returns the same and also stores the leaf's digest in its `Cell`. That store is the one step of the link client's authentication outside the proofs. `leaf_key_spec` proves that the digest is SHA-256 of the first certificate. The theorem also proves that the first ClientHello carries the server name the caller gave and the X25519 share the client generated. `TlsClient.LinkP.link_held` adds why a link client failed.

The theorems over `Client` assume four things, and `shipped_link` only the first:

- `EntropyLaw`: the entropy source returns and fills its buffer, and each ML-KEM seed it gives lets FIPS 203's SampleNTT finish within 280 iterations, where `ml-kem` stops. A uniform seed fails the second part with probability below 2^-256.5: its 25 SampleNTT runs, for the ML-KEM-768 and ML-KEM-1024 matrices, each fail with probability 2^-261.2 (`libs/xwing-mlkem/README.md`).
- `RootsRep`: the `RootStore` value stands for the listed anchors, each with the constraints `MOZILLA_APPLIED` gives its root. `TlsClient.TrustP.roots_built` proves it for a value built from certificates.
- The store's prepared and added roots together fit in one vector. A store that holds only one of the two meets this by its type.
- `TrustLaw` for the second trust store of an `Either`. `RootStore` meets it.

The theorems over the public `Client` and `LinkClient` also assume that `Guard::set` returns, and `shipped_dual` and `shipped_link` that `ecc_field::dit::holds` returns true (`DitHolds`): the CPU runs with DIT on, or has no such mode. The TLS 1.2 functions assert it.

These modules hold the proofs for each part of the client:

| Module | What it proves |
| --- | --- |
| `TlsClient.Proofs.Schedule` | The key schedule, the traffic keys, the Finished key and the exporter are section 7's. |
| `TlsClient.Proofs.Record`, `Protect` | The record layer follows sections 5.1 to 5.4, and each refusal sends the specification's alert. |
| `TlsClient.Proofs.Codec`, `Messages`, `Encode` | Each message decodes and encodes as section 4 says, with the same refusals. |
| `TlsClient.Proofs.Machine`, `Handle` | Each handshake message moves the client as appendix A.1 says. |
| `TlsClient.Proofs.Authentic` | Every state the specification's client reaches has made the checks of the states before it. |
| `TlsClient.Proofs.DualHeld`, `DualMeaning`, `DualFacts`, `DualAccessors` | The client of both versions follows its specification through any calls, and each refusal has a cause. |
| `TlsClient.Proofs.LinkHeld`, `LinkMeaning`, `LinkHello` | The link client's ClientHello is the specification's, with its extensions in the order its seed gives. The client follows the specification through any calls, and each refusal has a cause. |
| `TlsClient.Proofs.LinkLeaf` | The link client's check of the first certificate, and its digest. |
| `TlsClient.Proofs.Authentic12` | The TLS 1.2 specification's client is connected only after a checked ServerKeyExchange and server Finished. |
| `TlsClient.Proofs.Own` | The causes of the client's refusals that the RFC doesn't have. |
| `TlsClient.Proofs.Construct`, `HelloSize`, `LinkConstruct` | A valid configuration gives a client unless the provider fails, and its ClientHello fits in one record. An invalid one is refused for a condition that the caller can check. |
| `TlsClient.Proofs.Trust`, `Authentication` | `Roots` and `Either` answer as path validation does, and CertificateVerify is checked with the key of the validated chain. |
| `TlsClient.Proofs.Cache` | A lookup returns the last group stored for the server's name, until that entry's slot goes to another server. |

## Differential fuzzing

The fuzz target in `fuzz/` builds a server flight from RFC 9846 for each input, applies one of 57 changes to it or leaves it unchanged, and gives the same flight to `tls-client` and to the rustls 0.23.46 client. Both clients must connect with the same group, cipher suite and protocol, or refuse at the same stage; the server decrypts each client's alert with the keys it derived. The changes cover the ServerHello, HelloRetryRequest, EncryptedExtensions, the certificate chain and its validity at the client's time, CertificateVerify, Finished, record framing, the compatibility `change_cipher_spec` up to and past `MAX_CHANGE_CIPHER_SPEC`, alerts, data after close_notify, and the post-handshake NewSessionTicket and KeyUpdate. For the changes RFC 9846 gives one answer to, `tls-client` must also give that answer whatever rustls does: a ServerHello whose `legacy_version` is 0x0301 connects, or fails on the transcript if the server hashed 0x0303; an expired or not yet valid certificate is `certificate_expired`; a HelloRetryRequest that shares its record with another message is `unexpected_message`, with no second ClientHello; a `user_canceled` warning is ignored and a following close_notify closes the server's side; data and octets after a close_notify are dropped; and one `change_cipher_spec` past `MAX_CHANGE_CIPHER_SPEC` is `unexpected_message`. On every changed CertificateVerify signature, a client whose verifier accepts every signature must connect where rustls refuses, which shows the target catches a client that skips the check.

Seven classes of disagreement are expected, each from the RFC or from a limit of rustls:

| Class | tls-client | rustls | Why |
|---|---|---|---|
| `AlertChoice` | refuses | refuses at the same stage, with another alert | Each client reports the first check its order of checks fails, and RFC 9846 fixes the alert for some checks only. |
| `SessionIdEcho` | `illegal_parameter` | connects | Section 4.2.3: a client that receives a `legacy_session_id_echo` that differs from its session ID "MUST abort the handshake". rustls checks the echo in a HelloRetryRequest only. |
| `OuterType` | `unexpected_message` | connects | Section 5.2 sets a protected record's outer type to application data. rustls builds the additional data with type 23 whatever the record says, so a protected record marked as handshake opens. |
| `EmptyHandshake` | `unexpected_message` | connects | Section 5.1 forbids zero-length handshake fragments; rustls drops them. |
| `FragmentBuffer` | connects | refuses | A flight in records of a few octets: rustls holds a message's records until the message is whole and refuses with "message buffer full" once they pass its buffer. `tls-client` opens each record as it arrives. |
| `IgnoredTicket` | connects | `decode_error` | A NewSessionTicket with an empty ticket. Section 4.7.1: a client that doesn't support resumption "MUST silently ignore" a NewSessionTicket, so `tls-client` drops it unread. rustls resumes, so it decodes the ticket. |
| `LegacyVersion` | connects | `protocol_version` | A ServerHello with `legacy_version` 0x0301 and `supported_versions` 0x0304. Section 4.3.1: a client that receives `supported_versions` "MUST ignore the ServerHello.legacy_version value". rustls reads `supported_versions` only when `legacy_version` is 0x0303. |

Every call on `tls-client` is also checked as a step, from what the caller sees before it, what it returns, and what the caller sees after it:

- At any time, the client holds no application data during the handshake. It reports an error only when it failed, and a group and a suite only while it's connected.
- A step connects the client only through `input`, adds to the output without changing what is queued, and leaves a closed or failed client as it was.
- Eventually, the flight of an unchanged server connects the client, and application data crosses both ways.
- Finally, a closed client takes no input and sends nothing.

Each step that passes is checked again with each of six planted faults that applies to it, such as a suite without a connection or lost output. The check must refuse every one.

The replay runs the checked-in corpus and then 2,000 inputs from a seed, twice. Every change must be made, every class and every change of status reached, every fault planted and the canary fired. Its digest covers each client's decision, whether it connects and where it stops, so a change to either client fails the replay. Alerts are left out of the digest because the fixtures' keys and every signature are fresh in each process. An ECDSA signature's length varies, so a change at a fixed offset can land in another field and fail another check first. To replay the committed seeds and two generated ones against their digests, then run the `provider` target's check on 50,000 inputs from each of two seeds, run:

```sh
cargo run --release --locked --manifest-path libs/tls/fuzz/Cargo.toml --example replay -- --seed 1 --digest 191dd6cda551b392
cargo run --release --locked --manifest-path libs/tls/fuzz/Cargo.toml --example replay -- --seed 2 --digest 8171fdec8d427036
cargo run --release --locked --manifest-path libs/tls/fuzz/Cargo.toml --example provider -- --seed 1 --inputs 50000
cargo run --release --locked --manifest-path libs/tls/fuzz/Cargo.toml --example provider -- --seed 2 --inputs 50000
```

Each input also runs `tls-client` on the first-party provider, and its verdict must equal the one on aws-lc-rs. The client's code is the same on both, so a difference is a primitive that refuses or accepts what the other doesn't.

A second target, `provider`, compares the two providers primitive by primitive. Each input picks one operation and its operands:

- The transcript hash and HMAC.
- An AEAD seal, then an open of the ciphertext with one bit changed or none.
- ECDH from given private keys, against a valid or changed peer share.
- ML-KEM decapsulation of a valid or changed ciphertext.
- Verification of a valid or changed signature under 12 of the 14 schemes in `x509-verify`. ECDSA with the other curve's hash is left out because aws-lc-rs can't sign it.

Both results must be equal, and an unchanged signature or ciphertext must verify or open. The replay runs 50,000 inputs from each of two seeds. aws-lc-rs takes a P-256 or P-384 share in SEC 1's hybrid form, whose first octet is 0x06 or 0x07, but RFC 9846 section 4.3.8.2 allows the uncompressed form only, so `tls-client-aws-lc` refuses any other form before it calls aws-lc-rs.

### The link client target

A third target, `link12`, runs `LinkClient` on both providers beside the rustls 0.23.46 client that `link_bench` sets up as Arti does. Each client talks to a rustls server of its own. The input picks the server's versions (TLS 1.2, TLS 1.3 or both), its suite, group and signature scheme, and whether it staples an OCSP response. It also picks one change, which every client's copy of the same server flight gets:

- A handshake message flipped, dropped, repeated, truncated, extended or swapped with the next.
- The ServerHello's suite, `legacy_version`, or one extension removed or added.
- The ServerKeyExchange's curve, signature scheme or signature.
- A run of empty handshake records before or between the flight's records: 1 to 3 of them, or one more than `MAX_EMPTY_RECORDS`.
- A HelloRetryRequest whose `key_share` is replaced by a cookie, with up to two empty records before it. A cookie can be large enough that the second ClientHello nearly fills a record. With a large cookie, the `client12` target's `Client` offers three more ALPN protocols, which the server doesn't select, and takes its first ClientHello from `output` only after it reads the server's first flight.
- A record inserted, dropped or repeated, the first record's version, or the flight cut short. An inserted HelloRequest goes between two handshake messages of the flight, or in a record of its own after the handshake, so it never splits a message whose octets differ between the copies.

The input also picks how the flight's plaintext messages are split into records: all in one, one per message, or fragments of 1 to 64 octets. A change lands at the same message and offset in every copy. Each server signs afresh and an ECDSA signature's length varies, so the target runs an input again, up to `MAX_ATTEMPTS` times, until every copy of the changed flight has the same message lengths.

A second ClientHello must repeat the first but for the extensions RFC 8446 section 4.1.2 lets it change: `key_share`, `early_data`, `pre_shared_key`, `cookie` and `padding`. Each client must connect with the same version, suite, group and end-entity hash, and echo data both ways. Otherwise it must stop in the same round as the others, and in the same way. It's refused with the same alert sent or received, stalled, or rejected by the server because the change reached the transcript. The server reads each client's protected alert, and the alert that the typed error of `LinkClient` names must be the one it sent. On a flipped ServerKeyExchange signature that rustls refuses, a `LinkClient` whose provider accepts every signature must diverge from rustls, which shows the target catches a client that skips the check.

Twelve classes of disagreement are expected:

| Class | `LinkClient` | rustls | Why |
|---|---|---|---|
| `AlertChoice` | refuses | refuses in the same round, with another alert or none | Each client reports the first check its order of checks fails. rustls also sends no alert for some faults, such as a record between the fragments of a handshake message. |
| `CcsBeforeHello` | drops the record | `unexpected_message` | A `change_cipher_spec` record before the ServerHello. RFC 8446 section 5 drops one that arrives after the ClientHello and before the peer's Finished, and the hello reader runs before the version is known. |
| `CloseNotifyMidHandshake` | stops | connects | A `close_notify` warning during the handshake. RFC 8446 section 6.1 ignores any data after it; rustls reads on. |
| `InterleavedUserCanceled` | `unexpected_message` | connects | A `user_canceled` warning between the fragments of a handshake message, which RFC 8446 section 5.1 forbids. rustls ignores warnings. |
| `EmptyHandshake` | connects, or sends its second ClientHello | `decode_error` | A zero-length plaintext handshake record. RFC 8446 section 5.1 forbids sending one and sets no alert for receiving one. `LinkClient` drops up to `MAX_EMPTY_RECORDS` of them, as `Client` does, and rustls refuses one. After a HelloRetryRequest whose cookie the server never sent, the server refuses the second ClientHello. |
| `RetrySuite` | `illegal_parameter` at the HelloRetryRequest | `illegal_parameter` at the next ServerHello | A HelloRetryRequest with a TLS 1.2 suite. RFC 8446 section 4.1.4 checks the HelloRetryRequest's suite on receipt; rustls checks it against the ServerHello. |
| `LeafDecode` | `bad_certificate` | sends its Finished | An end entity that `x509-verify` can't decode, such as a validity time in the wrong format. rustls decodes only what it needs for the key, and the server then refuses the client's Finished. |
| `PlaintextRecordVersion` | connects | `decode_error` | A plaintext record whose version isn't 0x0303. RFC 8446 section 5.1 ignores `legacy_record_version`. rustls refuses a major version other than 3, and parses a message by the version of its first record. |
| `CiphertextVersion` | `bad_record_mac` | connects | A TLS 1.3 protected record with version 0x0301, 0x0302, 0x0304 or 0x0300. RFC 8446 section 5.2 puts the received `legacy_record_version` in the additional data; rustls builds it with 0x0303. |
| `CcsDropped` | `unexpected_message` | stalls | The relay's TLS 1.2 `ChangeCipherSpec` dropped. rustls reads the sealed Finished as a plaintext message header and waits when the length it reads is short enough. |
| `BigCookie` | refuses, with no alert | the server refuses the second ClientHello | A cookie that leaves the second ClientHello no room: past one record, or past the output buffer while the first ClientHello is still in it. The client sends a ClientHello in one record, so it refuses one past a record with `Error::Config`, and one past the buffer with `Error::BufferFull`. rustls sends it in several records, and the server refuses a cookie it never sent. |
| `ServerHelloExtension` | `unsupported_extension` | sends its Finished | A TLS 1.2 ServerHello with an extension the hello offered but a TLS 1.2 server doesn't send, such as `signature_algorithms`, which RFC 5246 section 7.4.1.4.1 forbids there, or one the client's TLS 1.2 offer left out, such as `status_request` for `Client`. The client accepts only the extensions its TLS 1.2 offer asks for. rustls accepts any type the hello offered, and the server then refuses the client's Finished. |

To replay the corpus and 2,000 inputs from a seed, run:

```sh
cd libs/tls/fuzz && cargo run --release --example replay_link12
```

The replay runs twice, and the runs must agree on how many inputs connect and on the canary. No input may keep flights of different lengths through every attempt. Every change must apply, and the canary must fire on every arming. Every class must be reached but `CcsDropped`, which depends on the ciphertext. `--survey` lists each disagreement with the input that shows it, and `--input HEX` runs one input.

### The TLS 1.2 fallback target

A fourth target, `client12`, runs the same inputs through a `Client` from `Client::with_tls12` on both providers, with `Roots` holding a generated root. The server sends the end entity and an intermediate under that root, and selects `http/1.1` from the client's ALPN offer. It staples no OCSP response, because `Client` doesn't offer `status_request` and rustls does, so a stapled flight would differ in length between the clients. The rustls client checks the chain with `WebPkiServerVerifier` under the same root at the same time, and requires the extended master secret. It offers what `Client` offers: every TLS 1.3 and TLS 1.2 suite, X25519, P-256 and P-384, and `h2` and `http/1.1`. Each client must also select the same ALPN protocol. A second canary runs every input on which the unchanged server connects with a `Client` that trusts another root, which must be refused with `unknown_ca`. `LeafDecode` doesn't apply, because the end entity under a root is always one `x509-verify` decodes. To replay its corpus, `fuzz/corpus/client12`, run:

```sh
cd libs/tls/fuzz && cargo run --release --example replay_link12 -- --target web
```

## Benchmarks

The bench in `bench/` measures `tls-client` on each provider and the rustls 0.23.46 client on aws-lc-rs 1.19.0 (`rustls`) and on ring 0.17.14 (`rustls-ring`, the provider anon-rpc 0.4.0-beta.3 shipped), against the same in-process rustls server with an ECDSA P-256 chain. A handshake case counts one full handshake on both sides, so the server's work is in every row. A record case sends or receives one 16 KiB record on an open connection, and a receive case includes the server's one allocation for the record it writes. The table gives the least of three repetitions on an Apple M5 Max, with `measure --reps 3`:

| client | op | instructions/op | cycles/op | heap allocations/op | heap bytes/op | peak footprint bytes |
|---|---|---:|---:|---:|---:|---:|
| tls-client, aws-lc-rs | handshake-secp384r1mlkem1024 | 6,400,290 | 1,770,544 | 98 | 43,300 | 2,523,544 |
| tls-client, first-party | handshake-secp384r1mlkem1024 | 11,355,840 | 3,426,762 | 94 | 53,905 | 2,556,312 |
| rustls | handshake-secp384r1mlkem1024 | 6,412,115 | 1,824,300 | 170 | 67,675 | 2,769,304 |
| tls-client, aws-lc-rs | handshake-x25519mlkem768 | 3,239,325 | 764,056 | 101 | 36,839 | 2,539,928 |
| tls-client, first-party | handshake-x25519mlkem768 | 5,420,996 | 1,320,653 | 97 | 43,287 | 2,589,080 |
| rustls | handshake-x25519mlkem768 | 3,236,044 | 791,242 | 177 | 59,636 | 2,720,152 |
| tls-client, aws-lc-rs | handshake-secp384r1 | 5,881,441 | 1,632,380 | 93 | 21,228 | 2,539,928 |
| tls-client, first-party | handshake-secp384r1 | 10,849,536 | 2,929,108 | 91 | 21,083 | 2,539,928 |
| rustls | handshake-secp384r1 | 5,861,790 | 1,418,520 | 158 | 32,989 | 2,687,384 |
| tls-client, aws-lc-rs | handshake-x25519 | 2,854,953 | 644,287 | 92 | 20,130 | 2,441,624 |
| tls-client, first-party | handshake-x25519 | 5,050,338 | 1,195,959 | 90 | 20,073 | 2,441,624 |
| rustls | handshake-x25519 | 2,837,325 | 682,226 | 157 | 31,747 | 2,572,696 |
| tls-client, aws-lc-rs | send-aes128gcm | 40,664 | 7,088 | 0 | 0 | 1,933,720 |
| tls-client, first-party | send-aes128gcm | 51,403 | 10,308 | 0 | 0 | 1,982,872 |
| rustls | send-aes128gcm | 40,250 | 6,613 | 0 | 16,405 | 1,950,104 |
| tls-client, aws-lc-rs | send-chacha20poly1305 | 119,766 | 33,445 | 0 | 0 | 1,917,336 |
| tls-client, first-party | send-chacha20poly1305 | 157,823 | 62,514 | 0 | 0 | 1,966,488 |
| rustls | send-chacha20poly1305 | 119,536 | 33,059 | 1 | 16,406 | 1,982,872 |
| tls-client, aws-lc-rs | recv-aes128gcm | 83,010 | 15,116 | 1 | 16,406 | 1,999,256 |
| tls-client, first-party | recv-aes128gcm | 94,166 | 18,242 | 1 | 16,406 | 1,999,256 |
| rustls | recv-aes128gcm | 102,597 | 22,288 | 5 | 94,229 | 2,097,560 |
| tls-client, aws-lc-rs | recv-chacha20poly1305 | 241,073 | 68,867 | 1 | 16,406 | 1,999,256 |
| tls-client, first-party | recv-chacha20poly1305 | 279,813 | 97,599 | 1 | 16,406 | 2,015,640 |
| rustls | recv-chacha20poly1305 | 260,974 | 74,983 | 6 | 94,229 | 2,097,560 |

On aws-lc-rs, a handshake costs within 0.8% of rustls's instructions, with fewer allocations and fewer heap bytes, and the record path allocates nothing after the connection opens. On the first-party provider, a handshake takes 1.6 to 1.8 times rustls's instructions, server included. Sending a record takes 1.3 times, and receiving an AES-GCM record 8% fewer. The difference is in the primitives: the client's code is the same on both providers. The machine was under a load average of 44 to 68 during the run, so the cycle counts carry that noise; the instruction and heap counts don't depend on load.

The `rustls-ring` client offers only X25519, P-256 and P-384, the groups ring has. This table compares it with the first-party provider, from `measure --reps 5` on 2026-12-22 at a load average of 8 to 70:

| op | first-party instructions | first-party cycles | `rustls-ring` instructions | `rustls-ring` cycles |
|---|---:|---:|---:|---:|
| handshake-secp384r1 | 8,503,907 | 2,078,348 | 12,667,660 | 2,469,788 |
| handshake-secp256r1 | 3,997,179 | 939,662 | 3,263,989 | 759,207 |
| handshake-x25519 | 2,730,117 | 702,006 | 2,913,197 | 689,727 |
| send-aes128gcm | 46,344 | 6,705 | 50,736 | 8,486 |
| send-chacha20poly1305 | 143,192 | 57,626 | 119,327 | 32,497 |

To build and run the bench, run:

```sh
cd libs/tls/bench && cargo build --release && ./target/release/measure --reps 3
```

### The Tor link client

`fuzz/examples/link_bench.rs` measures `LinkClient` against the rustls 0.23.46 client that Arti runs, both on aws-lc-rs 1.19.0, and `LinkClient` on the first-party provider. `rustls-ring` runs the same rustls client on ring 0.17.14, as Arti 0.49 in anon-rpc 0.4.0-beta.3 did, for the hello, both handshakes and the TLS 1.2 records. The rustls client offers what the link hello offers: the three TLS 1.3 suites, the six TLS 1.2 ECDHE suites with AES-GCM or ChaCha20-Poly1305, and X25519, P-256 and P-384. Like Arti's, it accepts any certificate and checks the handshake signature. It also hashes the end entity with SHA-256, as Arti does after the handshake and `LinkVerifier` does during it. Resumption is off for both clients. The server is an in-process rustls server with an ECDSA P-256 certificate, X25519, and AES-128-GCM unless the row names ChaCha20-Poly1305. The ops are these:

- `hello` builds the client and its first ClientHello, with the X25519 key share.
- `prf` derives a TLS 1.2 handshake's secrets: the extended master secret, the key block and both verify_data.
- `handshake-13` and `handshake-12` run one full handshake on both sides, so the server's work is in every row. The `Client` rows run the TLS 1.3 `Client` of `tls-client` with the same offer and verifier, for comparison.
- `send-12` and `recv-12` move one 16 KiB record over an open TLS 1.2 connection. A receive row includes the server's sealing.
- `web-handshake-12` and `web-handshake-13` run one full handshake of `Client::with_tls12` with a server that speaks only that version. The server sends the end entity and an intermediate. The client holds the root in `Roots` and offers every suite, X25519, P-256 and P-384, with an X25519 share. The rustls client offers the same, checks the chain with `WebPkiServerVerifier` under the same root, and doesn't hash the end entity. `web-handshake-13-new` runs `Client::new` with the same `Config` and server, for comparison.

The table gives the least of seven repetitions, on 2026-12-19 on an Apple M5 Max with 18 cores, under a load average of 6 to 11. The instruction and heap counts don't depend on load; the wall time and cycles do. Peak heap is the most live heap during the run, setup excluded:

| client | op | wall ns/op | instructions/op | cycles/op | heap allocations/op | heap bytes/op | peak heap bytes |
|---|---|---:|---:|---:|---:|---:|---:|
| `Client`, aws-lc-rs | client-13 | 98,573 | 1,738,434 | 430,154 | 89 | 14,801 | 45,086 |
| `Client`, first-party | client-13 | 136,794 | 2,483,572 | 585,530 | 87 | 14,728 | 45,083 |
| `LinkClient`, aws-lc-rs | hello | 8,549 | 116,252 | 36,380 | 3 | 1,017 | 37,873 |
| `LinkClient`, first-party | hello | 9,573 | 157,635 | 41,198 | 3 | 1,017 | 37,873 |
| rustls | hello | 13,620 | 166,329 | 58,139 | 26 | 4,191 | 39,235 |
| `LinkClient`, aws-lc-rs | prf | 1,726 | 30,026 | 7,367 | 8 | 288 | 1,088 |
| `LinkClient`, first-party | prf | 1,179 | 12,223 | 5,046 | 0 | 0 | 1,088 |
| rustls | prf | 1,722 | 29,934 | 7,377 | 8 | 288 | 1,088 |
| `LinkClient`, aws-lc-rs | handshake-13 | 95,639 | 1,732,823 | 412,868 | 94 | 15,712 | 45,698 |
| `LinkClient`, first-party | handshake-13 | 135,568 | 2,475,230 | 579,800 | 92 | 15,648 | 45,698 |
| rustls | handshake-13 | 100,704 | 1,758,841 | 430,663 | 156 | 27,780 | 50,163 |
| `LinkClient`, aws-lc-rs | handshake-12 | 96,323 | 1,713,625 | 413,207 | 110 | 17,938 | 115,519 |
| `LinkClient`, first-party | handshake-12 | 140,552 | 2,556,424 | 602,040 | 100 | 17,578 | 115,455 |
| rustls | handshake-12 | 101,765 | 1,766,262 | 437,023 | 169 | 28,268 | 119,253 |
| `LinkClient`, aws-lc-rs | send-12-aes128gcm | 1,499 | 39,309 | 6,521 | 0 | 0 | 92,617 |
| `LinkClient`, first-party | send-12-aes128gcm | 1,479 | 49,252 | 6,324 | 0 | 0 | 92,617 |
| rustls | send-12-aes128gcm | 1,547 | 40,359 | 6,594 | 1 | 16,412 | 96,933 |
| `LinkClient`, aws-lc-rs | recv-12-aes128gcm | 3,349 | 85,753 | 14,305 | 1 | 16,413 | 108,672 |
| `LinkClient`, first-party | recv-12-aes128gcm | 3,274 | 94,937 | 14,053 | 1 | 16,413 | 108,670 |
| rustls | recv-12-aes128gcm | 4,343 | 102,766 | 18,877 | 6 | 94,236 | 125,701 |
| `LinkClient`, aws-lc-rs | send-12-chacha20poly1305 | 7,516 | 118,902 | 32,806 | 0 | 0 | 92,599 |
| `LinkClient`, first-party | send-12-chacha20poly1305 | 13,189 | 141,954 | 56,495 | 0 | 0 | 92,599 |
| rustls | send-12-chacha20poly1305 | 7,513 | 119,643 | 32,199 | 1 | 16,405 | 96,909 |
| `LinkClient`, aws-lc-rs | recv-12-chacha20poly1305 | 15,802 | 244,019 | 67,390 | 1 | 16,405 | 108,647 |
| `LinkClient`, first-party | recv-12-chacha20poly1305 | 21,126 | 267,838 | 90,384 | 1 | 16,405 | 108,648 |
| rustls | recv-12-chacha20poly1305 | 16,492 | 260,760 | 70,368 | 5 | 94,228 | 125,677 |
| `Client::with_tls12`, aws-lc-rs | web-handshake-12 | 150,543 | 2,875,705 | 653,607 | 113 | 20,648 | 117,476 |
| `Client::with_tls12`, first-party | web-handshake-12 | 274,573 | 5,143,326 | 1,190,513 | 103 | 20,287 | 117,476 |
| rustls | web-handshake-12 | 184,251 | 2,854,280 | 762,741 | 172 | 30,036 | 119,368 |
| `Client::with_tls12`, aws-lc-rs | web-handshake-13 | 156,168 | 2,894,812 | 672,794 | 98 | 19,695 | 46,363 |
| `Client::with_tls12`, first-party | web-handshake-13 | 274,939 | 5,061,827 | 1,177,411 | 96 | 19,631 | 46,363 |
| rustls | web-handshake-13 | 154,117 | 2,847,378 | 656,231 | 159 | 30,815 | 50,163 |
| `Client::new`, aws-lc-rs | web-handshake-13-new | 151,437 | 2,886,696 | 647,761 | 92 | 19,252 | 46,230 |
| `Client::new`, first-party | web-handshake-13-new | 255,566 | 5,056,611 | 1,167,611 | 90 | 19,188 | 46,230 |

On aws-lc-rs, `LinkClient` takes fewer instructions and fewer cycles than rustls for the hello, both handshakes and receiving records. Its PRF and sending take the same instructions as rustls's, within 1%, because both spend them in aws-lc. Each handshake and record row allocates fewer heap bytes than rustls's and peaks lower, and the PRF rows allocate the same. On the first-party provider, a handshake takes 1.4 to 1.5 times the instructions it takes on aws-lc-rs, and the PRF fewer than half. The difference is in the primitives.

With chain checks, `Client::with_tls12` takes 0.8% more instructions than rustls over TLS 1.2 and 1.7% more over TLS 1.3, where `Client::new` takes 1.4% more. Both spend most of a handshake in aws-lc, the server's work included, and the difference falls in the decoding and path building of `x509-verify` and the copying of handshake state. It makes 34% to 38% fewer allocations than rustls, allocates 31% to 36% fewer heap bytes, and peaks lower. Its two-version hello costs a TLS 1.3 handshake 0.3% of the instructions and 6 allocations over `Client::new`.

To run it:

```sh
cd libs/tls/fuzz && cargo build --release --example link_bench && ./target/release/examples/link_bench --reps 7
```

## License

MIT or Apache-2.0, at your option.
