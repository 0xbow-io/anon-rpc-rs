/-
Evaluates the secp256k1, P-256, ECDSA, RFC 6979, DER, EVM, X25519 and Ed25519 specifications in
`Ecc/Spec` on known-answer vectors and exits nonzero on any mismatch, or when a suite runs a
different number of checks than its source holds. Run from this directory:
`lake exe ecc-curves-vectors`, which reads `../vectors/`, or pass the vectors directory. Further
arguments select the suites whose names start with one of them, and a selection that matches no
suite fails. A first argument of `../vectors-official` or `../vectors-full` runs
`OfficialVectors` instead.

The files under `../vectors/` are verbatim copies of their sources or verbatim line ranges of them
(CAVP's CRLF line endings normalized to LF), except the hand-written or generated files, whose
headers say where their values come from. `NOTES.md` in the lane's bench directory records each
source's SHA-256.
* `cavp/SigGen-P256.txt`, `cavp/SigGen-P384.txt`: lines 498 to 987 and 988 to 1476 of `SigGen.txt`
  in NIST CAVP's `186-4ecdsatestvectors.zip`.
* `cavp/SigVer-P256.rsp`, `cavp/SigVer-P384.rsp`: lines 1185 to 1612 and 1720 to 2147 of
  `SigVer.rsp` in the same archive (the SHA-1 sections are left out).
* `cavp/KeyPair-P256.rsp`, `cavp/PKV-P256.rsp`: lines 99 to 144 of `KeyPair.rsp` and 107 to 156
  of `PKV.rsp` in the same archive.
* `cavp/KAS_ECC_CDH_PrimitiveTest-P256.txt`: lines 412 to 614 of `KAS_ECC_CDH_PrimitiveTest.txt`
  in NIST CAVP's `ecccdhtestvectors.zip`.
* `pai/nisttv-P256.txt`: lines 438 to 649 of point-at-infinity.org's `ecc/nisttv`.
* `hybrid/concrete-hybrid-kems-04-B1.txt`: lines 720 to 2165 of
  `draft-irtf-cfrg-concrete-hybrid-kems-04.txt`, Appendix B.1 (MLKEM768-P256).
* `wycheproof/ecdsa_secp256k1_sha256_bitcoin_test.json`: Wycheproof's file as libsecp256k1 vendors
  it (`secp256k1-sys` 0.10.1 and 0.11.0, `depend/secp256k1/src/wycheproof/`).
* `wycheproof/ecdsa_secp384r1_sha384_p1363_test.json`, `wycheproof/ecdsa_secp384r1_sha512_p1363_test.json`,
  `wycheproof/ecdsa_secp384r1_shake256_p1363_test.json`: `testvectors_v1/` of C2SP/wycheproof at
  commit c0cfeee0654850a5f407628a00381e6e685227cd, as the floor bench's
  `downloads/wycheproof-p384-p1363/SOURCE.txt` records them. Only `ecc-p384`'s Rust tests read
  them: the specification has no SHAKE256.
* `wycheproof/x25519_wycheproof.txt`: `libs/xwing-mlkem/crates/xwing-mlkem/tests/data/`'s compact
  form of Wycheproof's `x25519_test.json`.
* `rustcrypto/k256-0.13.4-wycheproof.blb`, `rustcrypto/k256-0.14.0-wycheproof-p1316.blb`,
  `rustcrypto/p256-0.13.2-wycheproof.blb`, `rustcrypto/p384-0.13.1-wycheproof.blb`: the crates'
  `src/test_vectors/data/` files, RustCrypto's blobby form of Wycheproof's
  `ecdsa_secp256k1_sha256_test.json`, `ecdsa_secp256k1_sha256_p1363_test.json`,
  `ecdsa_secp256r1_sha256_test.json` and `ecdsa_secp384r1_sha384_test.json` (public key
  coordinates, message, signature and a pass flag per test).
* `rustcrypto/k256-0.13.4-group.rs`: the crate's `src/test_vectors/group.rs`.
* `ring/ecdsa_verify_asn1_tests.txt`, `ring/ecdsa_verify_fixed_tests.txt`,
  `ring/ed25519_tests.txt`: ring 0.16.20's `tests/` files.
* `evm/evm-transactions.json`: the repository's `fixtures/vectors/primitives/evm-transactions.json`.
* `rfc7748/x25519.txt`, `rfc6979/rfc6979.txt`, `rfc6979/toy-retry.txt`,
  `ed25519/stellar-edge-cases.txt`: hand-written or generated, sources in their headers.
-/
import Ecc.CurvesVectors.Weierstrass
import Ecc.CurvesVectors.Curve25519
import Ecc.CurvesVectors.Evm
import Ecc.CurvesVectors.Ecdsa
import Ecc.CurvesVectors.Ed25519
import Sha2.Spec.Bytes
import Sha2.Spec.Hmac
import OfficialVectors

open Ecc.Spec CurvesVectors

private def viaByteArray (f : ByteArray → ByteArray) (M : Bytes) : Bytes := (f ⟨M.toArray⟩).data.toList

private def hmacVia (H : Sha2.Spec.HashFunction) (K M : Bytes) : Bytes :=
  (Sha2.Spec.hmac H ⟨K.toArray⟩ ⟨M.toArray⟩).data.toList

/-- SHA-2 and HMAC from the SHA-2 specification in `libs/sha2/lean`. -/
def hashes : Hashes where
  sha224 := viaByteArray Sha2.Spec.Bytes.sha224
  sha256 := viaByteArray Sha2.Spec.Bytes.sha256
  sha384 := viaByteArray Sha2.Spec.Bytes.sha384
  sha512 := viaByteArray Sha2.Spec.Bytes.sha512
  hmacSha256 := hmacVia Sha2.Spec.HashFunction.sha256
  hmacSha384 := hmacVia Sha2.Spec.HashFunction.sha384

def main (args : List String) : IO UInt32 := do
  if CurvesOfficial.handles args then return (← CurvesOfficial.officialMain args)
  let dir : System.FilePath := args.headD "../vectors"
  let read (f : String) : IO String := IO.FS.readFile (dir / f)
  let readBin (f : String) : IO ByteArray := IO.FS.readBinFile (dir / f)
  let only := args.drop 1
  let ran ← IO.mkRef 0
  let runSuite (name : String) (expected : Nat) (body : M Unit) : IO Bool := do
    if only.isEmpty || only.any (name.startsWith ·) then
      ran.modify (· + 1)
      CurvesVectors.runSuite name expected body
    else
      return true
  let mut ok := true
  ok := (← runSuite "secp256k1-params" 41 (weierstrassParams Secp256k1.curve 32)) && ok
  ok := (← runSuite "p256-params" 41 (weierstrassParams P256.curve 32)) && ok
  ok := (← runSuite "p256-pai-kG" 104 (paiTable P256.curve (← read "pai/nisttv-P256.txt"))) && ok
  ok := (← runSuite "secp256k1-k256-group" 45 (k256Group (← read "rustcrypto/k256-0.13.4-group.rs"))) && ok
  ok := (← runSuite "p256-cavp-keypair" 10 (cavpKeyPair P256.curve (← read "cavp/KeyPair-P256.rsp"))) && ok
  ok := (← runSuite "p256-cavp-pkv" 12 (cavpPkv P256.curve (← read "cavp/PKV-P256.rsp"))) && ok
  ok := (← runSuite "p256-cavp-cdh" 100 (cavpCdh P256.curve (← read "cavp/KAS_ECC_CDH_PrimitiveTest-P256.txt"))) && ok
  ok := (← runSuite "p256-nominal-group" 2 p256NominalConstants) && ok
  ok := (← runSuite "p256-hybrid-B1" 40 (hybridB1 (← read "hybrid/concrete-hybrid-kems-04-B1.txt"))) && ok
  ok := (← runSuite "x25519-rfc7748" 7 (x25519Rfc (← read "rfc7748/x25519.txt"))) && ok
  ok := (← runSuite "x25519-wycheproof" 518 (x25519Wycheproof (← read "wycheproof/x25519_wycheproof.txt"))) && ok
  ok := (← runSuite "edwards25519-params" 25 edwardsParams) && ok
  ok := (← runSuite "montgomery-edwards-map" 7 montgomeryEdwards) && ok
  ok := (← runSuite "der-edges" 11 derEdges) && ok
  let h := hashes
  ok := (← runSuite "evm-recovery" 15 (evmRecovery h.sha256 h.hmacSha256)) && ok
  ok := (← runSuite "evm-transactions" 48 (evmTransactions h.hmacSha256 (← read "evm/evm-transactions.json"))) && ok
  ok := (← runSuite "rfc6979" 16 (rfc6979Suite h (← read "rfc6979/rfc6979.txt"))) && ok
  ok := (← runSuite "rfc6979-toy-retry" 15 (rfc6979ToyRetry h (← read "rfc6979/toy-retry.txt"))) && ok
  ok := (← runSuite "secp256k1-wycheproof-der" 521
    (wycheproofBlb Secp256k1.curve h.sha256 (← readBin "rustcrypto/k256-0.13.4-wycheproof.blb") false false)) && ok
  ok := (← runSuite "secp256k1-wycheproof-p1363" 208
    (wycheproofBlb Secp256k1.curve h.sha256 (← readBin "rustcrypto/k256-0.14.0-wycheproof-p1316.blb") true true)) && ok
  ok := (← runSuite "p256-wycheproof-der" 533
    (wycheproofBlb P256.curve h.sha256 (← readBin "rustcrypto/p256-0.13.2-wycheproof.blb") false false)) && ok
  ok := (← runSuite "p384-wycheproof-der" 575
    (wycheproofBlb P384.curve h.sha384 (← readBin "rustcrypto/p384-0.13.1-wycheproof.blb") false false)) && ok
  ok := (← runSuite "secp256k1-wycheproof-bitcoin" 625
    (wycheproofBitcoin h.sha256 (← read "wycheproof/ecdsa_secp256k1_sha256_bitcoin_test.json"))) && ok
  ok := (← runSuite "ring-ecdsa-der" 90 (ringEcdsa h false (← read "ring/ecdsa_verify_asn1_tests.txt"))) && ok
  ok := (← runSuite "ring-ecdsa-fixed" 26 (ringEcdsa h true (← read "ring/ecdsa_verify_fixed_tests.txt"))) && ok
  ok := (← runSuite "p256-cavp-siggen" 180 (cavpSigGen h (← read "cavp/SigGen-P256.txt"))) && ok
  ok := (← runSuite "p384-cavp-siggen" 180 (cavpSigGen h (← read "cavp/SigGen-P384.txt"))) && ok
  ok := (← runSuite "p256-cavp-sigver" 60 (cavpSigVer h (← read "cavp/SigVer-P256.rsp"))) && ok
  ok := (← runSuite "p384-cavp-sigver" 60 (cavpSigVer h (← read "cavp/SigVer-P384.rsp"))) && ok
  ok := (← runSuite "ed25519-ring" 2061 (ed25519Ring h.sha512 (← read "ring/ed25519_tests.txt"))) && ok
  ok := (← runSuite "ed25519-stellar-edges" 30 (ed25519StellarEdges h.sha512 (← read "ed25519/stellar-edge-cases.txt"))) && ok
  ok := (← ran.get) > 0 && ok
  IO.println (if ok then "ecc-curves-vectors: PASS" else "ecc-curves-vectors: FAIL")
  return if ok then 0 else 1
