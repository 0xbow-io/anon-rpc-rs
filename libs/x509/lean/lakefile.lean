import Lake
open Lake DSL

/-
The specification needs Lean's core library and the first-party specifications of the
primitives a certificate names: SHA-2 for the hashes, the ecc package for ECDSA on P-256 and
P-384 and for Ed25519, the RSA package for RSASSA-PSS and PKCS #1 v1.5 verification, and the
ML-DSA package for ML-DSA verification. It joins a workspace as one `require` per library. A
proof package over extracted Rust adds Aeneas as `libs/u256num/lean/lakefile.lean` does.
-/
package «x509_lean»

require «sha2_lean» from ".." / ".." / "sha2" / "lean"
require «ecc_lean» from ".." / ".." / "ecc" / "lean"
require «rsa_lean» from ".." / ".." / "rsa" / "lean"
require «ml_dsa_lean» from ".." / ".." / "ml-dsa" / "lean"

@[default_target]
lean_lib «X509» {}

/-- Evaluates the specification on the known-answer vectors under `vectors/` and exits nonzero on
any mismatch, unreadable line, missing file, empty suite or wrong case count. -/
@[default_target]
lean_exe «x509-vectors» where
  root := `X509Vectors

/-- The official-set runner that `x509-vectors` imports, as a library so Lake rebuilds it. -/
lean_lib «X509OfficialVectors» {}
