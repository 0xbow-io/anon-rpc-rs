import Lake
open Lake DSL

/-
The specification needs Lean's core library and four other first-party specifications: SHA-2,
HMAC and HKDF for the key schedule, the AEADs for record protection, the elliptic curves for the
ECDHE key shares and Ed25519, and ML-KEM for the hybrid key shares. The vector runner adds RSA, to
verify the RSA-PSS CertificateVerify signatures of RFC 8448. A proof package over
extracted Rust adds Aeneas as `libs/u256num/lean/lakefile.lean` does.
-/
package «tls_lean»

require «sha2_lean» from ".." / ".." / "sha2" / "lean"
require «aead_lean» from ".." / ".." / "aead" / "lean"
require «ecc_lean» from ".." / ".." / "ecc" / "lean"
require «xwing_mlkem_lean» from ".." / ".." / "xwing-mlkem" / "lean"
require «rsa_lean» from ".." / ".." / "rsa" / "lean"

@[default_target]
lean_lib «Tls» {}

/-- Evaluates the specification on the traces and known-answer vectors under `vectors/` and exits
nonzero on any mismatch, unreadable line, missing or unexpected file, or a check count that differs
from the one the runner records for its file. -/
@[default_target]
lean_exe «tls-vectors» where
  root := `TlsVectors

/-- The official-set runner that `tls-vectors` imports, as a library so Lake rebuilds it. -/
lean_lib «TlsOfficialVectors» {}
