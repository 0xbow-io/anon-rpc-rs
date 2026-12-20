import Lake
open Lake DSL

/-
Runs the secp256k1, P-256, ECDSA, RFC 6979, DER, EVM, X25519 and Ed25519 specifications on their
known-answer vectors with the first-party SHA-2 specification as the hash. The specifications take
the hash as a parameter, so `sha2_lean` is required here rather than by `ecc_lean`, and packages
that require `ecc_lean` don't inherit it.
-/
package «ecc_curves_vectors»

require «ecc_lean» from ".."
require «sha2_lean» from ".." / ".." / ".." / "sha2" / "lean"

/-- Evaluates the specifications on the known-answer vectors under `../vectors/` and exits nonzero
on any mismatch. -/
@[default_target]
lean_exe «ecc-curves-vectors» where
  root := `CurvesVectors

/-- The official-set runner that `ecc-curves-vectors` imports, as a library so Lake rebuilds it. -/
lean_lib «OfficialVectors» {}
