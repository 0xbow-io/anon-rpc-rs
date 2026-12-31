import Lake
open Lake DSL

/-- The install is shared and read-only: never run `lake update` or `lake clean` against it. -/
def aeneasDir : String := run_io do
  match ← IO.getEnv "AENEAS_DIR" with
  | some dir => return dir
  | none => return s!"{(← IO.getEnv "HOME").getD ""}/.local/share/aeneas"

require aeneas from s!"{aeneasDir}/backends/lean"

/-- The AES-GCM-SIV specification the proofs relate the extracted Rust to. -/
require aead_lean from ".." / ".." / ".." / "lean"

/-- aead-ciphers' extraction and proofs: the error, the tag compare and the vector forms' buffers. -/
require aead_ciphers_lean from ".." / "aead-ciphers" / "lean"

/-- aes-gcm's extraction and proofs: AES-256 and POLYVAL on each backend. -/
require aes_gcm_lean from ".." / "aes-gcm" / "lean"

package «aes_gcm_siv_lean» where
  packagesDir := s!"{aeneasDir}/backends/lean/.lake/packages"

lean_lib «AesGcmSiv» {}
