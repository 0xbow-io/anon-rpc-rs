/-
The repository's Lean workspace: one package per crate, each in that crate's `lean/` directory.
`lake build +Rsa` here builds a module with every workspace module it imports, each
into its own package's `.lake/build`, so a package that builds on another imports the modules
that package built. Each package's check.sh resolves its imports across the packages listed here
through harness/check.sh, which keeps every compiled module in this directory's `.lake/`. To add
a package, add its `require` line below; `lake-manifest.json` is derived from this file, and the
next check regenerates it.
-/
import Lake
open Lake DSL

/-- The install is shared and read-only: never run `lake update` or `lake clean` against it. -/
def aeneasDir : String := run_io do
  match ← IO.getEnv "AENEAS_DIR" with
  | some dir => return dir
  | none => return s!"{(← IO.getEnv "HOME").getD ""}/.local/share/aeneas"

package «workspace» where
  packagesDir := s!"{aeneasDir}/backends/lean/.lake/packages"

require json_lean from "../libs/json/crates/json/lean"
require keccak_lean from "../libs/keccak/lean"
require keccak_kmac_lean from "../libs/keccak/lean/kmac"
require sha2_lean from "../libs/sha2/lean"
require sha1_lean from "../libs/sha1/lean"
require sha2_hmac_lean from "../libs/sha2/crates/sha2-hmac/lean"
require hkdf_lean from "../libs/sha2/crates/hkdf/lean"
require aead_lean from "../libs/aead/lean"
require aead_ciphers_lean from "../libs/aead/crates/aead-ciphers/lean"
require aes_gcm_lean from "../libs/aead/crates/aes-gcm/lean"
require aes_gcm_siv_lean from "../libs/aead/crates/aes-gcm-siv/lean"
require chacha20_poly1305_lean from "../libs/aead/crates/chacha20-poly1305/lean"
require rsa_lean from "../libs/rsa/lean"
require rsa_verify_lean from "../libs/rsa/crates/rsa-verify/lean"
require ecc_lean from "../libs/ecc/lean"
require ecc_field_lean from "../libs/ecc/crates/field/lean"
require ecc_ecdsa_lean from "../libs/ecc/crates/ecdsa/lean"
require ecc_p384_lean from "../libs/ecc/crates/p384/lean"
require ecc_p256_lean from "../libs/ecc/crates/p256/lean"
require ecc_k256_lean from "../libs/ecc/crates/k256/lean"
require ecc_25519_lean from "../libs/ecc/crates/curve25519/lean"
require x25519_lean from "../libs/ecc/crates/x25519/lean"
require ed25519_lean from "../libs/ecc/crates/ed25519/lean"
require ecc_curves_vectors from "../libs/ecc/lean/curves-vectors"
require xwing_mlkem_lean from "../libs/xwing-mlkem/lean"
require ml_kem_crate_lean from "../libs/xwing-mlkem/crates/ml-kem/lean"
require ml_dsa_lean from "../libs/ml-dsa/lean"
require ml_dsa_verify_lean from "../libs/ml-dsa/crates/ml-dsa-verify/lean"
require x509_lean from "../libs/x509/lean"
require x509_verify_lean from "../libs/x509/crates/x509-verify/lean"
require tls_lean from "../libs/tls/lean"
require tls_client_lean from "../libs/tls/crates/tls-client/lean"
require tls_client_floor_lean from "../libs/tls/crates/tls-client-floor/lean"
require ct_lean from "../libs/ct/lean"
require ct_hex_lean from "../libs/ct/crates/hex/lean"
require http1_lean from "../libs/http1/crates/http1/lean"
require websocket_lean from "../libs/websocket/crates/websocket/lean"
require tcpip_lean from "../libs/tcpip/crates/tcpip/lean"
require ct_base64_lean from "../libs/ct/crates/base64/lean"
require inflate_lean from "../libs/inflate/lean"
require zstd_decoder_lean from "../libs/zstd-decoder/lean"
require anon_rpc_tor_lean from "../crates/anon-rpc-tor/lean"
require anon_rpc_nym_lean from "../crates/anon-rpc-nym/lean"
require anon_rpc_nox_lean from "../crates/anon-rpc-nox/lean"
require ct_wipe_lean from "../libs/ct/crates/wipe/lean"
require os_entropy_lean from "../libs/os-entropy/lean"
require arm_a64_lean from "arm-a64"
require x86_64_lean from "x86-64"
require arm_a64_rust_lean from "arm-a64/rust"
require wasm_simd128_lean from "wasm-simd128"
