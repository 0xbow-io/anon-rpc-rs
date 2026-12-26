/-
The functions the wasm32 extraction leaves external, written by hand. `check.sh` fails when the
extraction needs any other.
- SHA-256 is sha2-hmac's as wasm32 with `simd128` compiles it (`Sha2Hmac.Simd128.Funs`).
- rsa-verify's identifier functions are its wasm32 extraction's (`RsaVerify.Wasm32.Funs`).
- The standard library's functions have no `#[cfg]`, so they resolve, inside the namespace
  `x509_verify.wasm32`, to the host's definitions (`X509Verify.FunsExternal`).
-/
module
public import Aeneas
public import X509Verify.Wasm32.Types
public import X509Verify.FunsExternal
public import Sha2Hmac.Simd128.Funs
public import RsaVerify.Wasm32.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

namespace x509_verify.wasm32

@[reducible] def rsa_verify.asn1.Integer.equals :=
  @_root_.rsa_verify.wasm32.asn1.Integer.equals

@[reducible] def rsa_verify.x509.key_algorithm :=
  @_root_.rsa_verify.wasm32.x509.key_algorithm

@[reducible] def rsa_verify.x509.pkcs1v15_hash_of :=
  @_root_.rsa_verify.wasm32.x509.pkcs1v15_hash_of

@[reducible] def rsa_verify.x509.signature_algorithm :=
  @_root_.rsa_verify.wasm32.x509.signature_algorithm

@[reducible] def rsa_verify.x509.signature_allowed :=
  @_root_.rsa_verify.wasm32.x509.signature_allowed

@[reducible] def sha2_hmac.sha256.Sha256.new :=
  @_root_.sha2_hmac.simd128.sha256.Sha256.new

@[reducible] def sha2_hmac.sha256.Sha256.update :=
  @_root_.sha2_hmac.simd128.sha256.Sha256.update

@[reducible] def sha2_hmac.sha256.Sha256.finalize :=
  @_root_.sha2_hmac.simd128.sha256.Sha256.finalize

end x509_verify.wasm32
