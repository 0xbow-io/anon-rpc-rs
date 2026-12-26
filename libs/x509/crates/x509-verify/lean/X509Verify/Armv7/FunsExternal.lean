/-
The functions the armv7 extraction leaves external, written by hand. `check.sh` fails when the
extraction needs any other.
- SHA-256 is sha2-hmac's as 32-bit ARM compiles it (`Sha2Hmac.Armv7.Funs`).
- rsa-verify's identifier functions are its armv7 extraction's (`RsaVerify.Armv7.Funs`).
- The standard library's functions have no `#[cfg]`, so they resolve, inside the namespace
  `x509_verify.armv7`, to the host's definitions (`X509Verify.FunsExternal`).
-/
module
public import Aeneas
public import X509Verify.Armv7.Types
public import X509Verify.FunsExternal
public import Sha2Hmac.Armv7.Funs
public import RsaVerify.Armv7.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

namespace x509_verify.armv7

@[reducible] def rsa_verify.asn1.Integer.equals :=
  @_root_.rsa_verify.armv7.asn1.Integer.equals

@[reducible] def rsa_verify.x509.key_algorithm :=
  @_root_.rsa_verify.armv7.x509.key_algorithm

@[reducible] def rsa_verify.x509.pkcs1v15_hash_of :=
  @_root_.rsa_verify.armv7.x509.pkcs1v15_hash_of

@[reducible] def rsa_verify.x509.signature_algorithm :=
  @_root_.rsa_verify.armv7.x509.signature_algorithm

@[reducible] def rsa_verify.x509.signature_allowed :=
  @_root_.rsa_verify.armv7.x509.signature_allowed

@[reducible] def sha2_hmac.sha256.Sha256.new :=
  @_root_.sha2_hmac.armv7.sha256.Sha256.new

@[reducible] def sha2_hmac.sha256.Sha256.update :=
  @_root_.sha2_hmac.armv7.sha256.Sha256.update

@[reducible] def sha2_hmac.sha256.Sha256.finalize :=
  @_root_.sha2_hmac.armv7.sha256.Sha256.finalize

end x509_verify.armv7
