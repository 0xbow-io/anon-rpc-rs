/-
The functions the x86_64 extraction leaves external, bound to the other crates' builds for the
target. `check.sh` fails when the extraction needs any other. sha2-hmac's hashers are that crate's
x86_64 build (`Sha2Hmac.X86.Funs`). ecc-field compiles the host's code on x86_64, a 64-bit target
that isn't aarch64, so `wide::pow_vartime` and its constant resolve, inside the namespace
`rsa_verify.x86`, to the host's (`RsaVerify.FunsExternal`).
-/
module
public import Aeneas
public import RsaVerify.X86.Types
public import RsaVerify.FunsExternal
public import Sha2Hmac.X86.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

set_option linter.dupNamespace false

namespace rsa_verify.x86

@[reducible] def sha2_hmac.sha256.Sha224.new := @_root_.sha2_hmac.x86.sha256.Sha224.new

@[reducible] def sha2_hmac.sha256.Sha224.update := @_root_.sha2_hmac.x86.sha256.Sha224.update

@[reducible] def sha2_hmac.sha256.Sha224.finalize := @_root_.sha2_hmac.x86.sha256.Sha224.finalize

@[reducible] def sha2_hmac.sha256.Sha256.new := @_root_.sha2_hmac.x86.sha256.Sha256.new

@[reducible] def sha2_hmac.sha256.Sha256.update := @_root_.sha2_hmac.x86.sha256.Sha256.update

@[reducible] def sha2_hmac.sha256.Sha256.finalize := @_root_.sha2_hmac.x86.sha256.Sha256.finalize

@[reducible] def sha2_hmac.sha512.Sha384.new := @_root_.sha2_hmac.x86.sha512.Sha384.new

@[reducible] def sha2_hmac.sha512.Sha384.update := @_root_.sha2_hmac.x86.sha512.Sha384.update

@[reducible] def sha2_hmac.sha512.Sha384.finalize := @_root_.sha2_hmac.x86.sha512.Sha384.finalize

@[reducible] def sha2_hmac.sha512.Sha512.new := @_root_.sha2_hmac.x86.sha512.Sha512.new

@[reducible] def sha2_hmac.sha512.Sha512.update := @_root_.sha2_hmac.x86.sha512.Sha512.update

@[reducible] def sha2_hmac.sha512.Sha512.finalize := @_root_.sha2_hmac.x86.sha512.Sha512.finalize

@[reducible] def sha2_hmac.sha512.Sha512_224.new := @_root_.sha2_hmac.x86.sha512.Sha512_224.new

@[reducible] def sha2_hmac.sha512.Sha512_224.update :=
  @_root_.sha2_hmac.x86.sha512.Sha512_224.update

@[reducible] def sha2_hmac.sha512.Sha512_224.finalize :=
  @_root_.sha2_hmac.x86.sha512.Sha512_224.finalize

@[reducible] def sha2_hmac.sha512.Sha512_256.new := @_root_.sha2_hmac.x86.sha512.Sha512_256.new

@[reducible] def sha2_hmac.sha512.Sha512_256.update :=
  @_root_.sha2_hmac.x86.sha512.Sha512_256.update

@[reducible] def sha2_hmac.sha512.Sha512_256.finalize :=
  @_root_.sha2_hmac.x86.sha512.Sha512_256.finalize

end rsa_verify.x86
