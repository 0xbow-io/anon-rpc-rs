/-
The functions the i686 extraction leaves external, bound to the other crates' builds for the target.
`check.sh` fails when the extraction needs any other. ecc-field's `wide::pow_vartime` and its
constant are its own i686 extraction's (`EccField.I686.Funs`), and sha2-hmac's hashers are that
crate's i686 build (`Sha2Hmac.I686.Funs`).
-/
module
public import Aeneas
public import RsaVerify.I686.Types
public import RsaVerify.FunsExternal
public import EccField.I686.Funs
public import Sha2Hmac.I686.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

set_option linter.dupNamespace false

namespace rsa_verify.i686

def ecc_field.public.MAX_PUBLIC_LIMBS : Result Std.Usize :=
  ok _root_.ecc_field.i686.public.MAX_PUBLIC_LIMBS

@[reducible] def ecc_field.wide.pow_vartime := @_root_.ecc_field.i686.wide.pow_vartime

@[reducible] def sha2_hmac.sha256.Sha224.new := @_root_.sha2_hmac.i686.sha256.Sha224.new

@[reducible] def sha2_hmac.sha256.Sha224.update := @_root_.sha2_hmac.i686.sha256.Sha224.update

@[reducible] def sha2_hmac.sha256.Sha224.finalize := @_root_.sha2_hmac.i686.sha256.Sha224.finalize

@[reducible] def sha2_hmac.sha256.Sha256.new := @_root_.sha2_hmac.i686.sha256.Sha256.new

@[reducible] def sha2_hmac.sha256.Sha256.update := @_root_.sha2_hmac.i686.sha256.Sha256.update

@[reducible] def sha2_hmac.sha256.Sha256.finalize := @_root_.sha2_hmac.i686.sha256.Sha256.finalize

@[reducible] def sha2_hmac.sha512.Sha384.new := @_root_.sha2_hmac.i686.sha512.Sha384.new

@[reducible] def sha2_hmac.sha512.Sha384.update := @_root_.sha2_hmac.i686.sha512.Sha384.update

@[reducible] def sha2_hmac.sha512.Sha384.finalize := @_root_.sha2_hmac.i686.sha512.Sha384.finalize

@[reducible] def sha2_hmac.sha512.Sha512.new := @_root_.sha2_hmac.i686.sha512.Sha512.new

@[reducible] def sha2_hmac.sha512.Sha512.update := @_root_.sha2_hmac.i686.sha512.Sha512.update

@[reducible] def sha2_hmac.sha512.Sha512.finalize := @_root_.sha2_hmac.i686.sha512.Sha512.finalize

@[reducible] def sha2_hmac.sha512.Sha512_224.new := @_root_.sha2_hmac.i686.sha512.Sha512_224.new

@[reducible] def sha2_hmac.sha512.Sha512_224.update :=
  @_root_.sha2_hmac.i686.sha512.Sha512_224.update

@[reducible] def sha2_hmac.sha512.Sha512_224.finalize :=
  @_root_.sha2_hmac.i686.sha512.Sha512_224.finalize

@[reducible] def sha2_hmac.sha512.Sha512_256.new := @_root_.sha2_hmac.i686.sha512.Sha512_256.new

@[reducible] def sha2_hmac.sha512.Sha512_256.update :=
  @_root_.sha2_hmac.i686.sha512.Sha512_256.update

@[reducible] def sha2_hmac.sha512.Sha512_256.finalize :=
  @_root_.sha2_hmac.i686.sha512.Sha512_256.finalize

end rsa_verify.i686
