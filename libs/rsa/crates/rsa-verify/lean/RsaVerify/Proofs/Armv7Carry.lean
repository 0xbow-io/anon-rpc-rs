/-
`host_eq` for the armv7 extraction, for the crates that bind rsa-verify's functions to it. Its
functions are the host's but for the calls into ecc-field's `pow_vartime` and `MAX_PUBLIC_LIMBS`,
whose armv7 build differs, and into sha2-hmac's hashers, whose `armv7` build sha2-hmac's package
proves equal to the host's. So sha2-hmac's `carry` proves every function that doesn't reach
ecc-field equal to the host's (the identifier functions of the `x509` module among them), and gives
the others `host_with`. `Armv7Carried.lean` carries the host's theorems over the whole crate.
-/
import RsaVerify.Funs
import RsaVerify.Armv7.Funs
import Sha2Hmac.Proofs.Armv7

open Aeneas Aeneas.Std Result

namespace rsa_verify.armv7

theorem sha2_hmac.sha256.Sha224.new.host_eq :
    @sha2_hmac.sha256.Sha224.new = @_root_.sha2_hmac.sha256.Sha224.new :=
  _root_.sha2_hmac.armv7.sha256.Sha224.new.host_eq

theorem sha2_hmac.sha256.Sha224.update.host_eq :
    @sha2_hmac.sha256.Sha224.update = @_root_.sha2_hmac.sha256.Sha224.update :=
  _root_.sha2_hmac.armv7.sha256.Sha224.update.host_eq

theorem sha2_hmac.sha256.Sha224.finalize.host_eq :
    @sha2_hmac.sha256.Sha224.finalize = @_root_.sha2_hmac.sha256.Sha224.finalize :=
  _root_.sha2_hmac.armv7.sha256.Sha224.finalize.host_eq

theorem sha2_hmac.sha256.Sha256.new.host_eq :
    @sha2_hmac.sha256.Sha256.new = @_root_.sha2_hmac.sha256.Sha256.new :=
  _root_.sha2_hmac.armv7.sha256.Sha256.new.host_eq

theorem sha2_hmac.sha256.Sha256.update.host_eq :
    @sha2_hmac.sha256.Sha256.update = @_root_.sha2_hmac.sha256.Sha256.update :=
  _root_.sha2_hmac.armv7.sha256.Sha256.update.host_eq

theorem sha2_hmac.sha256.Sha256.finalize.host_eq :
    @sha2_hmac.sha256.Sha256.finalize = @_root_.sha2_hmac.sha256.Sha256.finalize :=
  _root_.sha2_hmac.armv7.sha256.Sha256.finalize.host_eq

theorem sha2_hmac.sha512.Sha384.new.host_eq :
    @sha2_hmac.sha512.Sha384.new = @_root_.sha2_hmac.sha512.Sha384.new :=
  _root_.sha2_hmac.armv7.sha512.Sha384.new.host_eq

theorem sha2_hmac.sha512.Sha384.update.host_eq :
    @sha2_hmac.sha512.Sha384.update = @_root_.sha2_hmac.sha512.Sha384.update :=
  _root_.sha2_hmac.armv7.sha512.Sha384.update.host_eq

theorem sha2_hmac.sha512.Sha384.finalize.host_eq :
    @sha2_hmac.sha512.Sha384.finalize = @_root_.sha2_hmac.sha512.Sha384.finalize :=
  _root_.sha2_hmac.armv7.sha512.Sha384.finalize.host_eq

theorem sha2_hmac.sha512.Sha512.new.host_eq :
    @sha2_hmac.sha512.Sha512.new = @_root_.sha2_hmac.sha512.Sha512.new :=
  _root_.sha2_hmac.armv7.sha512.Sha512.new.host_eq

theorem sha2_hmac.sha512.Sha512.update.host_eq :
    @sha2_hmac.sha512.Sha512.update = @_root_.sha2_hmac.sha512.Sha512.update :=
  _root_.sha2_hmac.armv7.sha512.Sha512.update.host_eq

theorem sha2_hmac.sha512.Sha512.finalize.host_eq :
    @sha2_hmac.sha512.Sha512.finalize = @_root_.sha2_hmac.sha512.Sha512.finalize :=
  _root_.sha2_hmac.armv7.sha512.Sha512.finalize.host_eq

theorem sha2_hmac.sha512.Sha512_224.new.host_eq :
    @sha2_hmac.sha512.Sha512_224.new = @_root_.sha2_hmac.sha512.Sha512_224.new :=
  _root_.sha2_hmac.armv7.sha512.Sha512_224.new.host_eq

theorem sha2_hmac.sha512.Sha512_224.update.host_eq :
    @sha2_hmac.sha512.Sha512_224.update = @_root_.sha2_hmac.sha512.Sha512_224.update :=
  _root_.sha2_hmac.armv7.sha512.Sha512_224.update.host_eq

theorem sha2_hmac.sha512.Sha512_224.finalize.host_eq :
    @sha2_hmac.sha512.Sha512_224.finalize = @_root_.sha2_hmac.sha512.Sha512_224.finalize :=
  _root_.sha2_hmac.armv7.sha512.Sha512_224.finalize.host_eq

theorem sha2_hmac.sha512.Sha512_256.new.host_eq :
    @sha2_hmac.sha512.Sha512_256.new = @_root_.sha2_hmac.sha512.Sha512_256.new :=
  _root_.sha2_hmac.armv7.sha512.Sha512_256.new.host_eq

theorem sha2_hmac.sha512.Sha512_256.update.host_eq :
    @sha2_hmac.sha512.Sha512_256.update = @_root_.sha2_hmac.sha512.Sha512_256.update :=
  _root_.sha2_hmac.armv7.sha512.Sha512_256.update.host_eq

theorem sha2_hmac.sha512.Sha512_256.finalize.host_eq :
    @sha2_hmac.sha512.Sha512_256.finalize = @_root_.sha2_hmac.sha512.Sha512_256.finalize :=
  _root_.sha2_hmac.armv7.sha512.Sha512_256.finalize.host_eq

-- The two functions that call ecc-field, whose armv7 build differs.
carry from rsa_verify except ecc_field.public.MAX_PUBLIC_LIMBS, integer.MAX_LIMBS,
  primitive.rsavp1_limbs

end rsa_verify.armv7
