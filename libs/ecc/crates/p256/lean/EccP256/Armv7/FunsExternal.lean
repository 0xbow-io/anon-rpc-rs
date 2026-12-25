/-
The functions the 32-bit ARM extraction leaves external, written by hand. `check.sh` fails when the
extraction needs any other.

ecc-field's are the ones its own 32-bit ARM extraction defines (`EccField.Armv7.Funs`), bound here
as `EccP256.FunsExternal` binds the host's. `carry_over` fails when the extraction reaches a host
function that has a 32-bit ARM counterpart, so none is missing. ecc-field's
`dit::no_dit::Guard::set` does nothing on a target without DIT. ecc-ecdsa's are its extraction for
the target (`EccEcdsa.Armv7.Funs`). Every other name, ct-choice's `Choice` operations among them,
resolves, inside the namespace `ecc_p256.armv7`, to the host's definition.
-/
module
public import Aeneas
public import EccP256.Armv7.Types
public import EccP256.FunsExternal
public import EccField.Armv7.Funs
public import EccEcdsa.Armv7.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

namespace ecc_p256.armv7

@[rust_fun "ecc_field::dit::no_dit::{ecc_field::dit::no_dit::Guard}::set"]
def ecc_field.dit.no_dit.Guard.set : Result ecc_field.dit.no_dit.Guard :=
  ok ()

@[reducible] def ecc_field.be_bytes.limbs_from_be_bytes := @_root_.ecc_field.armv7.be_bytes.limbs_from_be_bytes

@[reducible] def ecc_field.element.Fe.Insts.CoreCloneClone.clone := @_root_.ecc_field.armv7.element.Fe.Insts.CoreCloneClone.clone

@[reducible] def ecc_field.element.Fe.Insts.CoreFmtDebug.fmt := @_root_.ecc_field.armv7.element.Fe.Insts.CoreFmtDebug.fmt

@[reducible] def ecc_field.modulus.Modulus.new := @_root_.ecc_field.armv7.modulus.Modulus.new

section
variable {F : Type _} {N : Std.Usize} (inst : ecc_field.element.FieldParams F N)

def ecc_field.element.Fe.ZERO : Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.armv7.element.Fe.ZERO inst.toEccField

def ecc_field.wipe.Fe.wipe (_x : _root_.ecc_field.element.Fe F N) :
    Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.armv7.element.Fe.ZERO inst.toEccField

def ecc_field.element.Fe.ONE : Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.armv7.element.Fe.ONE inst.toEccField

def ecc_field.element.Fe.from_canonical_const (a : Array Std.U64 N) :
    Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.armv7.element.Fe.from_canonical_const inst.toEccField a

def ecc_field.element.Fe.from_canonical (a : Array Std.U64 N) :
    Result (_root_.ecc_field.element.Fe F N × _root_.ct_choice.choice.Choice) :=
  _root_.ecc_field.armv7.element.Fe.from_canonical inst.toEccField a

def ecc_field.element.Fe.to_canonical (x : _root_.ecc_field.element.Fe F N) :
    Result (Array Std.U64 N) :=
  _root_.ecc_field.armv7.element.Fe.to_canonical inst.toEccField x

def ecc_field.element.Fe.from_be_bytes (bytes : Slice Std.U8) :
    Result (_root_.ecc_field.element.Fe F N × _root_.ct_choice.choice.Choice) :=
  _root_.ecc_field.armv7.element.Fe.from_be_bytes inst.toEccField bytes

def ecc_field.element.Fe.write_be_bytes (x : _root_.ecc_field.element.Fe F N)
    (out : Slice Std.U8) : Result (Slice Std.U8) :=
  _root_.ecc_field.armv7.element.Fe.write_be_bytes inst.toEccField x out

def ecc_field.element.Fe.add (x y : _root_.ecc_field.element.Fe F N) :
    Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.armv7.element.Fe.add inst.toEccField x y

def ecc_field.element.Fe.sub (x y : _root_.ecc_field.element.Fe F N) :
    Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.armv7.element.Fe.sub inst.toEccField x y

def ecc_field.element.Fe.double (x : _root_.ecc_field.element.Fe F N) :
    Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.armv7.element.Fe.double inst.toEccField x

def ecc_field.element.Fe.neg (x : _root_.ecc_field.element.Fe F N) :
    Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.armv7.element.Fe.neg inst.toEccField x

def ecc_field.element.Fe.mul (x y : _root_.ecc_field.element.Fe F N) :
    Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.armv7.element.Fe.mul inst.toEccField x y

def ecc_field.element.Fe.square (x : _root_.ecc_field.element.Fe F N) :
    Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.armv7.element.Fe.square inst.toEccField x

def ecc_field.element.Fe.is_zero (x : _root_.ecc_field.element.Fe F N) :
    Result _root_.ct_choice.choice.Choice :=
  _root_.ecc_field.armv7.element.Fe.is_zero inst.toEccField x

def ecc_field.element.Fe.ct_eq (x y : _root_.ecc_field.element.Fe F N) :
    Result _root_.ct_choice.choice.Choice :=
  _root_.ecc_field.armv7.element.Fe.ct_eq inst.toEccField x y

def ecc_field.element.Fe.eq_vartime (x y : _root_.ecc_field.element.Fe F N) : Result Bool :=
  _root_.ecc_field.armv7.element.Fe.eq_vartime inst.toEccField x y

def ecc_field.element.Fe.is_odd (x : _root_.ecc_field.element.Fe F N) :
    Result _root_.ct_choice.choice.Choice :=
  _root_.ecc_field.armv7.element.Fe.is_odd inst.toEccField x

def ecc_field.element.Fe.pow_vartime (x : _root_.ecc_field.element.Fe F N)
    (exponent : Array Std.U64 N) : Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.armv7.element.Fe.pow_vartime inst.toEccField x exponent

def ecc_field.element.Fe.invert (x : _root_.ecc_field.element.Fe F N) :
    Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.armv7.element.Fe.invert inst.toEccField x

def ecc_field.element.Fe.select (a b : _root_.ecc_field.element.Fe F N)
    (condition : _root_.ct_choice.choice.Choice) : Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.armv7.element.Fe.select inst.toEccField a b condition

end

@[rust_const "ecc_ecdsa::rfc6979::MAX_CANDIDATES"]
def ecc_ecdsa.rfc6979.MAX_CANDIDATES : Result Std.Usize :=
  ok _root_.ecc_ecdsa.armv7.rfc6979.MAX_CANDIDATES

@[reducible] def ecc_ecdsa.der.decode_signature := @_root_.ecc_ecdsa.armv7.der.decode_signature

@[reducible] def ecc_ecdsa.rfc6979.Nonces.candidate := @_root_.ecc_ecdsa.armv7.rfc6979.Nonces.candidate

@[reducible] def ecc_ecdsa.rfc6979.Nonces.new := @_root_.ecc_ecdsa.armv7.rfc6979.Nonces.new

@[reducible] def ecc_ecdsa.rfc6979.Nonces.reject := @_root_.ecc_ecdsa.armv7.rfc6979.Nonces.reject

end ecc_p256.armv7
