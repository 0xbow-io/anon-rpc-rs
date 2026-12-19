/-
The vocabulary the proofs share: how a Rust coefficient, polynomial and byte string stand for the
specification's (`libs/xwing-mlkem/lean`). A coefficient is an `i16` that stands for its residue
modulo q, so the Rust code may keep a value anywhere in its stated range and still be the
specification's element of ℤ_q.
-/
import MlKemCrate.Funs
import XwingMlkem.Spec.MlKem.Kem

open Aeneas Aeneas.Std Result
open XwingMlkem.Spec XwingMlkem.Spec.MlKem

namespace MlKemCrate

/-- The residue of an integer modulo q. -/
def zq (x : Int) : Zq := ⟨(x % 3329).toNat, by
  have h0 := Int.emod_nonneg x (by decide : (3329 : Int) ≠ 0)
  have h1 := Int.emod_lt_of_pos x (by decide : (0 : Int) < 3329)
  show (x % 3329).toNat < 3329
  omega⟩

/-- The residue a Rust coefficient stands for. -/
def coeff (x : Std.I16) : Zq := zq x.val

/-- The specification polynomial a Rust polynomial stands for, coefficient by coefficient. -/
def polyOf (p : ml_kem.mlkem.poly.Poly) : Poly :=
  Vector.ofFn fun i => coeff (p.val[i.val]!)

/-- Every coefficient of `p` lies strictly between `-b` and `b`. -/
def Bounded (p : ml_kem.mlkem.poly.Poly) (b : Int) : Prop :=
  ∀ i < 256, -b < (p.val[i]!).val ∧ (p.val[i]!).val < b

/-- The Montgomery factor's inverse, `2^-16 mod q`: `2^16 · 169 ≡ 1 (mod q)`. -/
def montInv : Zq := 169

/-- A Rust byte as a specification byte. -/
def specByte (x : Std.U8) : UInt8 := UInt8.ofBitVec x.bv

/-- A specification byte as a Rust byte. -/
def rustByte (x : UInt8) : Std.U8 := UScalar.mk (ty := .U8) x.toBitVec

/-- Rust bytes as a specification byte string. -/
def specBytes (l : List Std.U8) : Bytes := l.map specByte

/-- A specification byte string as Rust bytes. -/
def rustBytes (l : Bytes) : List Std.U8 := l.map rustByte

theorem specByte_rustByte (x : UInt8) : specByte (rustByte x) = x := rfl

theorem rustByte_specByte (x : Std.U8) : rustByte (specByte x) = x := rfl

theorem specBytes_rustBytes (l : Bytes) : specBytes (rustBytes l) = l := by
  simp [specBytes, rustBytes, Function.comp_def, specByte_rustByte]

theorem rustBytes_specBytes (l : List Std.U8) : rustBytes (specBytes l) = l := by
  simp [specBytes, rustBytes, Function.comp_def, rustByte_specByte]

end MlKemCrate
