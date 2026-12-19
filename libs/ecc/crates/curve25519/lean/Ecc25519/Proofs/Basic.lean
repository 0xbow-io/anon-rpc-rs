/-
The definitions every proof of ecc-25519 shares: the field `F_p` as Mathlib's `ZMod p`, the value
of an element's radix-`2^51` limbs and its bounds, and what it means for an element to stand for a
value of `F_p`.

`src/field/radix51.rs` states each bound: a carried limb is below `2^51 + 2^13`, the limbs of a
`Sum` that `mul`, `square` and `mul_a24` read are below `2^53`.
-/
import Ecc25519.Funs
import Ecc.Spec.Ed25519
import Ecc.Spec.Montgomery

open Aeneas Aeneas.Std Result
open ecc_25519

namespace Ecc25519

/-- `p = 2^255 − 19` (RFC 7748 §4.1, RFC 8032 §5.1). -/
abbrev p : Nat := 2 ^ 255 - 19

theorem ed25519_p : Ecc.Spec.Ed25519.p = p := rfl
theorem x25519_p : Ecc.Spec.X25519.p = p := rfl

/-- `F_p` as Mathlib's field, where the algebra of the proofs happens. -/
abbrev F := ZMod p

/-- The specification's element as an element of `F`. -/
def toZ (a : Ecc.Spec.Fp p) : F := (a.val : F)

/-- Limb `i` of an element, as a natural number. -/
def limb (a : Array Std.U64 5#usize) (i : Nat) : Nat := (a.val.getD i 0#u64).val

/-- The value `Σ a_i 2^(51 i)` of five radix-`2^51` limbs. -/
def val51 (a : Array Std.U64 5#usize) : Nat :=
  limb a 0 + 2 ^ 51 * limb a 1 + 2 ^ 102 * limb a 2 + 2 ^ 153 * limb a 3 + 2 ^ 204 * limb a 4

/-- Every limb below `b`. -/
def Bounded (b : Nat) (a : Array Std.U64 5#usize) : Prop := ∀ i < 5, limb a i < b

/-- The bound of a carried element: every limb below `2^51 + 2^13`. -/
abbrev Carried (a : Array Std.U64 5#usize) : Prop := Bounded (2 ^ 51 + 2 ^ 13) a

/-- The bound `mul`, `square` and `mul_a24` accept: every limb below `2^53`. -/
abbrev Loose (a : Array Std.U64 5#usize) : Prop := Bounded (2 ^ 53) a

/-- The element `a` stands for `e`: its limbs' value is `e` modulo `p`. -/
def Repr (a : ecc_25519.field.FieldElement) (e : F) : Prop := ((val51 a : Nat) : F) = e

/-- A carried element that stands for `e`, the form every public operation returns. -/
def Elem (a : ecc_25519.field.FieldElement) (e : F) : Prop := Carried a ∧ Repr a e

/-- A sum or difference that stands for `e` within the bound `mul` accepts. -/
def LooseElem (a : ecc_25519.field.FieldElement) (e : F) : Prop := Loose a ∧ Repr a e

/-- The little-endian integer of an octet array. -/
def leNat {n : Std.Usize} (b : Array Std.U8 n) : Nat :=
  b.val.foldr (fun x acc => x.val + 256 * acc) 0

end Ecc25519
