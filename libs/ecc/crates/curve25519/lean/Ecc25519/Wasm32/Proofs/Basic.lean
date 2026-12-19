/-
What the wasm32 proofs of ecc-25519 share: the value of an element's ten radix-`2^25.5` limbs and
its bounds, and what it means for such an element to stand for a value of `F = ZMod p`, the field
of the 64-bit proofs (`Ecc25519.Proofs.Basic`).

`limb`, `Carried`, `Loose`, `Repr`, `Elem` and `LooseElem` carry the names the 64-bit proofs use.
Inside the namespace `ecc_25519.wasm32` they are the ones below, and every other name is the host
proofs' own, so the statements above the field read the same on both backends.

`src/field/radix25.rs` states each bound as a multiple of a limb's width, `2^26` for an even limb
and `2^25` for an odd one: a carried limb is within `1.01` of it, and the limbs that `mul`, `square`
and `mul_a24` read are within `3.1`.
-/
import Ecc25519.Wasm32.Funs
import Ecc25519.Proofs.Radix51Bytes

open Aeneas Aeneas.Std Result

namespace ecc_25519.wasm32

open Ecc25519

/-- The width of limb `i`. -/
def wid (i : Nat) : Nat := if i % 2 = 0 then 26 else 25

/-- Limb `i` of an element, as a natural number. -/
def limb (a : Array Std.U32 10#usize) (i : Nat) : Nat := (a.val.getD i 0#u32).val

/-- Column `i` of a product, as a natural number. -/
def col (z : Array Std.U64 10#usize) (i : Nat) : Nat := (z.val.getD i 0#u64).val

/-- The value of ten digits, digit `i` at bit `⌈25.5 i⌉`. -/
def digits (f : Nat → Nat) : Nat :=
  f 0 + 2 ^ 26 * f 1 + 2 ^ 51 * f 2 + 2 ^ 77 * f 3 + 2 ^ 102 * f 4 + 2 ^ 128 * f 5 +
    2 ^ 153 * f 6 + 2 ^ 179 * f 7 + 2 ^ 204 * f 8 + 2 ^ 230 * f 9

/-- The value of an element's ten limbs. -/
def val25 (a : Array Std.U32 10#usize) : Nat := digits (limb a)

/-- Every limb below its width's power plus sixteen times what `b` allows past `2^51`.
`Bounded (2^51)` is every limb below its width's power, and `Bounded (2^51 + 2^13)`, which is how
the 64-bit proofs define `Carried`, unfolds to `Carried` here too, so a 64-bit proof that unfolds
it carries over. -/
def Bounded (b : Nat) (a : Array Std.U32 10#usize) : Prop :=
  ∀ i < 10, limb a i < 2 ^ wid i + 16 * (b - 2 ^ 51)

/-- The bound of a carried element: every limb below its width's power plus `2^17`. -/
def Carried (a : Array Std.U32 10#usize) : Prop := ∀ i < 10, limb a i < 2 ^ wid i + 2 ^ 17

/-- The bound `mul`, `square` and `mul_a24` accept: every limb below `3.1` times its width's
power. -/
def Loose (a : Array Std.U32 10#usize) : Prop := ∀ i < 10, 10 * limb a i < 31 * 2 ^ wid i

/-- The element `a` stands for `e`: its limbs' value is `e` modulo `p`. -/
def Repr (a : field.FieldElement) (e : F) : Prop := ((val25 a : Nat) : F) = e

/-- A carried element that stands for `e`, the form every public operation returns. -/
def Elem (a : field.FieldElement) (e : F) : Prop := Carried a ∧ Repr a e

/-- A sum or difference that stands for `e` within the bound `mul` accepts. -/
def LooseElem (a : field.FieldElement) (e : F) : Prop := Loose a ∧ Repr a e

end ecc_25519.wasm32
