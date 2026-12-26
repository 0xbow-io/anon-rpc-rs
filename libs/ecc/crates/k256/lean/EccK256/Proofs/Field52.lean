/-
The limb code of `src/base_field.rs` below its products: an element's value in radix `2^52`, the
bounds every operation keeps, the weak reduction, sums and differences, and the conversions to
and from four 64-bit limbs.

`Tight` is the bound every operation returns and takes (limbs 0 to 3 below `2^52`, limb 4 below
`2^49`), and `Loose` the bound a multiplication accepts (limbs 0 to 3 below `2^56`, limb 4 below
`2^52`).
-/
import EccK256.Proofs.Arith
import EccK256.Proofs.Curve

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccK256.Curve

namespace ecc_k256
open Arith

/-! ## Five-limb arrays -/

theorem arr5_cases (a : Array Std.U64 5#usize) :
    ∃ x0 x1 x2 x3 x4, a = Array.make 5#usize [x0, x1, x2, x3, x4] := by
  have hl : a.val.length = 5 := a.property
  obtain ⟨x0, x1, x2, x3, x4, h⟩ : ∃ x0 x1 x2 x3 x4, a.val = [x0, x1, x2, x3, x4] := by
    rcases hv : a.val with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, l⟩⟩⟩⟩⟩⟩ <;>
      simp_all
  exact ⟨x0, x1, x2, x3, x4, Aeneas.Std.Array.ext _ _ (by simp [h])⟩

theorem arr4_cases (a : Array Std.U64 4#usize) :
    ∃ x0 x1 x2 x3, a = Array.make 4#usize [x0, x1, x2, x3] := by
  have hl : a.val.length = 4 := a.property
  obtain ⟨x0, x1, x2, x3, h⟩ : ∃ x0 x1 x2 x3, a.val = [x0, x1, x2, x3] := by
    rcases hv : a.val with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, l⟩⟩⟩⟩⟩ <;> simp_all
  exact ⟨x0, x1, x2, x3, Aeneas.Std.Array.ext _ _ (by simp [h])⟩

section
variable {α : Type} (x0 x1 x2 x3 x4 : α)

theorem index_make5_0 :
    Array.index_usize (Array.make 5#usize [x0, x1, x2, x3, x4]) 0#usize = ok x0 := rfl
theorem index_make5_1 :
    Array.index_usize (Array.make 5#usize [x0, x1, x2, x3, x4]) 1#usize = ok x1 := rfl
theorem index_make5_2 :
    Array.index_usize (Array.make 5#usize [x0, x1, x2, x3, x4]) 2#usize = ok x2 := rfl
theorem index_make5_3 :
    Array.index_usize (Array.make 5#usize [x0, x1, x2, x3, x4]) 3#usize = ok x3 := rfl
theorem index_make5_4 :
    Array.index_usize (Array.make 5#usize [x0, x1, x2, x3, x4]) 4#usize = ok x4 := rfl
theorem index_make4_0 :
    Array.index_usize (Array.make 4#usize [x0, x1, x2, x3]) 0#usize = ok x0 := rfl
theorem index_make4_1 :
    Array.index_usize (Array.make 4#usize [x0, x1, x2, x3]) 1#usize = ok x1 := rfl
theorem index_make4_2 :
    Array.index_usize (Array.make 4#usize [x0, x1, x2, x3]) 2#usize = ok x2 := rfl
theorem index_make4_3 :
    Array.index_usize (Array.make 4#usize [x0, x1, x2, x3]) 3#usize = ok x3 := rfl
end

/-- Limb `i` of an element, as a natural number. -/
def limb (a : Array Std.U64 5#usize) (i : Nat) : Nat := (a.val.getD i 0#u64).val

/-- The value `Σ a_i 2^(52 i)` of five 52-bit limbs. -/
def val52 (a : Array Std.U64 5#usize) : Nat :=
  limb a 0 + 2^52 * limb a 1 + 2^104 * limb a 2 + 2^156 * limb a 3 + 2^208 * limb a 4

/-- Limbs 0 to 3 below `A` and limb 4 below `B`. -/
def Bounded (A B : Nat) (a : Array Std.U64 5#usize) : Prop :=
  limb a 0 < A ∧ limb a 1 < A ∧ limb a 2 < A ∧ limb a 3 < A ∧ limb a 4 < B

abbrev Tight (a : Array Std.U64 5#usize) : Prop := Bounded (2^52) (2^49) a
abbrev Loose (a : Array Std.U64 5#usize) : Prop := Bounded (2^56) (2^52) a

theorem tight_loose {a : Array Std.U64 5#usize} (h : Tight a) : Loose a := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

section
variable (x0 x1 x2 x3 x4 : Std.U64)

theorem val52_make5 : val52 (Array.make 5#usize [x0, x1, x2, x3, x4]) =
    x0.val + 2^52 * x1.val + 2^104 * x2.val + 2^156 * x3.val + 2^208 * x4.val := rfl

theorem bounded_make5 (A B : Nat) : Bounded A B (Array.make 5#usize [x0, x1, x2, x3, x4]) ↔
    x0.val < A ∧ x1.val < A ∧ x2.val < A ∧ x3.val < A ∧ x4.val < B := Iff.rfl

theorem val_make4 : _root_.ecc_field.val (Array.make 4#usize [x0, x1, x2, x3]) =
    x0.val + 2^64 * x1.val + 2^128 * x2.val + 2^192 * x3.val := by
  show _root_.ecc_field.limbSum [x0, x1, x2, x3] 4 = _
  simp only [_root_.ecc_field.limbSum_succ, _root_.ecc_field.limbSum_zero, List.getD_cons_zero,
    List.getD_cons_succ]
  ring
end

/-! ## Congruence modulo `p` -/

/-- Equal modulo `p`, as elements of `ZMod p`. -/
def Cong (x y : Nat) : Prop := (x : Z) = (y : Z)

theorem two_pow_256 : ((2 : Z) ^ 256) = 4294968273 := by
  have h : ((Secp256k1.p : Nat) : Z) = 0 := ZMod.natCast_self _
  have e : (2^256 : Nat) = Secp256k1.p + 4294968273 := by decide +kernel
  have h2 := congrArg (Nat.cast : ℕ → Z) e
  rw [Nat.cast_add, h, zero_add, Nat.cast_pow] at h2
  exact_mod_cast h2

/-- An identity over the naturals with `2^256` on one side and `K` on the other is a congruence. -/
theorem cast_fold (A B k : Nat) (h : A + 2^256 * k = B + 4294968273 * k) : (A : Z) = B := by
  have h' := congrArg (Nat.cast : ℕ → Z) h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h'
  rw [two_pow_256] at h'
  exact add_right_cancel h'

end ecc_k256
