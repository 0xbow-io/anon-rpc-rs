/-
The specification's Edwards25519 law, over its own `Fp p` with division by `Fp.inv`, is the
affine law `addE` over `F = ZMod p` under `toPt`.
-/
import Ecc25519.Proofs.EdwardsEncode
import Ecc25519.Proofs.LadderMath

open Aeneas Aeneas.Std Result

namespace ecc_25519

open Ecc25519 Ecc25519.Edwards Ecc.Spec

theorem toZ_eq (a : Ed25519.curve.F) : Ecc25519.toZ a = Ladder.zOf a := rfl

theorem toZ_mul (a b : Ed25519.curve.F) : Ecc25519.toZ (a * b) = Ecc25519.toZ a * Ecc25519.toZ b :=
  Ladder.zOf_mul a b

theorem toZ_add (a b : Ed25519.curve.F) : Ecc25519.toZ (a + b) = Ecc25519.toZ a + Ecc25519.toZ b :=
  Ladder.zOf_add a b

theorem toZ_sub (a b : Ed25519.curve.F) : Ecc25519.toZ (a - b) = Ecc25519.toZ a - Ecc25519.toZ b :=
  Ladder.zOf_sub a b

theorem toZ_neg (a : Ed25519.curve.F) : Ecc25519.toZ (-a) = -Ecc25519.toZ a := Ladder.zOf_neg a

theorem toZ_one : Ecc25519.toZ (1 : Ed25519.curve.F) = 1 := Ladder.zOf_one

theorem toZ_ofNat (n : Nat) : Ecc25519.toZ (Fp.ofNat n : Ed25519.curve.F) = (n : F) := Ladder.zOf_ofNat n

theorem toZ_div (a b : Ed25519.curve.F) :
    Ecc25519.toZ (Fp.div a b) = Ecc25519.toZ a / Ecc25519.toZ b := by
  show Ecc25519.toZ (a * Fp.inv b) = _
  rw [toZ_mul, div_eq_mul_inv]
  congr 1
  unfold Ecc25519.toZ
  have hinv := ecc_field.fp_inv_val (p := Ed25519.curve.p) (by exact Primes.p_prime)
    (by show 3 ≤ 2 ^ 255 - 19; norm_num) b
  have hv : (Fp.inv b).val = b.val ^ (p - 2) % p := hinv
  rw [hv, ZMod.natCast_mod, Nat.cast_pow, pow_p_sub_two]

theorem aF_eq : Ecc25519.toZ Ed25519.curve.aF = -1 := by
  show Ecc25519.toZ (Fp.ofNat (p - 1) : Ed25519.curve.F) = -1
  rw [toZ_ofNat, Nat.cast_sub (by unfold p; norm_num), ZMod.natCast_self, Nat.cast_one,
    zero_sub]

theorem dF_eq : Ecc25519.toZ Ed25519.curve.dF = dE := toZ_ofNat _

theorem toPt_add (P Q : Ed25519.Point) :
    toPt (Ed25519.curve.add P Q) = addE dE (toPt P) (toPt Q) := by
  have hx : Ecc25519.toZ (Ed25519.curve.add P Q).x =
      (addE dE (toPt P) (toPt Q)).x := by
    show Ecc25519.toZ (Fp.div (p := Ed25519.curve.p) (P.x * Q.y + Q.x * P.y)
      (1 + Ed25519.curve.dF * P.x * Q.x * P.y * Q.y)) = _
    erw [toZ_div, toZ_add, toZ_add, toZ_mul, toZ_mul, toZ_one, toZ_mul, toZ_mul, toZ_mul,
      toZ_mul, dF_eq]
    rfl
  have hy : Ecc25519.toZ (Ed25519.curve.add P Q).y =
      (addE dE (toPt P) (toPt Q)).y := by
    show Ecc25519.toZ (Fp.div (p := Ed25519.curve.p) (P.y * Q.y - Ed25519.curve.aF * P.x * Q.x)
      (1 - Ed25519.curve.dF * P.x * Q.x * P.y * Q.y)) = _
    erw [toZ_div, toZ_sub, toZ_sub, toZ_mul, toZ_mul, toZ_mul, toZ_one, toZ_mul, toZ_mul,
      toZ_mul, toZ_mul, aF_eq, dF_eq]
    simp only [addE, toPt]
    ring
  show (⟨_, _⟩ : Pt) = _
  rw [hx, hy]

theorem toPt_neg (P : Ed25519.Point) : toPt (Ed25519.curve.neg P) = negE (toPt P) := by
  have h : Ecc25519.toZ (Ed25519.curve.neg P).x = -Ecc25519.toZ P.x := toZ_neg P.x
  show (⟨_, _⟩ : Pt) = _
  rw [h]
  rfl

theorem toPt_identity : toPt Ed25519.curve.identity = ⟨0, 1⟩ := by
  have h0 : Ecc25519.toZ Ed25519.curve.identity.x = 0 := Ladder.zOf_zero
  have h1 : Ecc25519.toZ Ed25519.curve.identity.y = 1 := toZ_one
  show (⟨_, _⟩ : Pt) = _
  rw [h0, h1]

theorem toPt_injective {P Q : Ed25519.Point} (h : toPt P = toPt Q) : P = Q := by
  unfold toPt at h
  simp only [EdwardsPoint.mk.injEq] at h
  have hx := Ladder.zOf_injective (p := p) h.1
  have hy := Ladder.zOf_injective (p := p) h.2
  cases P; cases Q
  simp only at hx hy
  rw [hx, hy]

end ecc_25519
