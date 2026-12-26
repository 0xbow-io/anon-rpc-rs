/-
`scalar::to_scalar` on wasm32, which takes a reduced value to Montgomery form by folding
(`montgomery_form`) where the 64-bit build runs a Montgomery multiplication. The limb helpers it
calls are the 64-bit build's, so their theorems carry over.
-/
import Ecc25519.Wasm32.Proofs.Backend
import Ecc25519.Wasm32.Transport

open Aeneas Aeneas.Std Result

set_option maxRecDepth 10000 in
carry_over ecc_25519.scalar.mul_c_spec ecc_25519.scalar.times_16_spec
  ecc_25519.scalar.above_252_spec ecc_25519.scalar.below_252_spec ecc_25519.scalar.add_spec
  ecc_25519.scalar.sub_spec ecc_25519.scalar.L5_spec ecc_25519.scalar.reduce_259_spec
  ecc_25519.scalar.val_orderM ecc_25519.scalar.SRepr

namespace ecc_25519.wasm32.scalar

open _root_.ecc_field (val)
open _root_.ecc_25519.scalar (L_eq Cnat_lit)

attribute [local instance] orderM_neZero

/-- The folds of `montgomery_form` modulo `L = 2^252 + C`: with `2^4 x C = P0 + P1 2^252`, the sum
`P1 C + L - P0` is `x 2^256`. -/
theorem montgomery_form_arith (x product P1 P0 sum : Nat)
    (hprod : product = 16 * (x * 27742317777372353535851937790883648493))
    (hP1 : P1 = product / 2 ^ 252) (hP0 : P0 = product % 2 ^ 252)
    (hsum : sum + P0 = P1 * 27742317777372353535851937790883648493 + Ecc.Spec.Ed25519.L) :
    sum % Ecc.Spec.Ed25519.L = x * 2 ^ 256 % Ecc.Spec.Ed25519.L := by
  have hd := Nat.mod_add_div product (2 ^ 252)
  rw [← hP0, ← hP1] at hd
  have h1 : sum + product = Ecc.Spec.Ed25519.L * (P1 + 1) := by
    rw [L_eq] at hsum ⊢; omega
  have h2 : x * 2 ^ 256 + product = Ecc.Spec.Ed25519.L * (16 * x) := by
    rw [hprod, L_eq]; ring
  apply Nat.ModEq.add_right_cancel' product
  show (sum + product) % _ = (x * 2 ^ 256 + product) % _
  rw [h1, h2, Nat.mul_mod_right, Nat.mul_mod_right]

set_option exponentiation.threshold 400 in
/-- `to_scalar`: the scalar of a value below `L`, which the folds bring to Montgomery form. -/
theorem to_scalar_spec (x : Array Std.U64 4#usize) (hx : val x < Ecc.Spec.Ed25519.L) :
    scalar.to_scalar x ⦃ s => SRepr s (val x) ⦄ := by
  unfold scalar.to_scalar scalar.montgomery_form ecc_field.element.Fe.from_montgomery_form
  have hLv : Ecc.Spec.Ed25519.L < 2 ^ 253 := by rw [L_eq]; norm_num
  have hL252 : 2 ^ 252 < Ecc.Spec.Ed25519.L := by rw [L_eq]; norm_num
  step with mul_c_spec 6#usize x (by simp) as ⟨a, ha⟩
  rw [Cnat_lit] at ha
  step with times_16_spec (K := 6#usize) a (by
      simp only [show (6#usize).val = 6 from rfl, Nat.reduceMul, Nat.reduceSub]; omega)
    as ⟨product, hprod⟩
  rw [ha] at hprod
  step with above_252_spec 3#usize product (by simp) as ⟨a1, ha1⟩
  have hP1 : val a1 = val product / 2 ^ 252 := by
    rw [ha1]; exact Nat.mod_eq_of_lt (by norm_num; omega)
  step with mul_c_spec 5#usize a1 (by simp) as ⟨folded, hfold⟩
  rw [Cnat_lit] at hfold
  have hF : val folded < 2 ^ 256 := by rw [hfold, hP1]; omega
  step with L5_spec as ⟨l5, hl5⟩
  step with add_spec (N := 5#usize) folded l5 (by
      simp only [show (5#usize).val = 5 from rfl, Nat.reduceMul]; omega) as ⟨a3, ha3⟩
  step with below_252_spec product (by simp) as ⟨a4, ha4⟩
  step with sub_spec a3 a4 as ⟨sum, bw, hb1, hb2, hb3⟩
  have hP0 : val a4 < 2 ^ 252 := by rw [ha4]; exact Nat.mod_lt _ (by norm_num)
  have hn : ¬ val a3 < val a4 := by clear hb2; omega
  have hbw : bw.val = 0 := by
    have h1 := fun h => hn (hb3.mp h)
    clear hb2; omega
  -- `2^(64 * 5)` goes before any arithmetic, because the kernel doesn't evaluate it as written.
  rw [hbw, zero_mul, add_zero] at hb2
  step with reduce_259_spec sum (by omega) as ⟨r, hr⟩
  have hmod := montgomery_form_arith (val x) (val product) (val a1) (val a4) (val sum) hprod hP1
    ha4 (by rw [hb2, ha3, hfold, hl5])
  have h := _root_.ecc_field.wasm32.fe_from_montgomery_form_spec orderInst orderM orderM_spec.1 r
  step with h as ⟨f, c, hm, hc, hl, hrep⟩
  apply hrep
  have hlt : val r < val orderM.p := by
    rw [hr, val_orderM]; exact Nat.mod_lt _ (by omega)
  simp only [hlt, ite_true]
  show val x % val orderM.p * _root_.ecc_field.R 4#usize % val orderM.p = val r
  rw [val_orderM, Nat.mod_eq_of_lt hx, hr, hmod,
    show _root_.ecc_field.R 4#usize = 2 ^ 256 by simp [_root_.ecc_field.R]]

end ecc_25519.wasm32.scalar
