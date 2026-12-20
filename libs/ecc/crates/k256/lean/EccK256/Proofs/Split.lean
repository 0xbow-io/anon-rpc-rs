/-
The scalar split of `src/mul.rs` (`split` and `magnitude`), libsecp256k1's rounding by
multiplication and shift.

`(a₁, b₁)` and `(a₂, b₂)` are short vectors with `a_i + b_i λ ≡ 0 (mod n)` and determinant `n`.
With `c₁` and `c₂` the rounded quotients `k b₂ / n` and `−k b₁ / n`, the scalar
`k = r₁ + r₂ λ (mod n)` for `r₁ = k − c₁ a₁ − c₂ a₂` and `r₂ = −c₁ b₁ − c₂ b₂`, both below `2^128`
in magnitude. `mul_shift_384` computes each quotient exactly as the nearest integer to
`k g / 2^384`, and `magnitude` recovers `|r|` and its sign from `r mod n`.
-/
import EccK256.Proofs.Scalar
import EccK256.Proofs.Endomorphism

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccK256.Curve

set_option exponentiation.threshold 600

namespace ecc_k256

/-! ## The product's top bits -/

theorem getD_set' (l : List Std.U64) (i k : Nat) (x : Std.U64) (hi : i < l.length) :
    (l.set i x).getD k 0#u64 = if k = i then x else l.getD k 0#u64 :=
  _root_.ecc_field.getD_set_eq l i k x 0#u64 hi

theorem row_step_int (S W G i2 kw gw c lo c1 A B T : Int) (h : S + c * (A * B) = W + kw * G * A)
    (hs : lo + T * c1 = i2 + kw * gw + c) :
    S + lo * (A * B) + c1 * (A * B * T) = W + i2 * (A * B) + kw * (G + gw * B) * A := by
  linear_combination h + (A * B) * hs

/-- One step of a row, over the limbs already placed. -/
theorem row_step (S W G i2 kw gw c lo c1 a b : Nat)
    (h : S + c * 2^(64*(a+b)) = W + kw * G * 2^(64*a))
    (hs : lo + 2^64 * c1 = i2 + kw * gw + c) :
    S + lo * 2^(64*(a+b)) + c1 * 2^(64*(a+b+1)) =
      W + i2 * 2^(64*(a+b)) + kw * (G + gw * 2^(64*b)) * 2^(64*a) := by
  have e1 : (2:Nat)^(64*(a+b+1)) = 2^(64*(a+b)) * 2^64 := by
    rw [← pow_add, show 64*(a+b+1) = 64*(a+b) + 64 by ring]
  have e2 : (2:Nat)^(64*(a+b)) = 2^(64*a) * 2^(64*b) := by
    rw [← pow_add, show 64*(a+b) = 64*a + 64*b by ring]
  rw [e1]
  rw [e2] at h ⊢
  have := row_step_int S W G i2 kw gw c lo c1 ((2^(64*a) : Nat) : Int) ((2^(64*b) : Nat) : Int)
    ((2^64 : Nat) : Int) (by exact_mod_cast h) (by exact_mod_cast hs)
  exact_mod_cast this

/-- One row of the schoolbook product: `k_i g` added at limb `i`, with the carry out. -/
theorem mul_shift_row_spec (k g : Array Std.U64 4#usize) (wide : Array Std.U64 8#usize)
    (i : Std.Usize) (hi : i.val < 4) :
    mul.mul_shift_384_loop0_loop0 k g wide i 0#u64 0#usize ⦃ r =>
      _root_.ecc_field.limbSum r.1.val (i.val + 4) + r.2.val * 2^(64*(i.val + 4)) =
        _root_.ecc_field.limbSum wide.val (i.val + 4) +
          (k.val.getD i.val 0#u64).val * _root_.ecc_field.val g * 2^(64*i.val) ⦄ := by
  unfold mul.mul_shift_384_loop0_loop0
  apply loop.spec_decr_nat
    (fun (x : Array Std.U64 8#usize × Std.U64 × Std.Usize) => 4 - x.2.2.val)
    (fun x => x.2.2.val ≤ 4 ∧
      (∀ m, i.val + x.2.2.val ≤ m → x.1.val.getD m 0#u64 = wide.val.getD m 0#u64) ∧
      _root_.ecc_field.limbSum x.1.val (i.val + x.2.2.val) +
          x.2.1.val * 2^(64*(i.val + x.2.2.val)) =
        _root_.ecc_field.limbSum wide.val (i.val + x.2.2.val) +
          (k.val.getD i.val 0#u64).val * _root_.ecc_field.limbSum g.val x.2.2.val * 2^(64*i.val))
  · rintro ⟨w, c, j⟩ ⟨hj, hsame, hinv⟩
    simp only at hj hsame hinv ⊢
    unfold mul.mul_shift_384_loop0_loop0.body
    rw [limbs_eq]
    split
    · have hj4 : j.val < 4 := by scalar_tac
      have hl : w.val.length = 8 := by simp
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      have b2 := Arith.u64_lt i2
      have b4 := Arith.u64_lt i4
      have b6 := Arith.u64_lt i6
      have bc := Arith.u64_lt c
      have hmul : i4.val * i6.val ≤ (2^64 - 1) * (2^64 - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have e3 : i3.val = i2.val := hi3
      have e5 : i5.val = i4.val := hi5
      have e7 : i7.val = i6.val := hi7
      step as ⟨i8, hi8⟩
      rw [e5, e7] at hi8
      step as ⟨i9, hi9⟩
      step as ⟨i10, hi10⟩
      have e10 : i10.val = c.val := hi10
      step as ⟨s, hs⟩
      step with Arith.cast64 s as ⟨i11, hi11, _⟩
      step as ⟨a, ha⟩
      step as ⟨i12, hi12⟩
      step with Arith.cast64 i12 as ⟨c1, hc1, _⟩
      step as ⟨j1, hj1⟩
      have hsv : s.val = i2.val + i4.val * i6.val + c.val := by omega
      have hslt : s.val < 2^128 := by omega
      have hc1v : i11.val + 2^64 * c1.val = s.val := by
        rw [hc1, hi12, Nat.shiftRight_eq_div_pow, hi11]
        omega
      refine ⟨by omega, ?_, ?_, by omega⟩
      · intro m hm
        rw [ha, Array.set_val_eq, getD_set' _ _ _ _ (by omega), ite_eq_right (by omega)]
        exact hsame m (by omega)
      · have hw2 : i2.val = (wide.val.getD (i.val + j.val) 0#u64).val := by
          rw [hi2, _root_.ecc_field.getElem_eq_getD, hi1, hsame _ (le_refl _)]
        have hk4 : i4.val = (k.val.getD i.val 0#u64).val := by
          rw [hi4, _root_.ecc_field.getElem_eq_getD]
        have hg6 : i6.val = (g.val.getD j.val 0#u64).val := by
          rw [hi6, _root_.ecc_field.getElem_eq_getD]
        rw [hj1, ← Nat.add_assoc, _root_.ecc_field.limbSum_succ, _root_.ecc_field.limbSum_succ,
          _root_.ecc_field.limbSum_succ, ha, Array.set_val_eq, hi1,
          _root_.ecc_field.limbSum_set_lt _ _ _ _ (le_refl _),
          getD_set' _ _ _ _ (by omega), ite_eq_left rfl, ← hw2, ← hk4, ← hg6]
        rw [← hk4] at hinv
        exact row_step _ _ _ _ _ _ _ _ _ _ _ hinv (hc1v.trans hsv)
    · have : j.val = 4 := by scalar_tac
      rw [WP.spec_ok]
      rw [this] at hinv
      exact hinv
  · exact ⟨by simp, fun _ _ => rfl, by simp [_root_.ecc_field.limbSum_zero]⟩

/-- The 512-bit product. -/
theorem mul_shift_product_spec (k g : Array Std.U64 4#usize) :
    mul.mul_shift_384_loop0 k g (Array.repeat 8#usize 0#u64) 0#usize ⦃ r =>
      _root_.ecc_field.val r = _root_.ecc_field.val k * _root_.ecc_field.val g ⦄ := by
  unfold mul.mul_shift_384_loop0
  apply loop.spec_decr_nat (fun (x : Array Std.U64 8#usize × Std.Usize) => 4 - x.2.val)
    (fun x => x.2.val ≤ 4 ∧ _root_.ecc_field.limbSum x.1.val (x.2.val + 4) =
      _root_.ecc_field.limbSum k.val x.2.val * _root_.ecc_field.val g)
  · rintro ⟨w, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold mul.mul_shift_384_loop0.body
    rw [limbs_eq]
    split
    · have hi4 : i.val < 4 := by scalar_tac
      step with mul_shift_row_spec k g w i hi4 as ⟨w1, c, hw1⟩
      have hl : w1.val.length = 8 := by simp
      step as ⟨i1, hi1⟩
      step as ⟨a, ha⟩
      step as ⟨i2, hi2⟩
      refine ⟨by omega, ?_, by omega⟩
      have h4 : i1.val = i.val + 4 := hi1
      rw [hi2, show i.val + 1 + 4 = (i.val + 4) + 1 by ring,
        _root_.ecc_field.limbSum_succ _ (i.val + 4), _root_.ecc_field.limbSum_succ _ i.val, ha, Array.set_val_eq, h4,
        _root_.ecc_field.limbSum_set_lt _ _ _ _ (le_refl _), getD_set' _ _ _ _ (by omega),
        ite_eq_left rfl, hw1, hinv]
      ring
    · have : i.val = 4 := by scalar_tac
      rw [WP.spec_ok]
      rw [this] at hinv
      exact hinv
  · refine ⟨by simp, ?_⟩
    simp [_root_.ecc_field.limbSum, Finset.sum_range_succ]

theorem arr8_val (a : Array Std.U64 8#usize) : _root_.ecc_field.val a =
    _root_.ecc_field.limbSum a.val 5 + (a.val.getD 5 0#u64).val * 2^320 +
      (a.val.getD 6 0#u64).val * 2^384 + (a.val.getD 7 0#u64).val * 2^448 := by
  show _root_.ecc_field.limbSum a.val 8 = _
  rw [_root_.ecc_field.limbSum_succ, _root_.ecc_field.limbSum_succ,
    _root_.ecc_field.limbSum_succ]

/-- **`mul_shift_384` is `k g / 2^384` rounded to the nearest integer**, where that is below
`2^128`. -/
theorem mul_shift_384_spec (k g : Array Std.U64 4#usize)
    (h : _root_.ecc_field.val k * _root_.ecc_field.val g + 2^383 < 2^512) :
    mul.mul_shift_384 k g ⦃ r => _root_.ecc_field.val r =
      (_root_.ecc_field.val k * _root_.ecc_field.val g + 2^383) / 2^384 ⦄ := by
  unfold mul.mul_shift_384
  step with mul_shift_product_spec k g as ⟨w, hw⟩
  rw [← hw] at h ⊢
  have hl : w.val.length = 8 := by simp
  have h5 := _root_.ecc_field.limbSum_lt w.val 5
  rw [arr8_val] at h ⊢
  step as ⟨x5, hx5⟩
  step as ⟨rd, hrd⟩
  step as ⟨x6, hx6⟩
  step as ⟨lo, ca, hca⟩
  step as ⟨x7, hx7⟩
  step as ⟨i3, hi3⟩
  rw [_root_.ecc_field.getElem_eq_getD] at hx5 hx6 hx7
  rw [← hx5, ← hx6, ← hx7] at h ⊢
  have b5 := Arith.u64_lt x5
  have b6 := Arith.u64_lt x6
  have b7 := Arith.u64_lt x7
  have hrdv : rd.val = x5.val / 2^63 := by rw [hrd, Nat.shiftRight_eq_div_pow]
  have hsz := Arith.u64_size
  have hi3v : i3.val ≤ 1 ∧ lo.val + i3.val * 2^64 = x6.val + rd.val := by
    rw [hi3]
    have hm : UScalar.max .U64 = 2^64 - 1 := by scalar_tac
    rw [hm, hsz] at hca
    split at hca <;> obtain ⟨h1, rfl⟩ := hca <;> simp <;> omega
  have hm7 : x7.val + i3.val ≤ U64.max := by
    have : U64.max = 2^64 - 1 := by scalar_tac
    omega
  step as ⟨i4, hi4⟩
  rw [val_make4, hi4, show (0#u64 : Std.U64).val = 0 from rfl]
  omega

theorem to_bool_dec (c : _root_.ct_choice.choice.Choice) :
    _root_.ct_choice.choice.Choice.to_bool c ⦃ b => b = decide (c.val ≠ 0) ⦄ := by
  rw [_root_.ecc_field.choice_to_bool_eq, WP.spec_ok]

/-! ## The lattice -/

/-- `x` represents the integer `z` modulo `n`. -/
def ReprZ (x : FeS) (z : Int) : Prop :=
  ∃ a : Secp256k1.Fn, ReprS x a ∧ (Secp256k1.n : Int) ∣ (a.val : Int) - z

theorem dvd_mod {a b : Nat} {z : Int} (h : a = b % Secp256k1.n)
    (hd : (Secp256k1.n : Int) ∣ (b : Int) - z) : (Secp256k1.n : Int) ∣ (a : Int) - z := by
  rw [h, Int.natCast_mod]
  have h1 : ((b : Int) % Secp256k1.n) - z = (b - z) - Secp256k1.n * (b / Secp256k1.n) := by
    rw [Int.emod_def]; ring
  rw [h1]
  exact dvd_sub hd (dvd_mul_right _ _)

theorem mulZ (x y : FeS) (a b : Int) (hx : ReprZ x a) (hy : ReprZ y b) :
    ecc_field.element.Fe.mul field.ScalarField.Insts.Ecc_fieldElementFieldParams4 x y
      ⦃ z => ReprZ z (a * b) ⦄ := by
  obtain ⟨u, hu, hua⟩ := hx
  obtain ⟨v, hv, hvb⟩ := hy
  apply spec_mono (mulS x y u v hu hv)
  intro z hz
  refine ⟨_, hz, dvd_mod (_root_.ecc_field.fp_mul_val u v) ?_⟩
  push_cast
  rw [show (u.val : Int) * v.val - a * b = (u.val - a) * v.val + a * (v.val - b) by ring]
  exact dvd_add (Dvd.dvd.mul_right hua _) (Dvd.dvd.mul_left hvb _)

theorem addZ (x y : FeS) (a b : Int) (hx : ReprZ x a) (hy : ReprZ y b) :
    ecc_field.element.Fe.add field.ScalarField.Insts.Ecc_fieldElementFieldParams4 x y
      ⦃ z => ReprZ z (a + b) ⦄ := by
  obtain ⟨u, hu, hua⟩ := hx
  obtain ⟨v, hv, hvb⟩ := hy
  apply spec_mono (addS x y u v hu hv)
  intro z hz
  refine ⟨_, hz, dvd_mod (_root_.ecc_field.fp_add_val u v) ?_⟩
  push_cast
  rw [show (u.val : Int) + v.val - (a + b) = (u.val - a) + (v.val - b) by ring]
  exact dvd_add hua hvb

theorem subZ (x y : FeS) (a b : Int) (hx : ReprZ x a) (hy : ReprZ y b) :
    ecc_field.element.Fe.sub field.ScalarField.Insts.Ecc_fieldElementFieldParams4 x y
      ⦃ z => ReprZ z (a - b) ⦄ := by
  obtain ⟨u, hu, hua⟩ := hx
  obtain ⟨v, hv, hvb⟩ := hy
  apply spec_mono (subS x y u v hu hv)
  intro z hz
  refine ⟨_, hz, dvd_mod (_root_.ecc_field.fp_sub_val u v) ?_⟩
  have hlt := v.isLt
  rw [Nat.cast_add]
  have h1 : (Secp256k1.n : Int) ∣ (((Secp256k1.n - v.val) % Secp256k1.n : Nat) : Int) - -b := by
    refine dvd_mod rfl ?_
    rw [Nat.cast_sub hlt.le, show (Secp256k1.n : Int) - v.val - -b = Secp256k1.n - (v.val - b) by ring]
    exact dvd_sub (dvd_refl _) hvb
  rw [show (u.val : Int) + (((Secp256k1.n - v.val) % Secp256k1.n : Nat) : Int) - (a - b) =
    (u.val - a) + (((Secp256k1.n - v.val) % Secp256k1.n : Nat) - -b) by ring]
  exact dvd_add hua h1

theorem constZ (value : Array Std.U64 4#usize) (z : Int)
    (hval : _root_.ecc_field.val value < Secp256k1.n)
    (hz : (Secp256k1.n : Int) ∣ (_root_.ecc_field.val value : Int) - z) :
    ecc_field.element.Fe.from_canonical_const
      field.ScalarField.Insts.Ecc_fieldElementFieldParams4 value ⦃ x => ReprZ x z ⦄ := by
  apply spec_mono (fromConstS value hval)
  intro x hx
  exact ⟨_, hx, dvd_mod rfl hz⟩

/-- The first vector, `(a₁, b₁)`, with `b₁ = −mb1`. -/
def a1 : Nat := 0x3086d221a7d46bcde86c90e49284eb15
def mb1 : Nat := 0xe4437ed6010e88286f547fa90abfe4c3
/-- The second vector, `(a₂, b₂)`, with `b₂ = a₁`. -/
def a2 : Nat := 0x114ca50f7a8e2f3f657c1108d9d44cfd8

theorem MINUS_B1_spec : mul.MINUS_B1 ⦃ x => ReprZ x mb1 ⦄ := by
  unfold mul.MINUS_B1
  apply constZ <;> rw [val_make4] <;> decide +kernel

theorem MINUS_B2_spec : mul.MINUS_B2 ⦃ x => ReprZ x (-a1) ⦄ := by
  unfold mul.MINUS_B2
  apply constZ <;> rw [val_make4] <;> decide +kernel

theorem LAMBDA_spec : mul.LAMBDA ⦃ x => ReprZ x lam ⦄ := by
  unfold mul.LAMBDA
  apply constZ <;> rw [val_make4] <;> decide +kernel

theorem val_G1 : _root_.ecc_field.val mul.G1 =
    0x3086d221a7d46bcde86c90e49284eb153daa8a1471e8ca7fe893209a45dbb031 := by
  unfold mul.G1; rw [val_make4]; decide +kernel

theorem val_G2 : _root_.ecc_field.val mul.G2 =
    0xe4437ed6010e88286f547fa90abfe4c4221208ac9df506c61571b4ae8ac47f71 := by
  unfold mul.G2; rw [val_make4]; decide +kernel

theorem n_val : Secp256k1.n =
    0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141 := rfl

/-- A pair of integers that splits `k`: `k ≡ z₁ + z₂ λ (mod n)`, both below `2^128` in
magnitude. -/
def SplitOf (k : Nat) (z1 z2 : Int) : Prop :=
  (Secp256k1.n : Int) ∣ k - (z1 + z2 * lam) ∧ z1.natAbs < 2^128 ∧ z2.natAbs < 2^128

/-- Rounding `k g / 2^384` for both vectors leaves a short remainder. -/
theorem split_bounds (k : Nat) (hk : k < Secp256k1.n) :
    let c1 := (k * _root_.ecc_field.val mul.G1 + 2^383) / 2^384
    let c2 := (k * _root_.ecc_field.val mul.G2 + 2^383) / 2^384
    c1 < Secp256k1.n ∧ c2 < Secp256k1.n ∧
      ((k : Int) - c1 * a1 - c2 * a2).natAbs < 2^128 ∧
      ((c1 : Int) * mb1 - c2 * a1).natAbs < 2^128 := by
  intro c1 c2
  have h1 : c1 = (k * _root_.ecc_field.val mul.G1 + 2^383) / 2^384 := rfl
  have h2 : c2 = (k * _root_.ecc_field.val mul.G2 + 2^383) / 2^384 := rfl
  clear_value c1 c2
  rw [val_G1] at h1
  rw [val_G2] at h2
  rw [n_val] at hk ⊢
  unfold a1 a2 mb1
  omega

theorem small_product (k : Nat) (hk : k < Secp256k1.n) (g : Nat) (hg : g < 2^256 - 2^128) :
    k * g + 2^383 < 2^512 := by
  have h : k ≤ 2^256 := by rw [n_val] at hk; omega
  have := Nat.mul_le_mul h (Nat.le_of_lt hg)
  omega

/-- **`split` writes the scalar as `r₁ + r₂ λ` with both halves below `2^128` in magnitude.** -/
theorem split_spec (k : FeS) (d : Secp256k1.Fn) (hk : ReprS k d) :
    mul.split k ⦃ r => ∃ z1 z2 : Int, SplitOf d.val z1 z2 ∧ ReprZ r.1 z1 ∧ ReprZ r.2 z2 ⦄ := by
  unfold mul.split
  step with to_canonicalS k d hk as ⟨v, hv⟩
  have hd : d.val < Secp256k1.n := d.isLt
  obtain ⟨hc1, hc2, hb1, hb2⟩ := split_bounds d.val hd
  rw [← hv] at hc1 hc2 hb1 hb2
  step with mul_shift_384_spec v mul.G1 (by rw [val_G1, hv]; exact small_product _ hd _ (by norm_num)) as ⟨x1, hx1⟩
  step with from_canonicalS x1 as ⟨c1, bl1, hm1, hi1, hr1⟩
  step with mul_shift_384_spec v mul.G2 (by rw [val_G2, hv]; exact small_product _ hd _ (by norm_num)) as ⟨x2, hx2⟩
  step with from_canonicalS x2 as ⟨c2, bl2, hm2, hi2, hr2⟩
  rw [← hx1] at hc1 hb1 hb2
  rw [← hx2] at hc2 hb1 hb2
  rw [ite_eq_left hc1] at hr1
  rw [ite_eq_left hc2] at hr2
  have z1 : ReprZ c1 (_root_.ecc_field.val x1) :=
    ⟨_, hr1, dvd_mod rfl (by rw [sub_self]; exact dvd_zero _)⟩
  have z2 : ReprZ c2 (_root_.ecc_field.val x2) :=
    ⟨_, hr2, dvd_mod rfl (by rw [sub_self]; exact dvd_zero _)⟩
  have zk : ReprZ k d.val := ⟨_, hk, by rw [sub_self]; exact dvd_zero _⟩
  step with to_bool_dec bl1 as ⟨b, hb⟩
  step as ⟨_⟩
  step with to_bool_dec bl2 as ⟨b', hb'⟩
  step as ⟨_⟩
  step with MINUS_B1_spec as ⟨f, hf⟩
  step with mulZ c1 f _ _ z1 hf as ⟨f1, hf1⟩
  step with MINUS_B2_spec as ⟨f2, hf2⟩
  step with mulZ c2 f2 _ _ z2 hf2 as ⟨f3, hf3⟩
  step with addZ f1 f3 _ _ hf1 hf3 as ⟨r2, hr2'⟩
  step with LAMBDA_spec as ⟨f4, hf4⟩
  step with mulZ r2 f4 _ _ hr2' hf4 as ⟨f5, hf5⟩
  step with subZ k f5 _ _ zk hf5 as ⟨r1, hr1'⟩
  rw [hv] at hb1
  generalize _root_.ecc_field.val x1 = u at *
  generalize _root_.ecc_field.val x2 = w at *
  have hl1 : (Secp256k1.n : Int) ∣ (a1 : Int) - mb1 * lam := by decide +kernel
  have hl2 : (Secp256k1.n : Int) ∣ (a2 : Int) + a1 * lam := by decide +kernel
  refine ⟨(d.val : Int) - u * a1 - w * a2, (u : Int) * mb1 - w * a1, ⟨?_, hb1, hb2⟩, ?_, ?_⟩
  · rw [show (d.val : Int) - (d.val - u * a1 - w * a2 + (u * mb1 - w * a1) * lam) =
      u * (a1 - mb1 * lam) + w * (a2 + a1 * lam) by ring]
    exact dvd_add (Dvd.dvd.mul_left hl1 _) (Dvd.dvd.mul_left hl2 _)
  · obtain ⟨a, ha, hz⟩ := hr1'
    refine ⟨a, ha, ?_⟩
    rw [show (a.val : Int) - (d.val - u * a1 - w * a2) =
      (a.val - (d.val - (u * mb1 + w * -a1) * lam)) + (u * (a1 - mb1 * lam) + w * (a2 + a1 * lam))
      by ring]
    exact dvd_add hz (dvd_add (Dvd.dvd.mul_left hl1 _) (Dvd.dvd.mul_left hl2 _))
  · rw [show (u : Int) * mb1 - w * a1 = u * mb1 + w * -a1 by ring]
    exact hr2'

/-- The residue of a short integer. -/
theorem short_residue (A : Nat) (z : Int) (hlt : A < Secp256k1.n)
    (hd : (Secp256k1.n : Int) ∣ (A : Int) - z) (hz : z.natAbs < 2^128) :
    (A : Int) = if z < 0 then z + Secp256k1.n else z := by
  obtain ⟨q, hq⟩ := hd
  rw [n_val] at *
  split <;> omega

theorem short_high (A : Nat) (z : Int) (h : (A : Int) = if z < 0 then z + Secp256k1.n else z)
    (hz : z.natAbs < 2^128) : Secp256k1.n / 2 < A ↔ z < 0 := by
  rw [n_val] at *
  split at h <;> omega

/-- **`magnitude` recovers a short integer's absolute value and sign from its residue.** -/
theorem magnitude_spec (r : FeS) (z : Int) (hr : ReprZ r z) (hz : z.natAbs < 2^128) :
    mul.magnitude r ⦃ m => _root_.ecc_field.val m.1 = z.natAbs ∧ _root_.ecc_field.IsMask m.2 ∧
      (m.2.val ≠ 0 ↔ z < 0) ⦄ := by
  obtain ⟨a, ha, hd⟩ := hr
  have hlt : a.val < Secp256k1.n := a.isLt
  have hav := short_residue a.val z hlt hd hz
  unfold mul.magnitude
  step with to_canonicalS r a ha as ⟨v, hv⟩
  step with is_high_spec v as ⟨c, hc, hci⟩
  step with negS r a ha as ⟨f, hf⟩
  step with selectS r f a (-a) ha hf c hc as ⟨f1, hf1⟩
  step with to_canonicalS f1 _ hf1 as ⟨w, hw⟩
  have hsign : c.val ≠ 0 ↔ z < 0 := by
    rw [hci, hv]
    exact short_high a.val z hav hz
  have hwv : _root_.ecc_field.val w = z.natAbs := by
    rw [hw]
    by_cases h : c.val = 0
    · rw [ite_eq_left h]
      rw [ite_eq_right (fun hh => hsign.mpr hh h)] at hav
      omega
    · rw [ite_eq_right h, _root_.ecc_field.fp_neg_val]
      rw [ite_eq_left (hsign.mp h)] at hav
      have := hsign.mp h
      have e : Secp256k1.n - a.val = z.natAbs := by omega
      rw [e]
      exact Nat.mod_eq_of_lt (by rw [n_val]; omega)
  obtain ⟨l0, l1, l2, l3, hl⟩ := arr4_cases w
  have hsum := hwv
  rw [hl, val_make4] at hsum
  step as ⟨i, hi⟩
  have h2 : i = 0#u64 := by
    rw [hi]; apply UScalar.eq_of_val_eq; simp only [hl]
    show l2.val = 0
    omega
  step as ⟨_⟩
  step as ⟨i1, hi1⟩
  have h3 : i1 = 0#u64 := by
    rw [hi1]; apply UScalar.eq_of_val_eq; simp only [hl]
    show l3.val = 0
    omega
  step as ⟨_⟩
  exact ⟨hwv, hc, hsign⟩

end ecc_k256
