/-
secp256k1's base field `F_p` (`src/base_field.rs`) against the specification's `Fp Secp256k1.p`.

`ReprB x e` says that the element `x` stands for `e`: its limbs keep the bounds that every
operation takes and returns (`Tight`), and their value is `e` modulo `p`. That value need not be
below `p`, so comparisons and encodings reduce it first. `ReprU` is the same for an `Unreduced` sum or
difference, whose limbs are inside a multiplication's bounds. Every operation the crate calls is
the specification's operation on the elements its operands stand for.
-/
import EccK256.Proofs.Mul52
import EccK256.Proofs.Reduce52
import EccField.Proofs.SafegcdBound

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccK256.Curve

namespace ecc_k256
open Arith

/-- A computation that meets a postcondition returns normally: a `Result` is a value, a failure
or divergence, and only a value meets one. -/
theorem eq_ok_of_spec {α : Type} {m : Result α} {post : α → Prop} (h : m ⦃ v => post v ⦄) :
    ∃ v, m = ok v ∧ post v := by
  cases m with
  | ret v => exact ⟨v, rfl, (spec_ok v).mp h⟩
  | vis i k => exact ((spec_vis i k).mp h).elim
  | div => exact (spec_div.mp h).elim

/-- A base-field element of the extracted code. -/
abbrev FeB := base_field.FieldElement

/-- The element `x` stands for `e ∈ F_p`. -/
def ReprB (x : base_field.FieldElement) (e : Secp256k1.Fp) : Prop :=
  Tight x.n ∧ ((val52 x.n : Nat) : Z) = toZ e

/-- The unreduced sum or difference `x` stands for `e ∈ F_p`. -/
def ReprU (x : base_field.Unreduced) (e : Secp256k1.Fp) : Prop :=
  Loose (base_field.FieldElement.n x) ∧ ((val52 (base_field.FieldElement.n x) : Nat) : Z) = toZ e

theorem ReprB.toU {x : base_field.FieldElement} {e : Secp256k1.Fp} (h : ReprB x e) : ReprU x e :=
  ⟨tight_loose h.1, h.2⟩

theorem toZ_val (e : Secp256k1.curve.F) : ((e.val : Nat) : Z) = toZ e := rfl

/-- The canonical value of an element is the specification's. -/
theorem ReprB.mod_eq {x : base_field.FieldElement} {e : Secp256k1.Fp} (h : ReprB x e) :
    val52 x.n % Secp256k1.p = e.val := by
  have h1 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (h.2.trans (toZ_val e).symm)
  rw [h1]
  exact Nat.mod_eq_of_lt e.isLt

/-! ## Multiplication -/

theorem mulU (x y : base_field.FieldElement) (a b : Secp256k1.Fp) (hx : ReprU x a)
    (hy : ReprU y b) : base_field.FieldElement.mul x y ⦃ z => ReprB z (a * b) ⦄ := by
  apply spec_mono (mul_limbs x y hx.1 hy.1)
  rintro z ⟨ht, hc⟩
  refine ⟨ht, ?_⟩
  rw [hc, Nat.cast_mul]
  erw [toZ_mul]
  rw [← hx.2, ← hy.2]

theorem mul_spec (x y : FeB) (a b : Secp256k1.Fp) (hx : ReprB x a) (hy : ReprB y b) :
    base_field.FieldElement.mul x y ⦃ z => ReprB z (a * b) ⦄ := mulU x y a b hx.toU hy.toU

/-- `Unreduced::mul` by an element. -/
theorem mulUB (x : base_field.Unreduced) (y : FeB) (a b : Secp256k1.Fp) (hx : ReprU x a)
    (hy : ReprB y b) : base_field.Unreduced.mul x y ⦃ z => ReprB z (a * b) ⦄ :=
  mulU x y a b hx hy.toU

/-- `Unreduced::mul_unreduced`. -/
theorem mulUU (x y : base_field.Unreduced) (a b : Secp256k1.Fp) (hx : ReprU x a)
    (hy : ReprU y b) : base_field.Unreduced.mul_unreduced x y ⦃ z => ReprB z (a * b) ⦄ :=
  mulU x y a b hx hy

theorem square_spec (x : FeB) (a : Secp256k1.Fp) (hx : ReprB x a) :
    base_field.FieldElement.square x ⦃ z => ReprB z (a * a) ⦄ := by
  apply spec_mono (square_limbs x (tight_loose hx.1))
  rintro z ⟨ht, hc⟩
  refine ⟨ht, ?_⟩
  rw [hc, Nat.cast_mul]
  erw [toZ_mul]
  rw [← hx.2]

/-! ## Sums and differences -/

theorem sum_limbs_spec (x y : FeB) (a b : Secp256k1.Fp) (hx : ReprB x a) (hy : ReprB y b) :
    base_field.FieldElement.sum_limbs x y ⦃ r =>
      Bounded (2^53) (2^50) r ∧ ((val52 r : Nat) : Z) = toZ (a + b) ⦄ := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨x0, x1, x2, x3, x4, hxn⟩ := arr5_cases x.n
  obtain ⟨y0, y1, y2, y3, y4, hyn⟩ := arr5_cases y.n
  rw [hxn] at hx1 hx2
  rw [hyn] at hy1 hy2
  obtain ⟨a0, a1, a2, a3, a4⟩ := (bounded_make5 _ _ _ _ _ _ _).mp hx1
  obtain ⟨b0, b1, b2, b3, b4⟩ := (bounded_make5 _ _ _ _ _ _ _).mp hy1
  unfold base_field.FieldElement.sum_limbs
  rw [hxn, hyn]
  simp only [index_make5_0, index_make5_1, index_make5_2, index_make5_3, index_make5_4, bind_ok]
  step with add64 a0 b0 (by norm_num) as ⟨z0, h0, c0⟩
  step with add64 a1 b1 (by norm_num) as ⟨z1, h1, c1⟩
  step with add64 a2 b2 (by norm_num) as ⟨z2, h2, c2⟩
  step with add64 a3 b3 (by norm_num) as ⟨z3, h3, c3⟩
  step with add64 a4 b4 (by norm_num) as ⟨z4, h4, c4⟩
  refine ⟨(bounded_make5 _ _ _ _ _ _ _).mpr
    ⟨by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
  erw [toZ_add]
  rw [← hx2, ← hy2, ← Nat.cast_add]
  congr 1
  simp only [val52_make5]
  omega

theorem P4_eq : base_field.P4 ⦃ r => r = Array.make 5#usize [18014381329608892#u64,
    18014398509481980#u64, 18014398509481980#u64, 18014398509481980#u64,
    1125899906842620#u64] ⦄ := by
  unfold base_field.P4
  rw [P_eq]
  simp only [index_make5_0, index_make5_1, index_make5_2, index_make5_3, index_make5_4, bind_ok]
  step as ⟨z0, h0⟩
  step as ⟨z1, h1⟩
  step as ⟨z2, h2⟩
  step as ⟨z3, h3⟩
  step as ⟨z4, h4⟩
  have e0 : z0 = 18014381329608892#u64 := UScalar.eq_of_val_eq (by rw [h0]; rfl)
  have e1 : z1 = 18014398509481980#u64 := UScalar.eq_of_val_eq (by rw [h1]; rfl)
  have e2 : z2 = 18014398509481980#u64 := UScalar.eq_of_val_eq (by rw [h2]; rfl)
  have e3 : z3 = 18014398509481980#u64 := UScalar.eq_of_val_eq (by rw [h3]; rfl)
  have e4 : z4 = 1125899906842620#u64 := UScalar.eq_of_val_eq (by rw [h4]; rfl)
  rw [e0, e1, e2, e3, e4]

/-- `x + (c − y)` for a constant limb `c` at least `y`. -/
theorem diff_limb {x y c : Std.U64} {A C : Nat} (hx : x.val < A) (hc : c.val = C) (hy : y.val ≤ C)
    (h : A + C ≤ 2^64) :
    (do let d ← c - y; x + d) ⦃ z => z.val + y.val = x.val + C ∧ z.val < A + C ⦄ := by
  step as ⟨d, hd⟩
  step as ⟨z, hz⟩
  omega

theorem difference_limbs_spec (x y : FeB) (a b : Secp256k1.Fp) (hx : ReprB x a) (hy : ReprB y b) :
    base_field.FieldElement.difference_limbs x y ⦃ r =>
      Bounded (2^55) (2^51) r ∧ ((val52 r : Nat) : Z) = toZ (a - b) ⦄ := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨x0, x1, x2, x3, x4, hxn⟩ := arr5_cases x.n
  obtain ⟨y0, y1, y2, y3, y4, hyn⟩ := arr5_cases y.n
  rw [hxn] at hx1 hx2
  rw [hyn] at hy1 hy2
  obtain ⟨a0, a1, a2, a3, a4⟩ := (bounded_make5 _ _ _ _ _ _ _).mp hx1
  obtain ⟨b0, b1, b2, b3, b4⟩ := (bounded_make5 _ _ _ _ _ _ _).mp hy1
  unfold base_field.FieldElement.difference_limbs
  rw [hxn, hyn]
  simp only [index_make5_0, index_make5_1, index_make5_2, index_make5_3, index_make5_4, bind_ok]
  step with P4_eq as ⟨q, hq⟩
  rw [hq]
  simp only [index_make5_0, index_make5_1, index_make5_2, index_make5_3, index_make5_4, bind_ok]
  step as ⟨d0, e0⟩
  step as ⟨z0, h0⟩
  step as ⟨d1, e1⟩
  step as ⟨z1, h1⟩
  step as ⟨d2, e2⟩
  step as ⟨z2, h2⟩
  step as ⟨d3, e3⟩
  step as ⟨z3, h3⟩
  step as ⟨d4, e4⟩
  step as ⟨z4, h4⟩
  refine ⟨(bounded_make5 _ _ _ _ _ _ _).mpr
    ⟨by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
  erw [toZ_sub]
  rw [← hx2, ← hy2, eq_sub_iff_add_eq, ← Nat.cast_add]
  have h : val52 (Array.make 5#usize [z0, z1, z2, z3, z4]) +
      val52 (Array.make 5#usize [y0, y1, y2, y3, y4]) =
      val52 (Array.make 5#usize [x0, x1, x2, x3, x4]) + 4 * Secp256k1.p := by
    simp only [val52_make5]
    rw [p_eq]
    omega
  rw [h, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]

theorem addB (x y : FeB) (a b : Secp256k1.Fp) (hx : ReprB x a) (hy : ReprB y b) :
    base_field.FieldElement.add x y ⦃ z => ReprB z (a + b) ⦄ := by
  unfold base_field.FieldElement.add
  step with sum_limbs_spec x y a b hx hy as ⟨t, ht, hv⟩
  obtain ⟨t0, t1, t2, t3, t4⟩ := ht
  apply spec_mono (weak_cong t ⟨by omega, by omega, by omega, by omega, by omega⟩)
  exact fun r hr => ⟨hr.1, hr.2.trans hv⟩

theorem subB (x y : FeB) (a b : Secp256k1.Fp) (hx : ReprB x a) (hy : ReprB y b) :
    base_field.FieldElement.sub x y ⦃ z => ReprB z (a - b) ⦄ := by
  unfold base_field.FieldElement.sub
  step with difference_limbs_spec x y a b hx hy as ⟨t, ht, hv⟩
  obtain ⟨t0, t1, t2, t3, t4⟩ := ht
  apply spec_mono (weak_cong t ⟨by omega, by omega, by omega, by omega, by omega⟩)
  exact fun r hr => ⟨hr.1, hr.2.trans hv⟩

theorem addU (x y : FeB) (a b : Secp256k1.Fp) (hx : ReprB x a) (hy : ReprB y b) :
    base_field.FieldElement.add_unreduced x y ⦃ z => ReprU z (a + b) ⦄ := by
  unfold base_field.FieldElement.add_unreduced
  step with sum_limbs_spec x y a b hx hy as ⟨t, ht, hv⟩
  obtain ⟨t0, t1, t2, t3, t4⟩ := ht
  exact ⟨⟨by show limb t 0 < _; omega, by show limb t 1 < _; omega, by show limb t 2 < _; omega,
    by show limb t 3 < _; omega, by show limb t 4 < _; omega⟩, hv⟩

theorem subU (x y : FeB) (a b : Secp256k1.Fp) (hx : ReprB x a) (hy : ReprB y b) :
    base_field.FieldElement.sub_unreduced x y ⦃ z => ReprU z (a - b) ⦄ := by
  unfold base_field.FieldElement.sub_unreduced
  step with difference_limbs_spec x y a b hx hy as ⟨t, ht, hv⟩
  obtain ⟨t0, t1, t2, t3, t4⟩ := ht
  exact ⟨⟨by show limb t 0 < _; omega, by show limb t 1 < _; omega, by show limb t 2 < _; omega,
    by show limb t 3 < _; omega, by show limb t 4 < _; omega⟩, hv⟩

theorem doubleB (x : FeB) (a : Secp256k1.Fp) (hx : ReprB x a) :
    base_field.FieldElement.double x ⦃ z => ReprB z (a + a) ⦄ := by
  unfold base_field.FieldElement.double
  exact addB x x a a hx hx

theorem zeroB : ReprB base_field.FieldElement.ZERO 0 := by
  unfold base_field.FieldElement.ZERO
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  any_goals (unfold limb; simp)
  erw [toZ_zero]
  simp [val52, limb]

theorem oneB : ReprB base_field.FieldElement.ONE 1 := by
  unfold base_field.FieldElement.ONE
  refine ⟨(bounded_make5 _ _ _ _ _ _ _).mpr ⟨by simp, by simp, by simp, by simp, by simp⟩, ?_⟩
  show _ = toZ (Fp.ofNat 1 : Secp256k1.curve.F)
  rw [toZ_ofNat, val52_make5]
  simp

theorem negB (x : FeB) (a : Secp256k1.Fp) (hx : ReprB x a) :
    base_field.FieldElement.neg x ⦃ z => ReprB z (-a) ⦄ := by
  unfold base_field.FieldElement.neg
  apply spec_mono (subB _ x 0 a zeroB hx)
  rintro z ⟨h1, h2⟩
  refine ⟨h1, h2.trans ?_⟩
  erw [toZ_sub, toZ_zero, toZ_neg, zero_sub]

/-- `mul_small k` is the product by `k < 2^12`. -/
theorem mul_smallB (x : FeB) (a : Secp256k1.Fp) (k : Std.U16) (hk : k.val < 2^12)
    (hx : ReprB x a) :
    base_field.FieldElement.mul_small x k ⦃ z => ReprB z (Fp.ofNat k.val * a) ⦄ := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨x0, x1, x2, x3, x4, hxn⟩ := arr5_cases x.n
  rw [hxn] at hx1 hx2
  obtain ⟨a0, a1, a2, a3, a4⟩ := (bounded_make5 _ _ _ _ _ _ _).mp hx1
  unfold base_field.FieldElement.mul_small
  step as ⟨l, hl⟩
  have hl' : l.val = 4096 := by rw [hl]; simp [U16.size, U16.numBits]
  step
  rw [hxn]
  simp only [index_make5_0, index_make5_1, index_make5_2, index_make5_3, index_make5_4, bind_ok,
    lift]
  have hk1 : (UScalar.cast .U64 k : Std.U64).val = k.val := by simp
  have hp (y : Std.U64) (hy : y.val < 2^52) : y.val * k.val ≤ (2^52 - 1) * (2^12 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have p0 := hp x0 a0; have p1 := hp x1 a1; have p2 := hp x2 a2; have p3 := hp x3 a3
  have p4 : x4.val * k.val ≤ (2^49 - 1) * (2^12 - 1) := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨z0, h0⟩
  step as ⟨z1, h1⟩
  step as ⟨z2, h2⟩
  step as ⟨z3, h3⟩
  step as ⟨z4, h4⟩
  rw [hk1] at h0 h1 h2 h3 h4
  apply spec_mono (weak_cong _ ((bounded_make5 _ _ _ _ _ _ _).mpr
    ⟨by omega, by omega, by omega, by omega, by omega⟩))
  rintro r ⟨hr, hc⟩
  refine ⟨hr, hc.trans ?_⟩
  erw [toZ_mul, toZ_ofNat]
  rw [← hx2, ← Nat.cast_mul]
  congr 1
  simp only [val52_make5]
  rw [h0, h1, h2, h3, h4]
  ring

/-! ## Powers -/

theorem toZ_pow (a : Secp256k1.curve.F) (n : Nat) : toZ (Fp.pow a n) = toZ a ^ n := by
  unfold EccK256.Curve.toZ
  rw [_root_.ecc_field.fp_pow_val]
  show ((a.val ^ n % Secp256k1.p : Nat) : Z) = _
  rw [ZMod.natCast_mod, Nat.cast_pow]

theorem pow_mul_pow (a : Secp256k1.curve.F) (m n : Nat) :
    Fp.pow a m * Fp.pow a n = Fp.pow a (m + n) := by
  apply toZ_injective
  rw [toZ_mul, toZ_pow, toZ_pow, toZ_pow, pow_add]

theorem pow_one' (a : Secp256k1.curve.F) : Fp.pow a 1 = a := by
  apply toZ_injective
  rw [toZ_pow, pow_one]

/-- `square_times k` squares `k` times: from `a^n` to `a^(n 2^k)`. -/
theorem square_times_spec (x : FeB) (a : Secp256k1.Fp) (n : Nat) (hx : ReprB x (Fp.pow a n))
    (k : Std.U32) :
    base_field.FieldElement.square_times x k ⦃ z => ReprB z (Fp.pow a (n * 2^k.val)) ⦄ := by
  unfold base_field.FieldElement.square_times base_field.FieldElement.square_times_loop
  apply loop.spec_decr_nat (fun (y : FeB × Std.U32) => k.val - y.2.val)
    (fun y => y.2.val ≤ k.val ∧ ReprB y.1 (Fp.pow a (n * 2^y.2.val)))
  · rintro ⟨y, i⟩ ⟨hi, hy⟩
    simp only at hi hy ⊢
    unfold base_field.FieldElement.square_times_loop.body
    split
    · step with square_spec _ _ hy as ⟨y', hy'⟩
      step as ⟨i', hi'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have e := pow_mul_pow a (n * 2^i.val) (n * 2^i.val)
      rw [hi', show n * 2^(i.val + 1) = n * 2^i.val + n * 2^i.val by rw [pow_succ]; ring]
      exact e ▸ hy'
    · have : i.val = k.val := by scalar_tac
      rw [WP.spec_ok, ← this]
      exact hy
  · exact ⟨by simp, by simpa using hx⟩

theorem square_times_mul_spec (x y : FeB) (a : Secp256k1.Fp) (n m : Nat)
    (hx : ReprB x (Fp.pow a n)) (k : Std.U32) (hy : ReprB y (Fp.pow a m)) :
    base_field.FieldElement.square_times_mul x k y
      ⦃ z => ReprB z (Fp.pow a (n * 2^k.val + m)) ⦄ := by
  unfold base_field.FieldElement.square_times_mul
  step with square_times_spec x a n hx k as ⟨s, hs⟩
  apply spec_mono (mul_spec _ _ _ _ hs hy)
  intro z hz
  have e := pow_mul_pow a (n * 2^k.val) m
  exact e ▸ hz

/-- The chain's three powers: `2^223 − 1`, `2^22 − 1` and `3`. -/
theorem chain_223_spec (x : FeB) (a : Secp256k1.Fp) (hx : ReprB x a) :
    base_field.FieldElement.chain_223 x ⦃ r => ReprB r.1 (Fp.pow a (2^223 - 1)) ∧
      ReprB r.2.1 (Fp.pow a (2^22 - 1)) ∧ ReprB r.2.2 (Fp.pow a 3) ⦄ := by
  have h1 : ReprB x (Fp.pow a 1) := by
    have e := pow_one' a
    exact e.symm ▸ hx
  unfold base_field.FieldElement.chain_223
  step with square_times_mul_spec _ _ a 1 1 h1 1#u32 h1 as ⟨x2, h2⟩
  step with square_times_mul_spec _ _ a _ 1 h2 1#u32 h1 as ⟨x3, h3⟩
  step with square_times_mul_spec _ _ a _ _ h3 3#u32 h3 as ⟨x6, h6⟩
  step with square_times_mul_spec _ _ a _ _ h6 3#u32 h3 as ⟨x9, h9⟩
  step with square_times_mul_spec _ _ a _ _ h9 2#u32 h2 as ⟨x11, h11⟩
  step with square_times_mul_spec _ _ a _ _ h11 11#u32 h11 as ⟨x22, h22⟩
  step with square_times_mul_spec _ _ a _ _ h22 22#u32 h22 as ⟨x44, h44⟩
  step with square_times_mul_spec _ _ a _ _ h44 44#u32 h44 as ⟨x88, h88⟩
  step with square_times_mul_spec _ _ a _ _ h88 88#u32 h88 as ⟨x176, h176⟩
  step with square_times_mul_spec _ _ a _ _ h176 44#u32 h44 as ⟨x220, h220⟩
  step with square_times_mul_spec _ _ a _ _ h220 3#u32 h3 as ⟨x223, h223⟩
  exact ⟨h223, h22, h2⟩

/-- **`sqrt_candidate` is `a^((p + 1)/4)`**, the specification's candidate root. -/
theorem sqrt_candidate_spec (x : FeB) (a : Secp256k1.Fp) (hx : ReprB x a) :
    base_field.FieldElement.sqrt_candidate x
      ⦃ z => ReprB z (Fp.pow a ((Secp256k1.p + 1) / 4)) ⦄ := by
  unfold base_field.FieldElement.sqrt_candidate
  step with chain_223_spec x a hx as ⟨x223, x22, x2, h223, h22, h2⟩
  step with square_times_mul_spec _ _ a _ _ h223 23#u32 h22 as ⟨t1, ht1⟩
  step with square_times_mul_spec _ _ a _ _ ht1 6#u32 h2 as ⟨t2, ht2⟩
  apply spec_mono (square_times_spec _ a _ ht2 2#u32)
  intro z hz
  have e : (((2^223 - 1) * 2^(23#u32).val + (2^22 - 1)) * 2^(6#u32).val + 3) * 2^(2#u32).val =
    (Secp256k1.p + 1) / 4 := by decide +kernel
  rw [← e]
  exact hz

theorem inv_eq_pow' (a : Secp256k1.curve.F) : Fp.inv a = Fp.pow a (Secp256k1.p - 2) := by
  apply toZ_injective
  rw [toZ_inv, toZ_pow, inv_eq_pow]

/-- `invert_vartime` is the specification's inverse, by Fermat's little theorem. -/
theorem invert_vartimeB (x : FeB) (a : Secp256k1.Fp) (hx : ReprB x a) :
    base_field.FieldElement.invert_vartime x ⦃ z => ReprB z (Fp.inv a) ⦄ := by
  have h1 : ReprB x (Fp.pow a 1) := by
    have e := pow_one' a
    exact e.symm ▸ hx
  unfold base_field.FieldElement.invert_vartime
  step with chain_223_spec x a hx as ⟨x223, x22, x2, h223, h22, h2⟩
  step with square_times_mul_spec _ _ a _ _ h223 23#u32 h22 as ⟨t1, ht1⟩
  step with square_times_mul_spec _ _ a _ _ ht1 5#u32 h1 as ⟨t2, ht2⟩
  step with square_times_mul_spec _ _ a _ _ ht2 3#u32 h2 as ⟨t3, ht3⟩
  apply spec_mono (square_times_mul_spec _ _ a _ _ ht3 2#u32 h1)
  intro z hz
  have e : ((((2^223 - 1) * 2^(23#u32).val + (2^22 - 1)) * 2^(5#u32).val + 1) * 2^(3#u32).val + 3) *
    2^(2#u32).val + 1 = Secp256k1.p - 2 := by decide +kernel
  have e' := inv_eq_pow' a
  have hz' : ReprB z (Fp.pow a (Secp256k1.p - 2)) := by rw [← e]; exact hz
  exact e'.symm ▸ hz'

/-- `P_MODULUS` is a valid modulus of value `p`. -/
theorem base_modulus : ∃ m, field.P_MODULUS = ok m ∧ _root_.ecc_field.Valid m ∧
    _root_.ecc_field.val m.p = Secp256k1.p := by
  have h := _root_.ecc_field.new_spec field.P (by decide) (by decide)
    (by rw [val_P]; decide) (by rw [val_P]; decide) (by rw [val_P]; decide)
  obtain ⟨m, hm, hp, hv⟩ := eq_ok_of_spec h
  refine ⟨m, ?_, hv, by rw [hp, val_P]⟩
  unfold field.P_MODULUS
  exact hm

/-- **`invert` is the specification's inverse**, and zero for zero. -/
theorem invert_spec (x : FeB) (a : Secp256k1.Fp) (hx : ReprB x a) :
    base_field.FieldElement.invert x ⦃ z => ReprB z (Fp.inv a) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := base_modulus
  unfold base_field.FieldElement.invert
  rw [hm, bind_ok]
  step with to_canonical_spec x hx.1 as ⟨v, hvv⟩
  rw [hx.mod_eq] at hvv
  step with _root_.ecc_field.modulus4_invert_spec m hv (hp ▸ EccK256.Primes.p_prime) v
    (by rw [hvv, hp]; exact a.isLt) as ⟨w, hw⟩
  apply spec_mono (from_u64_limbs_spec w)
  rintro z ⟨⟨h0, h1, h2, h3, h4⟩, hz⟩
  refine ⟨⟨h0, h1, h2, h3, by omega⟩, ?_⟩
  rw [hz, hw, hvv, hp, ZMod.natCast_mod, Nat.cast_pow]
  erw [toZ_inv]
  rw [inv_eq_pow]
  rfl

/-! ## Comparisons -/

theorem is_zeroB (x : FeB) (a : Secp256k1.Fp) (hx : ReprB x a) :
    base_field.FieldElement.is_zero x
      ⦃ c => _root_.ecc_field.IsMask c ∧ (c.val ≠ 0 ↔ a = 0) ⦄ := by
  unfold base_field.FieldElement.is_zero
  step with normalize_spec x hx.1 as ⟨w, hw, hwv⟩
  rw [hx.mod_eq] at hwv
  obtain ⟨t0, t1, t2, t3, t4, ht⟩ := arr5_cases w.n
  rw [ht] at hwv ⊢
  simp only [index_make5_0, index_make5_1, index_make5_2, index_make5_3, index_make5_4, bind_ok,
    lift]
  apply spec_mono (_root_.ecc_field.choice_from_eq_spec _ _)
  rintro c ⟨hc, hz⟩
  refine ⟨hc, hz.trans ?_⟩
  rw [UScalar.eq_equiv]
  simp only [UScalar.val_or]
  rw [val52_make5] at hwv
  have ha : a = 0 ↔ a.val = 0 :=
    ⟨fun h => by rw [h]; rfl, fun h => _root_.ecc_field.fp_ext (by rw [h]; rfl)⟩
  rw [ha, ← hwv]
  show _ = 0 ↔ _
  rw [Nat.or_eq_zero_iff, Nat.or_eq_zero_iff, Nat.or_eq_zero_iff, Nat.or_eq_zero_iff]
  omega

theorem sub_eq_zero' (a b : Secp256k1.curve.F) : a - b = 0 ↔ a = b := by
  rw [← toZ_eq_iff, toZ_sub, toZ_zero, sub_eq_zero, toZ_eq_iff]

theorem ct_eqB (x y : FeB) (a b : Secp256k1.Fp) (hx : ReprB x a) (hy : ReprB y b) :
    base_field.FieldElement.ct_eq x y
      ⦃ c => _root_.ecc_field.IsMask c ∧ (c.val ≠ 0 ↔ a = b) ⦄ := by
  unfold base_field.FieldElement.ct_eq
  step with subB x y a b hx hy as ⟨d, hd⟩
  apply spec_mono (is_zeroB d _ hd)
  rintro c ⟨hc, hz⟩
  exact ⟨hc, hz.trans (sub_eq_zero' a b)⟩

theorem limb_P (i : Nat) (hi : i < 5) : limb base_field.P i =
    if i = 0 then 4503595332402223 else if i = 4 then 2^48 - 1 else 2^52 - 1 := by
  rw [P_eq]
  interval_cases i <;> rfl

/-- The scan of `eq_vartime`: whether the limbs are all zero, and whether they are `p`'s. -/
theorem eq_vartime_loop_spec (t : Array Std.U64 5#usize) :
    base_field.FieldElement.eq_vartime_loop t true true 0#usize ⦃ r =>
      (r.1 = true ↔ ∀ j < 5, limb t j = 0) ∧
      (r.2 = true ↔ ∀ j < 5, limb t j = limb base_field.P j) ⦄ := by
  unfold base_field.FieldElement.eq_vartime_loop
  apply loop.spec_decr_nat (fun (x : Bool × Bool × Std.Usize) => 5 - x.2.2.val)
    (fun x => x.2.2.val ≤ 5 ∧ (x.1 = true ↔ ∀ j < x.2.2.val, limb t j = 0) ∧
      (x.2.1 = true ↔ ∀ j < x.2.2.val, limb t j = limb base_field.P j))
  · rintro ⟨z, m, i⟩ ⟨hi, hz, hm⟩
    simp only at hi hz hm ⊢
    unfold base_field.FieldElement.eq_vartime_loop.body
    split
    · step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨i', hi'⟩
      have ex : x.val = limb t i.val := by
        unfold limb; rw [hx, _root_.ecc_field.getElem_eq_getD]
      have ey : y.val = limb base_field.P i.val := by
        unfold limb; rw [hy, _root_.ecc_field.getElem_eq_getD]
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
      · rw [Bool.and_eq_true, hz, decide_eq_true_eq, hi', Nat.forall_lt_succ_right, ← ex,
          UScalar.eq_equiv]; rfl
      · rw [Bool.and_eq_true, hm, decide_eq_true_eq, hi', Nat.forall_lt_succ_right, ← ex, ← ey,
          UScalar.eq_equiv]
    · have : i.val = 5 := by scalar_tac
      rw [WP.spec_ok]
      rw [this] at hz hm
      exact ⟨hz, hm⟩
  · exact ⟨by simp, by simp, by simp⟩

theorem eq_vartimeB (x y : FeB) (a b : Secp256k1.Fp) (hx : ReprB x a) (hy : ReprB y b) :
    base_field.FieldElement.eq_vartime x y ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold base_field.FieldElement.eq_vartime
  step with difference_limbs_spec x y a b hx hy as ⟨t, ht, hv⟩
  obtain ⟨t0, t1, t2, t3, t4⟩ := ht
  step with weak_spec t ⟨by omega, by omega, by omega, by omega, by omega⟩ as ⟨w, hw, hwv⟩
  have hc : ((val52 w.n : Nat) : Z) = toZ (a - b) := (cast_fold _ _ _ hwv).trans hv
  have hlt : val52 w.n < 2 * Secp256k1.p := by
    rw [p_eq]; unfold val52 at hwv ⊢; omega
  step with eq_vartime_loop_spec w.n as ⟨z, m, hz, hm⟩
  have key : a = b ↔ val52 w.n = 0 ∨ val52 w.n = Secp256k1.p := by
    refine ((sub_eq_zero' a b).symm.trans (toZ_eq_iff _ _).symm).trans ?_
    erw [← hc, toZ_zero]
    rw [ZMod.natCast_eq_zero_iff]
    constructor
    · rintro ⟨k, hk⟩
      rw [hk] at hlt ⊢
      have hp0 : 0 < Secp256k1.p := by decide
      have : k < 2 := by
        by_contra h
        have := Nat.mul_le_mul_left Secp256k1.p (not_lt.mp h)
        omega
      interval_cases k <;> simp
    · rintro (h | h) <;> rw [h]
      exact dvd_zero _
  obtain ⟨w0, w1, w2, w3, w4⟩ := hw
  have hz' : z = true ↔ val52 w.n = 0 := by
    rw [hz]
    constructor
    · intro h
      unfold val52
      rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega)]
      rfl
    · intro h j hj
      unfold val52 at h
      interval_cases j <;> omega
  have hm' : m = true ↔ val52 w.n = Secp256k1.p := by
    rw [hm, p_eq]
    constructor
    · intro h
      unfold val52
      rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega)]
      simp only [limb_P _ (by omega : 0 < 5), limb_P _ (by omega : 1 < 5),
        limb_P _ (by omega : 2 < 5), limb_P _ (by omega : 3 < 5), limb_P _ (by omega : 4 < 5)]
      norm_num
    · intro h j hj
      rw [limb_P j hj]
      unfold val52 at h
      interval_cases j <;> norm_num at h ⊢ <;> omega
  rw [key, ← hz', ← hm']
  cases z <;> simp [WP.spec_ok]

theorem is_oddB (x : FeB) (a : Secp256k1.Fp) (hx : ReprB x a) :
    base_field.FieldElement.is_odd x
      ⦃ c => _root_.ecc_field.IsMask c ∧ (c.val ≠ 0 ↔ a.val % 2 = 1) ⦄ := by
  unfold base_field.FieldElement.is_odd
  step with normalize_spec x hx.1 as ⟨w, hw, hwv⟩
  rw [hx.mod_eq] at hwv
  obtain ⟨t0, t1, t2, t3, t4, ht⟩ := arr5_cases w.n
  rw [ht] at hwv ⊢
  simp only [index_make5_0, bind_ok, lift]
  have hb : (t0 &&& 1#u64).val = t0.val % 2 := by
    rw [UScalar.val_and]; exact Nat.and_one_is_mod _
  apply spec_mono (_root_.ecc_field.choice_from_bit_spec _ (by rw [hb]; omega))
  rintro c ⟨hc, hz⟩
  refine ⟨hc, hz.trans ?_⟩
  rw [hb, ← hwv, val52_make5]
  omega

/-! ## Selection and conversions -/

theorem select_loop_limbs (x y : FeB) (mask : Std.U64) (hm : _root_.ecc_field.IsMask mask) :
    base_field.FieldElement.select_loop x y mask (Array.repeat 5#usize 0#u64) 0#usize ⦃ r =>
      ∀ j < 5, limb r j = if mask.val = 0 then limb x.n j else limb y.n j ⦄ := by
  unfold base_field.FieldElement.select_loop
  apply loop.spec_decr_nat (fun (z : Array Std.U64 5#usize × Std.Usize) => 5 - z.2.val)
    (fun z => z.2.val ≤ 5 ∧ ∀ j < z.2.val, limb z.1 j =
      if mask.val = 0 then limb x.n j else limb y.n j)
  · rintro ⟨out, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold base_field.FieldElement.select_loop.body
    split
    · step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      step as ⟨w1, hw1, _⟩
      step as ⟨w2, hw2, _⟩
      step as ⟨w3, hw3, _⟩
      step as ⟨out', hout⟩
      step as ⟨i', hi'⟩
      have hw : w3.val = if mask.val = 0 then u.val else v.val := by
        rw [_root_.ecc_field.u64_ext hw3, _root_.ecc_field.u64_ext hw2,
          _root_.ecc_field.u64_ext hw1]
        exact _root_.ecc_field.select_word u v mask hm
      have hlen : i.val < out.val.length := by simp; scalar_tac
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi', Nat.forall_lt_succ_right]
      subst hout
      constructor
      · intro j hj
        rw [← hinv j hj]
        unfold limb
        rw [Array.set_val_eq, _root_.ecc_field.getD_set_eq _ _ _ _ _ hlen,
          ite_eq_right (by omega)]
      · unfold limb
        rw [Array.set_val_eq, _root_.ecc_field.getD_set_eq _ _ _ _ _ hlen, ite_eq_left rfl, hw, hu,
          hv, _root_.ecc_field.getElem_eq_getD, _root_.ecc_field.getElem_eq_getD]
    · have : i.val = 5 := by scalar_tac
      rw [WP.spec_ok]
      rw [this] at hinv
      exact hinv
  · exact ⟨by simp, by simp⟩

theorem selectB (x y : FeB) (a b : Secp256k1.Fp) (hx : ReprB x a) (hy : ReprB y b)
    (c : _root_.ct_choice.choice.Choice) (hc : _root_.ecc_field.IsMask c) :
    base_field.FieldElement.select x y c ⦃ z => ReprB z (if c.val = 0 then a else b) ⦄ := by
  unfold base_field.FieldElement.select _root_.ct_choice.choice.Choice.mask
  simp only [bind_ok]
  step with select_loop_limbs x y c hc as ⟨r, hr⟩
  simp only [ReprB, Tight, Bounded, val52] at hx hy ⊢
  rw [hr 0 (by omega), hr 1 (by omega), hr 2 (by omega), hr 3 (by omega), hr 4 (by omega)]
  split
  · exact hx
  · exact hy

theorem from_u64_limbsB (value : Array Std.U64 4#usize) :
    base_field.FieldElement.from_u64_limbs value
      ⦃ x => ReprB x (Fp.ofNat (_root_.ecc_field.val value)) ⦄ := by
  apply spec_mono (from_u64_limbs_spec value)
  rintro z ⟨⟨h0, h1, h2, h3, h4⟩, hz⟩
  refine ⟨⟨h0, h1, h2, h3, by omega⟩, ?_⟩
  erw [toZ_ofNat]
  rw [hz]

theorem fromConstB (value : Array Std.U64 4#usize)
    (hval : _root_.ecc_field.val value < Secp256k1.p) :
    base_field.FieldElement.from_canonical_const value
      ⦃ x => ReprB x (Fp.ofNat (_root_.ecc_field.val value)) ⦄ := by
  unfold base_field.FieldElement.from_canonical_const
  step with borrow_below_p_spec value as ⟨b, hb, hb'⟩
  have : b = 1#u64 := UScalar.eq_of_val_eq (hb'.mpr hval)
  rw [this]
  step
  exact from_u64_limbsB value

/-- `from_canonical` accepts the values below `p` and returns zero for the others. -/
theorem from_canonicalB (value : Array Std.U64 4#usize) :
    base_field.FieldElement.from_canonical value ⦃ r => _root_.ecc_field.IsMask r.2 ∧
      (r.2.val ≠ 0 ↔ _root_.ecc_field.val value < Secp256k1.p) ∧
      ReprB r.1 (if _root_.ecc_field.val value < Secp256k1.p
        then Fp.ofNat (_root_.ecc_field.val value) else 0) ⦄ := by
  unfold base_field.FieldElement.from_canonical base_field.FieldElement.below_p
  step with borrow_below_p_spec value as ⟨b, hb, hb'⟩
  step with _root_.ecc_field.choice_from_bit_spec b hb as ⟨c, hc, hc'⟩
  step with from_u64_limbsB value as ⟨v, hv⟩
  step with selectB _ v 0 _ zeroB hv c hc as ⟨r, hr⟩
  have h := hc'.trans hb'
  refine ⟨hc, h, ?_⟩
  by_cases h0 : c.val = 0
  · rw [ite_eq_left h0] at hr
    rw [ite_eq_right (fun hl => h.mpr hl h0)]
    exact hr
  · rw [ite_eq_right h0] at hr
    rw [ite_eq_left (h.mp h0)]
    exact hr

/-- **`from_be_bytes` is the specification's octets-to-field-element conversion** (SEC 1
v2.0 §2.3.6): it accepts exactly the 32-octet strings whose integer is below `p`. -/
theorem from_be_bytesB (bytes : Slice Std.U8) (hlen : bytes.val.length = 32) :
    base_field.FieldElement.from_be_bytes bytes ⦃ r => _root_.ecc_field.IsMask r.2 ∧
      match Fp.ofOctets? (p := Secp256k1.p) (_root_.ecc_field.toBytes bytes) with
      | some e => r.2.val ≠ 0 ∧ ReprB r.1 e
      | none => r.2.val = 0 ⦄ := by
  unfold base_field.FieldElement.from_be_bytes
  step with _root_.ecc_field.limbs_from_be_bytes_spec (N := 4#usize) bytes (by simpa using hlen)
    as ⟨v, hv⟩
  apply spec_mono (from_canonicalB v)
  rintro r ⟨hc, hlt, hr⟩
  refine ⟨hc, ?_⟩
  rw [hv] at hlt hr
  unfold Fp.ofOctets?
  simp only
  by_cases h : octetsToInteger (_root_.ecc_field.toBytes bytes) < Secp256k1.p
  · rw [dite_eq_left h]
    rw [ite_eq_left h] at hr
    refine ⟨hlt.mpr h, ?_⟩
    convert hr using 1
    apply _root_.ecc_field.fp_ext
    exact (Nat.mod_eq_of_lt h).symm
  · rw [dite_eq_right h]
    exact not_not.mp (mt hlt.mp h)

/-- **`write_be_bytes` writes the 32 octets of the canonical value** (SEC 1 v2.0 §2.3.5). -/
theorem write_be_bytesB (x : FeB) (a : Secp256k1.Fp) (hx : ReprB x a) (out : Slice Std.U8)
    (hlen : out.val.length = 32) :
    base_field.FieldElement.write_be_bytes x out
      ⦃ s => _root_.ecc_field.toBytes s = integerToOctets a.val 32 ⦄ := by
  unfold base_field.FieldElement.write_be_bytes
  step with to_canonical_spec x hx.1 as ⟨v, hv⟩
  rw [hx.mod_eq] at hv
  rw [← hv]
  exact _root_.ecc_field.limbs_to_be_bytes_spec (N := 4#usize) v out (by simpa using hlen)

end ecc_k256
