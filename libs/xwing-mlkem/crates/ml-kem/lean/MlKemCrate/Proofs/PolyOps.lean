/-
`src/mlkem/poly.rs`'s coefficient-wise polynomial operations on the extracted code: `reduce`,
`to_mont`, `add_assign` and `sub_from`, each stated on the specification polynomial (`polyOf`) the
result stands for, with the coefficient bound the next operation needs.

`add_assign` and `sub_from` do not reduce, so their bounds add and the caller states the input
bounds (`Bounded`) that keep every sum inside `i16`.

`basemul_acc` is stated against FIPS 203's `dot` of `MultiplyNTTs` (Algorithms 11 and 12). The Rust
walks the 128 pairs four coefficients at a time with `ζ_i = ZETAS[64 + i]` and `-ζ_i`, where the
standard uses `ζ^(2 BitRev7(p) + 1)` for pair `p`; `BitRev7(64 + i) = 2 BitRev7(2i) + 1`,
`BitRev7(2i + 1) = 64 + BitRev7(2i)` and `ζ^128 = -1` make the two agree (`gamma_even`,
`gamma_odd`).
-/
import MlKemCrate.Proofs.Arith

open Aeneas Aeneas.Std Result
open XwingMlkem.Spec XwingMlkem.Spec.MlKem
open ml_kem

namespace MlKemCrate

theorem polyOf_getElem (p : mlkem.poly.Poly) (i : Nat) (hi : i < 256) :
    (polyOf p)[i] = coeff (p.val[i]!) := by
  simp only [polyOf, Vector.getElem_ofFn]

theorem polyOf_ext (p : mlkem.poly.Poly) (f : Poly)
    (h : ∀ i (hi : i < 256), coeff (p.val[i]!) = f[i]) : polyOf p = f := by
  apply Vector.ext
  intro i hi
  rw [polyOf_getElem p i hi]
  exact h i hi

/-- A loop that replaces each coefficient `x` of a polynomial, in index order, by what the step
`f` returns, given that `f` returns some `y` with `R x y` on every coefficient that satisfies
`P`. -/
theorem map_loop_spec {body : mlkem.poly.Poly × Std.Usize →
      Result (ControlFlow (mlkem.poly.Poly × Std.Usize) mlkem.poly.Poly)}
    (f : Std.I16 → Result Std.I16) (R : Std.I16 → Std.I16 → Prop) (P : Std.I16 → Prop)
    (hf : ∀ x, P x → f x ⦃ y => R x y ⦄)
    (hbody : ∀ a i, body (a, i) =
      if i < 256#usize then (do
        let x ← Array.index_usize a i
        let y ← f x
        let a1 ← Array.update a i y
        let i1 ← i + 1#usize
        ok (ControlFlow.cont (a1, i1)))
      else ok (ControlFlow.done a))
    (a : mlkem.poly.Poly) (hP : ∀ j < 256, P a.val[j]!) :
    loop body (a, 0#usize) ⦃ r => ∀ j < 256, R a.val[j]! r.val[j]! ⦄ := by
  have hlen : a.val.length = 256 := a.property
  apply loop.spec_decr_nat (fun (p : mlkem.poly.Poly × Std.Usize) => 256 - p.2.val)
    (fun p => p.2.val ≤ 256 ∧ (∀ j < p.2.val, R a.val[j]! p.1.val[j]!) ∧
      (∀ j, p.2.val ≤ j → p.1.val[j]! = a.val[j]!))
  · rintro ⟨b, i⟩ ⟨hi, hdone, hrest⟩
    simp only at hi hdone hrest ⊢
    rw [hbody]
    split
    · rename_i hlt
      have hlt' : i.val < 256 := by scalar_tac
      have hbl : b.val.length = 256 := b.property
      step as ⟨x, hx⟩
      have hx' : x = a.val[i.val]! := by
        rw [hx, ← hrest i.val (le_refl _), getElem_eq_getElem! _ _ (by omega)]
      apply WP.spec_bind (hf x (by rw [hx']; exact hP _ hlt'))
      intro y hy
      step as ⟨a1, ha1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
      · intro j hj
        rw [ha1, Array.set_val_eq]
        by_cases hji : j = i.val
        · subst hji; rw [← hx']; simp_lists; exact hy
        · rw [List.set_getElem!_ne _ _ _ _ (by simp [Nat.not_eq]; omega)]
          exact hdone j (by scalar_tac)
      · intro j hj
        rw [ha1, Array.set_val_eq]
        rw [List.set_getElem!_ne _ _ _ _ (by simp [Nat.not_eq]; omega)]
        exact hrest j (by scalar_tac)
    · rename_i hge
      simp only [WP.spec_ok]
      intro j hj
      exact hdone j (by scalar_tac)
  · refine ⟨by simp, by simp, by simp⟩

/-- `map_loop_spec` for a loop that reads a second polynomial `b`: each coefficient `x` of `a`
becomes what `f x y` returns, `y` the coefficient of `b` at the same index. -/
theorem zip_loop_spec {body : mlkem.poly.Poly × mlkem.poly.Poly × Std.Usize →
      Result (ControlFlow (mlkem.poly.Poly × mlkem.poly.Poly × Std.Usize) mlkem.poly.Poly)}
    (f : Std.I16 → Std.I16 → Result Std.I16) (R : Std.I16 → Std.I16 → Std.I16 → Prop)
    (P : Std.I16 → Std.I16 → Prop)
    (hf : ∀ x y, P x y → f x y ⦃ z => R x y z ⦄)
    (hbody : ∀ a b i, body (a, b, i) =
      if i < 256#usize then (do
        let y ← Array.index_usize b i
        let x ← Array.index_usize a i
        let z ← f x y
        let a1 ← Array.update a i z
        let i1 ← i + 1#usize
        ok (ControlFlow.cont (a1, b, i1)))
      else ok (ControlFlow.done a))
    (a b : mlkem.poly.Poly) (hP : ∀ j < 256, P a.val[j]! b.val[j]!) :
    loop body (a, b, 0#usize) ⦃ r => ∀ j < 256, R a.val[j]! b.val[j]! r.val[j]! ⦄ := by
  have hlen : a.val.length = 256 := a.property
  have hblen : b.val.length = 256 := b.property
  apply loop.spec_decr_nat
    (fun (p : mlkem.poly.Poly × mlkem.poly.Poly × Std.Usize) => 256 - p.2.2.val)
    (fun p => p.2.1 = b ∧ p.2.2.val ≤ 256 ∧ (∀ j < p.2.2.val, R a.val[j]! b.val[j]! p.1.val[j]!) ∧
      (∀ j, p.2.2.val ≤ j → p.1.val[j]! = a.val[j]!))
  · rintro ⟨c, b', i⟩ ⟨hb', hi, hdone, hrest⟩
    simp only at hb' hi hdone hrest ⊢
    subst hb'
    rw [hbody]
    split
    · rename_i hlt
      have hlt' : i.val < 256 := by scalar_tac
      have hcl : c.val.length = 256 := c.property
      step as ⟨y, hy⟩
      step as ⟨x, hx⟩
      have hy' : y = b'.val[i.val]! := by rw [hy, getElem_eq_getElem! _ _ (by omega)]
      have hx' : x = a.val[i.val]! := by
        rw [hx, ← hrest i.val (le_refl _), getElem_eq_getElem! _ _ (by omega)]
      apply WP.spec_bind (hf x y (by rw [hx', hy']; exact hP _ hlt'))
      intro z hz
      step as ⟨a1, ha1⟩
      step as ⟨i1, hi1⟩
      rw [hx', hy'] at hz
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
      · intro j hj
        rw [ha1, Array.set_val_eq]
        by_cases hji : j = i.val
        · subst hji; simp_lists; simp_lists at hz; exact hz
        · rw [List.set_getElem!_ne _ _ _ _ (by simp [Nat.not_eq]; omega)]
          exact hdone j (by scalar_tac)
      · intro j hj
        rw [ha1, Array.set_val_eq]
        rw [List.set_getElem!_ne _ _ _ _ (by simp [Nat.not_eq]; omega)]
        exact hrest j (by scalar_tac)
    · rename_i hge
      simp only [WP.spec_ok]
      intro j hj
      exact hdone j (by scalar_tac)
  · refine ⟨rfl, by simp, by simp, by simp⟩

/-- `reduce`: each coefficient becomes its representative in `[-(q - 1) / 2, (q - 1) / 2]`, the
polynomial it stands for unchanged, for every input. -/
@[step]
theorem reduce_spec (p : mlkem.poly.Poly) :
    mlkem.poly.reduce p ⦃ r => polyOf r = polyOf p ∧
      ∀ i < 256, -1664 ≤ (r.val[i]!).val ∧ (r.val[i]!).val ≤ 1664 ⦄ := by
  unfold mlkem.poly.reduce mlkem.poly.reduce_loop
  apply WP.spec_mono (map_loop_spec mlkem.poly.barrett_reduce
    (fun x y => -1664 ≤ y.val ∧ y.val ≤ 1664 ∧ coeff y = coeff x)
    (fun _ => True) (fun x _ => barrett_reduce_spec x)
    (by intro a i; simp only [mlkem.poly.reduce_loop.body, mlkem.poly.N]) p (fun _ _ => trivial))
  intro r hr
  refine ⟨polyOf_ext _ _ (fun i hi => ?_), fun i hi => ⟨(hr i hi).1, (hr i hi).2.1⟩⟩
  rw [polyOf_getElem _ _ hi]
  exact (hr i hi).2.2

/-- `to_mont`: each coefficient times `2^16`, in `(-q, q)`, for every input. -/
@[step]
theorem to_mont_spec (p : mlkem.poly.Poly) :
    mlkem.poly.to_mont p ⦃ r => polyOf r = (polyOf p).map (· * toZq 65536) ∧ Bounded r 3329 ⦄ := by
  unfold mlkem.poly.to_mont mlkem.poly.to_mont_loop
  have hF := to_mont_F_val
  have hf : ∀ x : Std.I16, True → mlkem.poly.fqmul x mlkem.poly.to_mont.F ⦃ y =>
      -3329 < y.val ∧ y.val < 3329 ∧ coeff y = coeff x * toZq 65536 ⦄ := by
    intro x _
    have hx := x.hBounds
    simp only [IScalarTy.I16_numBits_eq] at hx
    apply WP.spec_mono (fqmul_spec x _ (by rw [hF]; omega) (by rw [hF]; omega))
    rintro y ⟨h1, h2, _, h4⟩
    refine ⟨h1, h2, ?_⟩
    rw [h4, to_mont_F_coeff, Fin.mul_assoc, Fin.mul_assoc]
    have hm : toZq 65536 * montInv = 1 := by decide
    rw [hm, Fin.mul_one]
  apply WP.spec_mono (map_loop_spec (fun x => mlkem.poly.fqmul x mlkem.poly.to_mont.F)
    (fun x y => -3329 < y.val ∧ y.val < 3329 ∧ coeff y = coeff x * toZq 65536)
    (fun _ => True) hf
    (by intro a i; simp only [mlkem.poly.to_mont_loop.body, mlkem.poly.N]) p (fun _ _ => trivial))
  intro r hr
  refine ⟨polyOf_ext _ _ (fun i hi => ?_), fun i hi => ⟨(hr i hi).1, (hr i hi).2.1⟩⟩
  rw [Vector.getElem_map, polyOf_getElem _ _ hi]
  exact (hr i hi).2.2

/-- `add_assign`: coefficient-wise `a + b` (FIPS 203 (2.3)) without reduction, so the bounds add;
`A + B ≤ 32769` keeps every sum inside `i16`. -/
@[step]
theorem add_assign_spec (a b : mlkem.poly.Poly) (A B : Int) (ha : Bounded a A) (hb : Bounded b B)
    (hAB : A + B ≤ 32769) :
    mlkem.poly.add_assign a b ⦃ r => polyOf r = polyAdd (polyOf a) (polyOf b) ∧
      Bounded r (A + B - 1) ⦄ := by
  unfold mlkem.poly.add_assign mlkem.poly.add_assign_loop
  have hf : ∀ x y : Std.I16, (-A < x.val ∧ x.val < A ∧ -B < y.val ∧ y.val < B) →
      (x + y) ⦃ z => z.val = x.val + y.val ⦄ := by
    rintro x y ⟨h1, h2, h3, h4⟩
    step*
  apply WP.spec_mono (zip_loop_spec (fun x y => x + y) (fun x y z => z.val = x.val + y.val)
    (fun x y => -A < x.val ∧ x.val < A ∧ -B < y.val ∧ y.val < B) hf
    (by intro a b i; simp only [mlkem.poly.add_assign_loop.body, mlkem.poly.N]) a b
    (fun j hj => ⟨(ha j hj).1, (ha j hj).2, (hb j hj).1, (hb j hj).2⟩))
  intro r hr
  refine ⟨polyOf_ext _ _ (fun i hi => ?_), fun i hi => ?_⟩
  · simp only [polyAdd, Vector.getElem_zipWith, polyOf_getElem _ _ hi]
    unfold coeff
    rw [hr i hi, zq_add]
  · have := ha i hi; have := hb i hi; have := hr i hi
    omega

/-- `sub_from`: coefficient-wise `b - a` (FIPS 203 Algorithm 15 line 6's subtraction) without
reduction, so the bounds add; `A + B ≤ 32769` keeps every difference inside `i16`. -/
@[step]
theorem sub_from_spec (a b : mlkem.poly.Poly) (A B : Int) (ha : Bounded a A) (hb : Bounded b B)
    (hAB : A + B ≤ 32769) :
    mlkem.poly.sub_from a b ⦃ r => polyOf r = polySub (polyOf b) (polyOf a) ∧
      Bounded r (A + B - 1) ⦄ := by
  unfold mlkem.poly.sub_from mlkem.poly.sub_from_loop
  have hf : ∀ x y : Std.I16, (-A < x.val ∧ x.val < A ∧ -B < y.val ∧ y.val < B) →
      (y - x) ⦃ z => z.val = y.val - x.val ⦄ := by
    rintro x y ⟨h1, h2, h3, h4⟩
    step*
  apply WP.spec_mono (zip_loop_spec (fun x y => y - x) (fun x y z => z.val = y.val - x.val)
    (fun x y => -A < x.val ∧ x.val < A ∧ -B < y.val ∧ y.val < B) hf
    (by intro a b i; simp only [mlkem.poly.sub_from_loop.body, mlkem.poly.N]) a b
    (fun j hj => ⟨(ha j hj).1, (ha j hj).2, (hb j hj).1, (hb j hj).2⟩))
  intro r hr
  refine ⟨polyOf_ext _ _ (fun i hi => ?_), fun i hi => ?_⟩
  · simp only [polySub, Vector.getElem_zipWith, polyOf_getElem _ _ hi]
    unfold coeff
    rw [hr i hi, zq_sub]
  · have := ha i hi; have := hb i hi; have := hr i hi
    omega

theorem zq_add_comm (x y : Zq) : x + y = y + x := Fin.ext (by simp only [Fin.val_add, Nat.add_comm])

theorem mul_bound (x y X Y : Int) (hx : -X ≤ x ∧ x ≤ X) (hy : -Y ≤ y ∧ y ≤ Y) :
    -(X * Y) ≤ x * y ∧ x * y ≤ X * Y := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  constructor <;> nlinarith

/-- The coefficient `first` of `Σ_t a_t b_t` modulo `X^2 - γ`, over the first `n` terms, with
`zeta` standing for `γ · 2^16` as `basemul_pair` takes it. -/
def pairC0 {K : Std.Usize} (a b : Array mlkem.poly.Poly K) (first : Nat) (zeta : Int) (n : Nat) :
    Zq :=
  (List.range n).foldl (fun acc t => acc +
    (coeff ((a.val[t]!).val[first]!) * coeff ((b.val[t]!).val[first]!) +
      coeff ((a.val[t]!).val[first + 1]!) * coeff ((b.val[t]!).val[first + 1]!) * montInv *
        zq zeta)) 0

/-- The coefficient `first + 1` of `Σ_t a_t b_t` modulo `X^2 - γ`, over the first `n` terms. -/
def pairC1 {K : Std.Usize} (a b : Array mlkem.poly.Poly K) (first : Nat) (n : Nat) : Zq :=
  (List.range n).foldl (fun acc t => acc +
    (coeff ((a.val[t]!).val[first]!) * coeff ((b.val[t]!).val[first + 1]!) +
      coeff ((a.val[t]!).val[first + 1]!) * coeff ((b.val[t]!).val[first]!))) 0

theorem pairC0_succ {K : Std.Usize} (a b : Array mlkem.poly.Poly K) (first : Nat) (zeta : Int)
    (n : Nat) : pairC0 a b first zeta (n + 1) = pairC0 a b first zeta n +
      (coeff ((a.val[n]!).val[first]!) * coeff ((b.val[n]!).val[first]!) +
        coeff ((a.val[n]!).val[first + 1]!) * coeff ((b.val[n]!).val[first + 1]!) * montInv *
          zq zeta) := by
  simp [pairC0, List.range_succ, List.foldl_append]

theorem pairC1_succ {K : Std.Usize} (a b : Array mlkem.poly.Poly K) (first : Nat) (n : Nat) :
    pairC1 a b first (n + 1) = pairC1 a b first n +
      (coeff ((a.val[n]!).val[first]!) * coeff ((b.val[n]!).val[first + 1]!) +
        coeff ((a.val[n]!).val[first + 1]!) * coeff ((b.val[n]!).val[first]!)) := by
  simp [pairC1, List.range_succ, List.foldl_append]

theorem basemul_pair_loop_spec {K : Std.Usize} (a b : Array mlkem.poly.Poly K) (first : Std.Usize)
    (zeta c0 c1 : Std.I32) (term : Std.Usize)
    (hK : K.val ≤ 4) (hf : first.val + 1 < 256) (hz : -1664 ≤ zeta.val ∧ zeta.val ≤ 1664)
    (ha : ∀ t < K.val, ∀ j < 256, -4096 < ((a.val[t]!).val[j]!).val ∧ ((a.val[t]!).val[j]!).val < 4096)
    (hb : ∀ t < K.val, ∀ j < 256, -1665 < ((b.val[t]!).val[j]!).val ∧ ((b.val[t]!).val[j]!).val < 1665)
    (ht : term.val ≤ K.val)
    (h0 : -(term.val * 12351872 : Int) ≤ c0.val ∧ c0.val ≤ term.val * 12351872)
    (h1 : -(term.val * 13628160 : Int) ≤ c1.val ∧ c1.val ≤ term.val * 13628160)
    (hc0 : zq c0.val = pairC0 a b first.val zeta.val term.val)
    (hc1 : zq c1.val = pairC1 a b first.val term.val) :
    mlkem.poly.basemul_pair_loop a b first zeta c0 c1 term ⦃ d =>
      zq d.1.val = pairC0 a b first.val zeta.val K.val ∧ zq d.2.val = pairC1 a b first.val K.val ∧
      -(4 * 12351872 : Int) ≤ d.1.val ∧ d.1.val ≤ 4 * 12351872 ∧
      -(4 * 13628160 : Int) ≤ d.2.val ∧ d.2.val ≤ 4 * 13628160 ⦄ := by
  unfold mlkem.poly.basemul_pair_loop
  apply loop.spec_decr_nat (fun (p : Std.I32 × Std.I32 × Std.Usize) => K.val - p.2.2.val)
    (fun p => p.2.2.val ≤ K.val ∧
      (-(p.2.2.val * 12351872 : Int) ≤ p.1.val ∧ p.1.val ≤ p.2.2.val * 12351872) ∧
      (-(p.2.2.val * 13628160 : Int) ≤ p.2.1.val ∧ p.2.1.val ≤ p.2.2.val * 13628160) ∧
      zq p.1.val = pairC0 a b first.val zeta.val p.2.2.val ∧
      zq p.2.1.val = pairC1 a b first.val p.2.2.val)
  · rintro ⟨c0, c1, term⟩ ⟨ht, h0, h1, hc0, hc1⟩
    simp only at ht h0 h1 hc0 hc1 ⊢
    unfold mlkem.poly.basemul_pair_loop.body
    split
    · rename_i hlt
      have hlt' : term.val < K.val := by scalar_tac
      have hal : a.val.length = K.val := a.property
      have hbl : b.val.length = K.val := b.property
      simp only [lift, bind_ok]
      step as ⟨p, hp⟩
      have hpl : p.val.length = 256 := p.property
      step as ⟨x0, hx0⟩
      step
      step as ⟨i1, hi1⟩
      step as ⟨x1, hx1⟩
      step as ⟨p1, hp1⟩
      have hp1l : p1.val.length = 256 := p1.property
      step as ⟨y0, hy0⟩
      step
      step as ⟨y1, hy1⟩
      subst hp hp1
      have hpa : (a.val[term.val]).val.length = 256 := hpl
      have hpb : (b.val[term.val]).val.length = 256 := hp1l
      have ex0 : x0 = (a.val[term.val]!).val[first.val]! := by
        rw [hx0, getElem!_pos a.val term.val (by omega),
          getElem!_pos (a.val[term.val]).val first.val (by omega)]
      have ex1 : x1 = (a.val[term.val]!).val[first.val + 1]! := by
        rw [hx1, getElem!_pos a.val term.val (by omega),
          getElem!_pos (a.val[term.val]).val (first.val + 1) (by omega)]
        simp only [hi1]
      have ey0 : y0 = (b.val[term.val]!).val[first.val]! := by
        rw [hy0, getElem!_pos b.val term.val (by omega),
          getElem!_pos (b.val[term.val]).val first.val (by omega)]
      have ey1 : y1 = (b.val[term.val]!).val[first.val + 1]! := by
        rw [hy1, getElem!_pos b.val term.val (by omega),
          getElem!_pos (b.val[term.val]).val (first.val + 1) (by omega)]
        simp only [hi1]
      have bx0 := ha term.val hlt' first.val (by omega)
      have bx1 := ha term.val hlt' (first.val + 1) (by omega)
      have by0 := hb term.val hlt' first.val (by omega)
      have by1 := hb term.val hlt' (first.val + 1) (by omega)
      rw [← ex0] at bx0; rw [← ex1] at bx1; rw [← ey0] at by0; rw [← ey1] at by1
      have m11 := mul_bound x1.val y1.val 4095 1664 (by omega) (by omega)
      have m00 := mul_bound x0.val y0.val 4095 1664 (by omega) (by omega)
      have m01 := mul_bound x0.val y1.val 4095 1664 (by omega) (by omega)
      have m10 := mul_bound x1.val y0.val 4095 1664 (by omega) (by omega)
      step as ⟨i5, hi5⟩
      simp only [core.convert.num.FromI32I16.from_val_eq] at hi5
      step with mont_reduce_spec as ⟨i6, h6a, h6b, _, h6d⟩
      have m6 := mul_bound i6.val zeta.val 3328 1664 (by omega) (by omega)
      step as ⟨i8, hi8⟩
      step as ⟨i9, hi9⟩
      step as ⟨i10, hi10⟩
      step as ⟨c01, hc01⟩
      step as ⟨i11, hi11⟩
      step as ⟨i12, hi12⟩
      step as ⟨i13, hi13⟩
      step as ⟨c11, hc11⟩
      step as ⟨term1, hterm1⟩
      simp only [core.convert.num.FromI32I16.from_val_eq] at hi8 hi9 hi11 hi12
      refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_, by omega⟩
      · rw [hterm1, pairC0_succ, ← ex0, ← ex1, ← ey0, ← ey1, ← hc0, hc01, hi10, hi8, hi9,
          zq_add, zq_add, zq_mul, zq_mul]
        unfold coeff at h6d ⊢
        rw [h6d, hi5, zq_mul, zq_add_comm (zq x1.val * _ * _ * _)]
      · rw [hterm1, pairC1_succ, ← ex0, ← ex1, ← ey0, ← ey1, ← hc1, hc11, hi13, hi11, hi12,
          zq_add, zq_add, zq_mul, zq_mul]
        rfl
    · rename_i hge
      have : term.val = K.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [this] at h0 h1 hc0 hc1
      refine ⟨hc0, hc1, by omega, by omega, by omega, by omega⟩
  · exact ⟨ht, h0, h1, hc0, hc1⟩

/-- `basemul_pair`: coefficients `first` and `first + 1` of `Σ_t a_t b_t mod (X^2 - γ)`, times
`2^-16`, in `(-q, q)`, with `zeta` standing for `γ · 2^16`; every other coefficient of `r` kept. The
input bounds are the Rust comment's (`a` in `(-2^12, 2^12)`, `b` in `[-(q - 1) / 2, (q - 1) / 2]`),
and `K ≤ 4` keeps both `i32` sums below `q · 2^15`. -/
@[step]
theorem basemul_pair_spec {K : Std.Usize} (r : mlkem.poly.Poly) (a b : Array mlkem.poly.Poly K)
    (first : Std.Usize) (zeta : Std.I32)
    (hK : K.val ≤ 4) (hf : first.val + 1 < 256) (hz : -1664 ≤ zeta.val ∧ zeta.val ≤ 1664)
    (ha : ∀ t < K.val, ∀ j < 256, -4096 < ((a.val[t]!).val[j]!).val ∧ ((a.val[t]!).val[j]!).val < 4096)
    (hb : ∀ t < K.val, ∀ j < 256, -1665 < ((b.val[t]!).val[j]!).val ∧ ((b.val[t]!).val[j]!).val < 1665) :
    mlkem.poly.basemul_pair r a b first zeta ⦃ r' =>
      (∀ j, j ≠ first.val → j ≠ first.val + 1 → r'.val[j]! = r.val[j]!) ∧
      -3329 < (r'.val[first.val]!).val ∧ (r'.val[first.val]!).val < 3329 ∧
      -3329 < (r'.val[first.val + 1]!).val ∧ (r'.val[first.val + 1]!).val < 3329 ∧
      coeff (r'.val[first.val]!) = pairC0 a b first.val zeta.val K.val * montInv ∧
      coeff (r'.val[first.val + 1]!) = pairC1 a b first.val K.val * montInv ⦄ := by
  unfold mlkem.poly.basemul_pair
  have hrl : r.val.length = 256 := r.property
  step with basemul_pair_loop_spec a b first zeta 0#i32 0#i32 0#usize hK hf hz ha hb (by simp)
    (by simp) (by simp) (by simp [pairC0]; rfl) (by simp [pairC1]; rfl)
  step with mont_reduce_spec as ⟨x, hx1, hx2, _, hx4⟩
  step as ⟨r1, hr1⟩
  step with mont_reduce_spec as ⟨y, hy1, hy2, _, hy4⟩
  step as ⟨i2, hi2⟩
  step as ⟨r2, hr2⟩
  rw [c0_post] at hx4
  rw [c0_post1] at hy4
  have e1 : r2.val[first.val]! = x := by
    rw [hr2, hr1, Array.set_val_eq, Array.set_val_eq, hi2]
    rw [List.set_getElem!_ne _ _ _ _ (by simp [Nat.not_eq])]
    simp_lists
  have e2 : r2.val[first.val + 1]! = y := by
    rw [hr2, Array.set_val_eq, hi2]
    have : r1.val.length = 256 := r1.property
    simp_lists
  refine ⟨fun j h1 h2 => ?_, by rw [e1]; exact hx1, by rw [e1]; exact hx2, by rw [e2]; exact hy1,
    by rw [e2]; exact hy2, by rw [e1]; exact hx4, by rw [e2]; exact hy4⟩
  rw [hr2, hr1, Array.set_val_eq, Array.set_val_eq, hi2]
  rw [List.set_getElem!_ne _ _ _ _ (by simp [Nat.not_eq]; omega)]
  rw [List.set_getElem!_ne _ _ _ _ (by simp [Nat.not_eq]; omega)]

/-- What `basemul_acc` leaves at coefficient `j`, before the factor `2^-16`: the pair `4i, 4i + 1`
reduces modulo `X^2 - ζ_i` and the pair `4i + 2, 4i + 3` modulo `X^2 + ζ_i`, `ζ_i = ZETAS[64 + i]`. -/
def accC {K : Std.Usize} (a b : Array mlkem.poly.Poly K) (j : Nat) : Zq :=
  if j % 2 = 0 then
    pairC0 a b j (if j % 4 = 0 then zetaInt (64 + j / 4) else -zetaInt (64 + j / 4)) K.val
  else pairC1 a b (j - 1) K.val

theorem basemul_acc_loop_spec {K : Std.Usize} (r : mlkem.poly.Poly) (a b : Array mlkem.poly.Poly K)
    (i : Std.Usize) (hK : K.val ≤ 4)
    (ha : ∀ t < K.val, ∀ j < 256, -4096 < ((a.val[t]!).val[j]!).val ∧ ((a.val[t]!).val[j]!).val < 4096)
    (hb : ∀ t < K.val, ∀ j < 256, -1665 < ((b.val[t]!).val[j]!).val ∧ ((b.val[t]!).val[j]!).val < 1665)
    (hi : i.val ≤ 64)
    (hr : ∀ j < 4 * i.val, -3329 < (r.val[j]!).val ∧ (r.val[j]!).val < 3329 ∧
      coeff (r.val[j]!) = accC a b j * montInv) :
    mlkem.poly.basemul_acc_loop r a b i ⦃ r' => ∀ j < 256, -3329 < (r'.val[j]!).val ∧
      (r'.val[j]!).val < 3329 ∧ coeff (r'.val[j]!) = accC a b j * montInv ⦄ := by
  unfold mlkem.poly.basemul_acc_loop
  apply loop.spec_decr_nat (fun (p : mlkem.poly.Poly × Std.Usize) => 64 - p.2.val)
    (fun p => p.2.val ≤ 64 ∧ ∀ j < 4 * p.2.val, -3329 < (p.1.val[j]!).val ∧
      (p.1.val[j]!).val < 3329 ∧ coeff (p.1.val[j]!) = accC a b j * montInv)
  · rintro ⟨r, i⟩ ⟨hi, hr⟩
    simp only at hi hr ⊢
    unfold mlkem.poly.basemul_acc_loop.body
    have hN : mlkem.poly.N.val = 256 := by simp [mlkem.poly.N]
    step as ⟨n4, hn4⟩
    split
    · rename_i hlt
      have hlt' : i.val < 64 := by scalar_tac
      simp only [lift, bind_ok]
      step as ⟨z, hz⟩
      have hzl : z.val.length = 128 := z.property
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have hzeta : i3.val = zetaInt (64 + i.val) := by
        rw [hi3, getElem_eq_getElem! _ _ (by omega), hz _ (by omega), hi2]
      have hzb := zetaInt_bounds (64 + i.val)
      step as ⟨i4, hi4⟩
      step with basemul_pair_spec as ⟨r1, f1, p1a, p1b, p1c, p1d, p1e, p1f⟩
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      simp only [core.convert.num.FromI32I16.from_val_eq, hzeta] at hi6 p1e
      have hz6 : -1664 ≤ i6.val ∧ i6.val ≤ 1664 := by omega
      step with basemul_pair_spec as ⟨r2, f2, p2a, p2b, p2c, p2d, p2e, p2f⟩
      step as ⟨i7, hi7⟩
      rw [hi6] at p2e
      refine ⟨by omega, fun j hj => ?_, by omega⟩
      obtain h | h | h | h | h : j < 4 * i.val ∨ j = 4 * i.val ∨ j = 4 * i.val + 1 ∨
          j = 4 * i.val + 2 ∨ j = 4 * i.val + 3 := by omega
      · rw [f2 j (by omega) (by omega), f1 j (by omega) (by omega)]
        exact hr j h
      · subst h
        rw [f2 _ (by omega) (by omega)]
        rw [hi4] at p1a p1b p1e
        refine ⟨p1a, p1b, ?_⟩
        rw [p1e]
        unfold accC
        simp only [show 4 * i.val % 2 = 0 by omega, show 4 * i.val % 4 = 0 by omega,
          show 4 * i.val / 4 = i.val by omega, ↓reduceIte]
      · subst h
        rw [f2 _ (by omega) (by omega)]
        rw [hi4] at p1c p1d p1f
        refine ⟨p1c, p1d, ?_⟩
        rw [p1f]
        unfold accC
        simp only [show (4 * i.val + 1) % 2 = 1 by omega, show 4 * i.val + 1 - 1 = 4 * i.val by omega]
        rfl
      · subst h
        rw [hi5, hi4] at p2a p2b p2e
        refine ⟨p2a, p2b, ?_⟩
        rw [p2e]
        unfold accC
        simp only [show (4 * i.val + 2) % 2 = 0 by omega, show (4 * i.val + 2) % 4 = 2 by omega,
          show (4 * i.val + 2) / 4 = i.val by omega, ↓reduceIte]
        rfl
      · subst h
        rw [hi5, hi4] at p2c p2d p2f
        refine ⟨p2c, p2d, ?_⟩
        rw [p2f]
        unfold accC
        simp only [show (4 * i.val + 3) % 2 = 1 by omega, show 4 * i.val + 3 - 1 = 4 * i.val + 2 by omega]
        rfl
    · rename_i hge
      have : i.val = 64 := by scalar_tac
      simp only [WP.spec_ok]
      intro j hj
      exact hr j (by omega)
  · exact ⟨hi, hr⟩

/-- Coefficient `j` of `MultiplyNTTs f g`: half of the pair `j / 2`'s `BaseCaseMultiply`. -/
def mulVal (f g : Poly) (j : Nat) : Zq :=
  if j % 2 = 0 then
    (BaseCaseMultiply f[2 * (j / 2)]! f[2 * (j / 2) + 1]! g[2 * (j / 2)]! g[2 * (j / 2) + 1]!
      (zetaPow (2 * BitRev7 (j / 2) + 1))).1
  else
    (BaseCaseMultiply f[2 * (j / 2)]! f[2 * (j / 2) + 1]! g[2 * (j / 2)]! g[2 * (j / 2) + 1]!
      (zetaPow (2 * BitRev7 (j / 2) + 1))).2

theorem foldl_pointwise {st : Poly → Nat → Poly} {v : Nat → Zq} (j : Nat) (hj : j < 256)
    (hst : ∀ b a, (st b a)[j] = if a = j / 2 then v j else b[j]) (l : List Nat) (h : Poly) :
    (l.foldl st h)[j] = if j / 2 ∈ l then v j else h[j] := by
  induction l generalizing h with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl, List.mem_cons]
    rw [ih, hst]
    by_cases h1 : j / 2 ∈ l
    · simp [h1]
    · by_cases h2 : x = j / 2
      · simp [h1, h2]
      · have : ¬ (j / 2 = x) := fun e => h2 e.symm
        simp [h1, h2, this]

theorem MultiplyNTTs_getElem (f g : Poly) (j : Nat) (hj : j < 256) :
    (MultiplyNTTs f g)[j] = mulVal f g j := by
  unfold MultiplyNTTs
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Id.run]
  simp
  change (List.foldl _ _ _)[j] = _
  rw [foldl_pointwise (v := mulVal f g) j hj]
  · have : j / 2 ∈ List.range' 0 128 := by simp; omega
    simp [this]
  · intro b a
    rw [Vector.getElem_set! hj, Vector.getElem_set! hj]
    by_cases ha : a = j / 2
    · subst ha
      unfold mulVal
      by_cases hp : j % 2 = 0
      · have e1 : ¬ (2 * (j / 2) + 1 = j) := by omega
        have e2 : 2 * (j / 2) = j := by omega
        simp [e2, hp]
      · have e1 : 2 * (j / 2) + 1 = j := by omega
        simp [e1, hp]
    · have e1 : ¬ (2 * a + 1 = j) := by omega
      have e2 : ¬ (2 * a = j) := by omega
      simp [e1, e2, ha]

theorem dot_getElem (k : Nat) (u v : PolyVec) (j : Nat) (hj : j < 256) :
    (dot k u v)[j] = (List.range k).foldl (fun acc t => acc + (MultiplyNTTs u[t]! v[t]!)[j]) 0 := by
  have key : ∀ (l : List Nat) (init : Poly),
      (l.foldl (fun acc t => polyAdd acc (MultiplyNTTs u[t]! v[t]!)) init)[j] =
        l.foldl (fun acc t => acc + (MultiplyNTTs u[t]! v[t]!)[j]) init[j] := by
    intro l
    induction l with
    | nil => intro init; rfl
    | cons x l ih =>
      intro init
      simp only [List.foldl]
      rw [ih]
      simp [polyAdd, Vector.getElem_zipWith]
  unfold dot
  rw [key]
  simp [polyZero]

theorem bitrev_hi (i : Nat) (hi : i < 64) : BitRev7 (64 + i) = 2 * BitRev7 (2 * i) + 1 := by
  have : ∀ i < 64, BitRev7 (64 + i) = 2 * BitRev7 (2 * i) + 1 := by decide
  exact this i hi

theorem bitrev_odd (i : Nat) (hi : i < 64) : BitRev7 (2 * i + 1) = 64 + BitRev7 (2 * i) := by
  have : ∀ i < 64, BitRev7 (2 * i + 1) = 64 + BitRev7 (2 * i) := by decide
  exact this i hi

theorem zetaPow_add (a b : Nat) : zetaPow (a + b) = zetaPow a * zetaPow b := by
  apply Fin.ext
  simp only [zetaPow, toZq, Fin.val_mul]
  rw [Nat.pow_add, Nat.mul_mod]

theorem zetaPow_128 : zetaPow 128 = -1 := by decide

theorem gamma_even (i : Nat) (hi : i < 64) :
    montInv * zq (zetaInt (64 + i)) = zetaPow (2 * BitRev7 (2 * i) + 1) := by
  rw [zq_zetaInt, bitrev_hi i hi]
  generalize zetaPow (2 * BitRev7 (2 * i) + 1) = z
  apply Fin.ext
  simp only [Fin.val_mul, montInv, toZq, q]
  have := z.isLt
  simp only [q] at this
  omega

theorem gamma_odd (i : Nat) (hi : i < 64) :
    montInv * zq (-zetaInt (64 + i)) = zetaPow (2 * BitRev7 (2 * i + 1) + 1) := by
  have hn : zq (-zetaInt (64 + i)) = zq 0 - zq (zetaInt (64 + i)) := by
    rw [← zq_sub]; simp
  rw [hn, zq_zetaInt, bitrev_hi i hi, bitrev_odd i hi,
    show 2 * (64 + BitRev7 (2 * i)) + 1 = 128 + (2 * BitRev7 (2 * i) + 1) by omega,
    zetaPow_add 128, zetaPow_128]
  generalize zetaPow (2 * BitRev7 (2 * i) + 1) = z
  apply Fin.ext
  have := z.isLt
  simp only [q] at this
  have h1 : ((1 : Zq) : Nat) = 1 := rfl
  have h169 : ((169 : Zq) : Nat) = 169 := rfl
  simp only [Fin.val_mul, Fin.sub_def, Fin.neg_def, montInv, toZq, zq, q, h1, h169]
  omega

/-- A Rust vector of polynomials as the specification's. -/
def vecOf {K : Std.Usize} (a : Array mlkem.poly.Poly K) : PolyVec := (a.val.map polyOf).toArray

theorem vecOf_getElem! {K : Std.Usize} (a : Array mlkem.poly.Poly K) (t : Nat) (ht : t < K.val) :
    (vecOf a)[t]! = polyOf (a.val[t]!) := by
  have hl : a.val.length = K.val := a.property
  unfold vecOf
  rw [getElem!_pos _ t (by simp; omega), getElem!_pos a.val t (by omega)]
  simp

theorem polyOf_getElem! (p : mlkem.poly.Poly) (i : Nat) (hi : i < 256) :
    (polyOf p)[i]! = coeff (p.val[i]!) := by
  rw [getElem!_pos (polyOf p) i hi]
  exact polyOf_getElem p i hi

theorem foldl_range_congr (n : Nat) (F G : Nat → Zq) (h : ∀ t < n, F t = G t) :
    (List.range n).foldl (fun acc t => acc + F t) 0 =
      (List.range n).foldl (fun acc t => acc + G t) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append, ih (fun t ht => h t (by omega))]
    simp [h n (by omega)]

theorem accC_eq {K : Std.Usize} (a b : Array mlkem.poly.Poly K) (j : Nat) (hj : j < 256) :
    accC a b j = (dot K.val (vecOf a) (vecOf b))[j] := by
  rw [dot_getElem _ _ _ _ hj]
  unfold accC
  split
  · rename_i hp
    unfold pairC0
    apply foldl_range_congr
    intro t ht
    rw [MultiplyNTTs_getElem _ _ _ hj]
    unfold mulVal
    simp only [hp, ↓reduceIte]
    unfold BaseCaseMultiply
    simp only
    rw [vecOf_getElem! _ _ ht, vecOf_getElem! _ _ ht,
      show 2 * (j / 2) = j by omega,
      polyOf_getElem! _ _ hj, polyOf_getElem! _ _ hj,
      polyOf_getElem! _ _ (by omega), polyOf_getElem! _ _ (by omega)]
    rw [Fin.mul_assoc (_ * _) montInv]
    congr 2
    split
    · rename_i h4
      rw [show j / 2 = 2 * (j / 4) by omega]
      exact gamma_even _ (by omega)
    · rename_i h4
      rw [show j / 2 = 2 * (j / 4) + 1 by omega]
      exact gamma_odd _ (by omega)
  · rename_i hp
    unfold pairC1
    apply foldl_range_congr
    intro t ht
    rw [MultiplyNTTs_getElem _ _ _ hj]
    unfold mulVal
    simp only [hp, ↓reduceIte]
    unfold BaseCaseMultiply
    simp only
    rw [vecOf_getElem! _ _ ht, vecOf_getElem! _ _ ht,
      show 2 * (j / 2) = j - 1 by omega, show j - 1 + 1 = j by omega,
      polyOf_getElem! _ _ hj, polyOf_getElem! _ _ hj,
      polyOf_getElem! _ _ (by omega), polyOf_getElem! _ _ (by omega)]

/-- `basemul_acc` (FIPS 203 Algorithms 11 and 12, summed over the `K` terms as in (2.14)):
`Σ_t a_t ×_{T_q} b_t` times `2^-16`, in `(-q, q)`. The bounds are the Rust comment's, and `K ≤ 4`
keeps the `i32` sums below `q · 2^15`. -/
@[step]
theorem basemul_acc_spec {K : Std.Usize} (r : mlkem.poly.Poly) (a b : Array mlkem.poly.Poly K)
    (hK : K.val ≤ 4)
    (ha : ∀ t < K.val, Bounded (a.val[t]!) 4096)
    (hb : ∀ t < K.val, Bounded (b.val[t]!) 1665) :
    mlkem.poly.basemul_acc r a b ⦃ r' => Bounded r' 3329 ∧
      polyOf r' = (dot K.val (vecOf a) (vecOf b)).map (· * montInv) ⦄ := by
  unfold mlkem.poly.basemul_acc
  apply WP.spec_mono (basemul_acc_loop_spec r a b 0#usize hK ha hb (by simp) (by simp))
  intro r' h
  refine ⟨fun j hj => ⟨(h j hj).1, (h j hj).2.1⟩, polyOf_ext _ _ (fun j hj => ?_)⟩
  rw [Vector.getElem_map, (h j hj).2.2, accC_eq a b j hj]

end MlKemCrate
