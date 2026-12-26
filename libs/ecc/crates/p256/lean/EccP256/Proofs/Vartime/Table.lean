/-
`src/vartime/table.rs` and the variable-base table of `src/vartime/mul.rs`: odd multiples of a
point, and the base point's odd multiples in affine form by one batch inversion.
-/
import EccP256.Proofs.Vartime.Point
import EccP256.Proofs.MulVar
import EccP256.Proofs.Verify
import EccP256.Proofs.Card

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccP384.Group EccP256.Curve

namespace ecc_p256.vartime

open ecc_p256.vartime.field ecc_p256.vartime.point

/-! ## From the specification's coordinates -/

/-- An affine point whose Montgomery coordinates are those of a point of the specification. -/
theorem ae_of_coords {q : point.Affine} {x y : P256.curve.F} (hx : Canon q.x) (hy : Canon q.y)
    (ex : fe q.x = toZ x) (ey : fe q.y = toZ y) (hP : OnC (.affine x y)) :
    AE q (ι (.affine x y)) := by
  refine ⟨hx, hy, ?_, ?_⟩
  · rw [ex, ey]; exact (onCurve_iff _).mp hP
  · rw [ex, ey]; rfl

/-- The canonical limbs of a base-field element, in Montgomery form. -/
theorem to_montgomery_of_val (v : Array Std.U64 4#usize) (a : P256.Fp)
    (hv : _root_.ecc_field.val v = a.val) :
    field.to_montgomery v ⦃ r => Canon r ∧ fe r = toZ a ⦄ := by
  have hc : Canon v := by show _root_.ecc_field.val v < P256.p; rw [hv]; exact a.isLt
  apply spec_mono (to_montgomery_spec v hc)
  rintro r ⟨hr, er⟩
  refine ⟨hr, ?_⟩
  rw [er, hv]
  rfl

/-! ## Constants -/

theorem q_entries_eq : mul.Q_ENTRIES = ok 8#usize := by
  have h : mul.Q_ENTRIES ⦃ r => r = 8#usize ⦄ := by
    unfold mul.Q_ENTRIES
    rw [show mul.Q_WIDTH = 5#u32 by unfold mul.Q_WIDTH; rfl]
    step as ⟨i, hi⟩
    step as ⟨r, hr, _⟩
    case hy => rcases System.Platform.numBits_eq with h | h <;> simp [h, hi]
    apply UScalar.eq_of_val_eq
    have h8 : (8#usize : Std.Usize).val = 8 := by simp
    rw [h8, hr, hi, Usize.size_def, Usize.numBits_def, UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  obtain ⟨v, hv, hv'⟩ := eq_ok_of_spec h
  rw [hv, hv']

theorem table_entries_eq : table.TABLE_ENTRIES = ok 32#usize := by
  have h : table.TABLE_ENTRIES ⦃ r => r = 32#usize ⦄ := by
    unfold table.TABLE_ENTRIES
    rw [show table.G_WIDTH = 7#u32 by unfold table.G_WIDTH; rfl]
    step as ⟨i, hi⟩
    step as ⟨r, hr, _⟩
    case hy => rcases System.Platform.numBits_eq with h | h <;> simp [h, hi]
    apply UScalar.eq_of_val_eq
    have h32 : (32#usize : Std.Usize).val = 32 := by simp
    rw [h32, hr, hi, Usize.size_def, Usize.numBits_def, UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  obtain ⟨v, hv, hv'⟩ := eq_ok_of_spec h
  rw [hv, hv']

/-! ## Odd multiples of `Q` -/

theorem odd_step (e : E) (j : Nat) : (2 * j + 1) • e + (e + e) = (2 * (j + 1) + 1) • e := by
  rw [← two_nsmul, ← add_nsmul]
  congr 1

/-- `q_odd` holds `Q, 3Q, …, 15Q`. -/
theorem q_odd_spec (q : point.Affine) (e : E) (hq : AE q e) :
    mul.q_odd q ⦃ t => ∀ j < 8, ∃ x, t.val[j]? = some x ∧ JE x ((2 * j + 1) • e) ⦄ := by
  unfold mul.q_odd
  step with AE.jacobian hq as ⟨j, hj⟩
  step with JE.double hj as ⟨twice, htw⟩
  unfold mul.q_odd_loop
  apply loop.spec_decr_nat
    (fun (s : Array point.Jacobian 8#usize × Std.Usize) => 8 - s.2.val)
    (fun s => 1 ≤ s.2.val ∧ s.2.val ≤ 8 ∧
      ∀ k < s.2.val, ∃ x, s.1.val[k]? = some x ∧ JE x ((2 * k + 1) • e))
  · rintro ⟨t, m⟩ ⟨hm1, hm, ht⟩
    simp only at hm1 hm ht ⊢
    unfold mul.q_odd_loop.body
    rw [q_entries_eq, bind_ok]
    split
    · have hm8 : m.val < 8 := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨pp, hpp⟩
      obtain ⟨x, hx, hxe⟩ := ht i1.val (by omega)
      have hpe : pp = x := by rw [hpp]; exact get_of_some hx
      subst hpe
      step with JE.add hxe htw as ⟨pp1, hpp1⟩
      step as ⟨a, ha⟩
      step as ⟨m1, hm1'⟩
      refine ⟨by omega, by omega, fun k hk => ?_, by omega⟩
      rw [ha, Array.set_val_eq, getElem?_set_if _ _ _ _ (by rw [Array.length_eq]; scalar_tac)]
      by_cases hkm : k = m.val
      · rw [ite_eq_left hkm]
        refine ⟨pp1, rfl, ?_⟩
        rw [odd_step, show i1.val + 1 = k by omega] at hpp1
        exact hpp1
      · rw [ite_eq_right hkm]; exact ht k (by omega)
    · rw [WP.spec_ok]
      have : m.val = 8 := by scalar_tac
      rw [this] at ht
      exact ht
  · refine ⟨by simp, by simp, fun k hk => ?_⟩
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    exact ⟨j, by simp [Array.repeat], by simpa using hj⟩

/-! ## Odd multiples of `G` -/

/-- `GENERATOR` is `G` in Montgomery form. -/
theorem generator_spec : table.GENERATOR ⦃ g => AE g (ι P256.curve.g) ⦄ := by
  unfold table.GENERATOR
  step with GX_spec as ⟨fx, hfx⟩
  step with to_canonicalB fx _ hfx as ⟨vx, hvx⟩
  step with to_montgomery_of_val vx _ hvx as ⟨x, cx, ex⟩
  step with GY_spec as ⟨fy, hfy⟩
  step with to_canonicalB fy _ hfy as ⟨vy, hvy⟩
  step with to_montgomery_of_val vy _ hvy as ⟨y, cy, ey⟩
  exact ae_of_coords cx cy ex ey onC_g

/-- `(2k + 1) G ≠ O` for the table's odd multiples: `G` has prime order `n`. -/
theorem odd_ne_zero {k : Nat} (hk : k < 32) : (2 * k + 1) • ι P256.curve.g ≠ 0 := by
  intro h
  have hd := addOrderOf_dvd_of_nsmul_eq_zero h
  rw [ιg_order] at hd
  have := Nat.le_of_dvd (by omega) hd
  have hn : (64 : Nat) < P256.n := by decide
  omega

/-- The table's points: entry `k` stands for `(2k + 1) G`. -/
def PtsOk (pts : Array point.Jacobian 32#usize) : Prop :=
  ∀ k < 32, ∃ x, pts.val[k]? = some x ∧ JE x ((2 * k + 1) • ι P256.curve.g)

/-- `jacobian_multiples` holds `G, 3G, …, 63G`. -/
theorem jacobian_multiples_spec : table.jacobian_multiples ⦃ pts => PtsOk pts ⦄ := by
  unfold table.jacobian_multiples
  step with generator_spec as ⟨g, hg⟩
  step with AE.jacobian hg as ⟨j, hj⟩
  step with JE.double hj as ⟨twice, htw⟩
  step with AE.jacobian hg as ⟨j1, hj1⟩
  unfold table.jacobian_multiples_loop
  apply loop.spec_decr_nat
    (fun (s : Array point.Jacobian 32#usize × Std.Usize) => 32 - s.2.val)
    (fun s => 1 ≤ s.2.val ∧ s.2.val ≤ 32 ∧
      ∀ k < s.2.val, ∃ x, s.1.val[k]? = some x ∧ JE x ((2 * k + 1) • ι P256.curve.g))
  · rintro ⟨t, m⟩ ⟨hm1, hm, ht⟩
    simp only at hm1 hm ht ⊢
    unfold table.jacobian_multiples_loop.body
    rw [table_entries_eq, bind_ok]
    split
    · have hm32 : m.val < 32 := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨pp, hpp⟩
      obtain ⟨x, hx, hxe⟩ := ht i1.val (by omega)
      have hpe : pp = x := by rw [hpp]; exact get_of_some hx
      subst hpe
      step with JE.add hxe htw as ⟨pp1, hpp1⟩
      rw [odd_step, show i1.val + 1 = m.val by omega] at hpp1
      step as ⟨a, ha⟩
      have hget : a.val[m.val]? = some pp1 := by
        rw [ha, Array.set_val_eq, getElem?_set_if _ _ _ _ (by rw [Array.length_eq]; scalar_tac),
          ite_eq_left rfl]
      step as ⟨pp2, hpp2⟩
      have hpe2 : pp2 = pp1 := by rw [hpp2]; exact get_of_some hget
      subst hpe2
      step with JE.is_identity hpp1 as ⟨b, hb⟩
      have hbf : b = false := by
        cases b
        · rfl
        · exact absurd (hb.mp rfl) (odd_ne_zero hm32)
      subst hbf
      rw [show massert (¬ false = true) = ok () by simp [massert], bind_ok]
      step as ⟨m1, hm1'⟩
      refine ⟨by omega, by omega, fun k hk => ?_, by omega⟩
      rw [ha, Array.set_val_eq, getElem?_set_if _ _ _ _ (by simp; omega)]
      by_cases hkm : k = m.val
      · rw [ite_eq_left hkm]
        exact ⟨pp2, rfl, by rw [hkm]; exact hpp1⟩
      · rw [ite_eq_right hkm]; exact ht k (by omega)
    · rw [WP.spec_ok]
      have : m.val = 32 := by scalar_tac
      rw [this] at ht
      exact ht
  · refine ⟨by simp, by simp, fun k hk => ?_⟩
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    exact ⟨j1, by simp [Array.repeat], by simpa using hj1⟩

/-! ## Batch inversion -/

/-- `Z` of entry `k`. -/
noncomputable def zAt (pts : Array point.Jacobian 32#usize) (k : Nat) : Z :=
  match pts.val[k]? with
  | some j => fe j.z
  | none => 1

/-- The product of `Z` over the entries before `k`. -/
noncomputable def zProd (pts : Array point.Jacobian 32#usize) (k : Nat) : Z :=
  ∏ i ∈ Finset.range k, zAt pts i

/-- Entry `k` of a table of nonzero points: affine, with `Z ≠ 0`. -/
theorem entry_affine {pts : Array point.Jacobian 32#usize} (hp : PtsOk pts) {k : Nat}
    (hk : k < 32) : ∃ j px py, pts.val[k]? = some j ∧ JRep j (.affine px py) ∧
      OnK bZ (.affine px py) ∧ ιZ (.affine px py) = (2 * k + 1) • ι P256.curve.g := by
  obtain ⟨j, hj, P, hjP, hP, hPe⟩ := hp k hk
  cases P with
  | infinity => exact absurd (by rw [← hPe]; rfl) (odd_ne_zero hk)
  | affine px py => exact ⟨j, px, py, hj, hjP, hP, hPe⟩

theorem zAt_ne {pts : Array point.Jacobian 32#usize} (hp : PtsOk pts) {k : Nat} (hk : k < 32) :
    zAt pts k ≠ 0 := by
  obtain ⟨j, px, py, hj, hjP, -, -⟩ := entry_affine hp hk
  simp only [zAt, hj]
  exact hjP.2.2.2.1

theorem zProd_ne {pts : Array point.Jacobian 32#usize} (hp : PtsOk pts) {k : Nat} (hk : k ≤ 32) :
    zProd pts k ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i hi => zAt_ne hp (by simp at hi; omega)

/-- The prefix products: entry `k` holds the product of `Z` before `k`. -/
def PrefixOk (pts : Array point.Jacobian 32#usize) (pre : Array (Array Std.U64 4#usize) 32#usize)
    (m : Nat) : Prop :=
  ∀ k < m, ∃ v, pre.val[k]? = some v ∧ Canon v ∧ fe v = zProd pts k

theorem odd_multiples_loop0_spec (pts : Array point.Jacobian 32#usize) :
    table.odd_multiples_loop0 pts (Array.repeat 32#usize ONE) ONE 0#usize ⦃ r =>
      r.2.2.val = 32 ∧ Canon r.2.1 ∧ fe r.2.1 = zProd pts 32 ∧ PrefixOk pts r.1 32 ⦄ := by
  unfold table.odd_multiples_loop0
  apply loop.spec_decr_nat
    (fun (s : Array (Array Std.U64 4#usize) 32#usize × Array Std.U64 4#usize × Std.Usize) =>
      32 - s.2.2.val)
    (fun s => s.2.2.val ≤ 32 ∧ Canon s.2.1 ∧ fe s.2.1 = zProd pts s.2.2.val ∧
      PrefixOk pts s.1 s.2.2.val)
  · rintro ⟨pre, run, m⟩ ⟨hm, hrun, erun, hpre⟩
    simp only at hm hrun erun hpre ⊢
    unfold table.odd_multiples_loop0.body
    rw [table_entries_eq, bind_ok]
    split
    · have hm32 : m.val < 32 := by scalar_tac
      step as ⟨a, ha⟩
      step as ⟨j, hj⟩
      step with ecc_p256.vartime.field.mul_spec run j.z hrun as ⟨run1, crun1, erun1⟩
      step as ⟨m1, hm1⟩
      refine ⟨by omega, crun1, ?_, fun k hk => ?_, by omega⟩
      · have hjz : zAt pts m.val = fe j.z := by
          have hs : pts.val[m.val]? = some j := by
            rw [hj, List.getElem?_eq_getElem]
          simp only [zAt, hs]
        rw [erun1, erun, hm1, zProd, zProd, Finset.prod_range_succ, hjz]
      · rw [ha, Array.set_val_eq, getElem?_set_if _ _ _ _ (by simp; omega)]
        by_cases hkm : k = m.val
        · rw [ite_eq_left hkm, hkm]
          exact ⟨run, rfl, hrun, erun⟩
        · rw [ite_eq_right hkm]; exact hpre k (by omega)
    · rw [WP.spec_ok]
      have : m.val = 32 := by scalar_tac
      rw [this] at erun hpre
      exact ⟨this, hrun, erun, hpre⟩
  · refine ⟨by simp, canon_ONE, ?_, fun k hk => by simp at hk⟩
    rw [fe_ONE]; simp [zProd]

/-- The affine points already written: entries from `m` up stand for their odd multiples. -/
def OutOk (out : Array point.Affine 32#usize) (m : Nat) : Prop :=
  ∀ k, m ≤ k → k < 32 → ∃ a, out.val[k]? = some a ∧ AE a ((2 * k + 1) • ι P256.curve.g)

theorem odd_multiples_loop1_spec (pts : Array point.Jacobian 32#usize) (hp : PtsOk pts)
    (pre : Array (Array Std.U64 4#usize) 32#usize) (hpre : PrefixOk pts pre 32)
    (inv : Array Std.U64 4#usize) (hinv : Canon inv) (einv : fe inv = (zProd pts 32)⁻¹)
    (out : Array point.Affine 32#usize) :
    table.odd_multiples_loop1 pts pre 32#usize inv out ⦃ r => OutOk r 0 ⦄ := by
  unfold table.odd_multiples_loop1
  apply loop.spec_decr_nat
    (fun (s : Std.Usize × Array Std.U64 4#usize × Array point.Affine 32#usize) => s.1.val)
    (fun s => s.1.val ≤ 32 ∧ Canon s.2.1 ∧ fe s.2.1 = (zProd pts s.1.val)⁻¹ ∧
      OutOk s.2.2 s.1.val)
  · rintro ⟨m, iv, o⟩ ⟨hm, civ, eiv, ho⟩
    simp only at hm civ eiv ho ⊢
    unfold table.odd_multiples_loop1.body
    split
    · step as ⟨m1, hm1⟩
      have hmm : m1.val + 1 = m.val := by scalar_tac
      have hm1' : m1.val < 32 := by omega
      step as ⟨v, hv⟩
      obtain ⟨v', hv', cv, ev⟩ := hpre m1.val hm1'
      have hvv : v = v' := by rw [hv]; exact get_of_some hv'
      subst hvv
      step with ecc_p256.vartime.field.mul_spec iv v civ as ⟨zi, czi, ezi⟩
      step as ⟨j, hj⟩
      obtain ⟨j', px, py, hj', hjP, hP, hPe⟩ := entry_affine hp hm1'
      have hjj : j = j' := by rw [hj]; exact get_of_some hj'
      subst hjj
      obtain ⟨cjx, cjy, cjz, hz0, hX, hY⟩ := hjP
      step with ecc_p256.vartime.field.mul_spec iv j.z civ as ⟨iv1, civ1, eiv1⟩
      step with ecc_p256.vartime.field.square_spec zi czi as ⟨zi2, czi2, ezi2⟩
      step with ecc_p256.vartime.field.mul_spec j.x zi2 cjx as ⟨a1, ca1, ea1⟩
      step with ecc_p256.vartime.field.mul_spec zi2 zi czi2 as ⟨a2, ca2, ea2⟩
      step with ecc_p256.vartime.field.mul_spec j.y a2 cjy as ⟨a3, ca3, ea3⟩
      have hzAt : zAt pts m1.val = fe j.z := by simp only [zAt, hj']
      have hsplit : zProd pts m.val = zProd pts m1.val * fe j.z := by
        rw [zProd, zProd, ← hmm, Finset.prod_range_succ, hzAt]
      have hpn := zProd_ne hp (k := m1.val) (by omega)
      have ezi' : fe zi = (fe j.z)⁻¹ := by
        rw [ezi, eiv, ev, hsplit, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hpn, one_mul]
      have ea1' : fe a1 = px := by
        rw [ea1, ezi2, ezi', hX]; field_simp
      have ea3' : fe a3 = py := by
        rw [ea3, ea2, ezi2, ezi', hY]; field_simp
      have hae : AE ({ x := a1, y := a3 } : point.Affine) ((2 * m1.val + 1) • ι P256.curve.g) := by
        refine ⟨ca1, ca3, ?_, ?_⟩
        · show OnK bZ (.affine (fe a1) (fe a3)); rw [ea1', ea3']; exact hP
        · show ιZ (.affine (fe a1) (fe a3)) = _; rw [ea1', ea3']; exact hPe
      step as ⟨o1, ho1⟩
      have hget : o1.val[m1.val]? = some { x := a1, y := a3 } := by
        rw [ho1, Array.set_val_eq, getElem?_set_if _ _ _ _ (by simp; omega), ite_eq_left rfl]
      step as ⟨a4, ha4⟩
      have ha4e : a4 = { x := a1, y := a3 } := by rw [ha4]; exact get_of_some hget
      subst ha4e
      step with jacobian_spec ({ x := a1, y := a3 } : point.Affine) ca1 ca3 as ⟨j1, hj1⟩
      step with x_is_spec j1 (.affine (fe a1) (fe a3)) hj1 a1 ca1 as ⟨b, hb⟩
      have hbt : b = true := hb.mpr ⟨_, rfl⟩
      subst hbt
      rw [show massert (true = true) = ok () by simp [massert], bind_ok, WP.spec_ok]
      refine ⟨by simp only; omega, civ1, ?_, fun k hk1 hk2 => ?_, by simp only; omega⟩
      · rw [eiv1, eiv, hsplit, mul_inv, mul_assoc, inv_mul_cancel₀ hz0, mul_one]
      · simp only at hk1 hk2
        rw [ho1, Array.set_val_eq, getElem?_set_if _ _ _ _ (by simp; omega)]
        by_cases hkm : k = m1.val
        · rw [ite_eq_left hkm, hkm]
          exact ⟨_, rfl, hae⟩
        · rw [ite_eq_right hkm]; exact ho k (by omega) hk2
    · rw [WP.spec_ok]
      have : m.val = 0 := by scalar_tac
      rw [this] at ho
      exact ho
  · exact ⟨by simp, hinv, einv, fun k hk1 hk2 => by simp at hk1; omega⟩

/-- **`odd_multiples` holds `G, 3G, …, 63G` in affine form.** -/
theorem odd_multiples_spec : table.odd_multiples ⦃ t => OutOk t 0 ⦄ := by
  unfold table.odd_multiples
  step with jacobian_multiples_spec as ⟨pts, hp⟩
  step with odd_multiples_loop0_spec pts
  have hm' : entry = 32#usize := UScalar.eq_of_val_eq (by rw [prefix1_post]; simp)
  subst hm'
  step with ecc_p256.vartime.field.invert_spec running prefix1_post1 as ⟨inv, cinv, einv⟩
  rw [prefix1_post2] at einv
  step with generator_spec as ⟨g, hg⟩
  exact odd_multiples_loop1_spec pts hp prefix1 prefix1_post3 inv cinv einv _

theorem g_odd_spec : table.G_ODD ⦃ t => OutOk t 0 ⦄ := by
  unfold table.G_ODD
  exact odd_multiples_spec

end ecc_p256.vartime
