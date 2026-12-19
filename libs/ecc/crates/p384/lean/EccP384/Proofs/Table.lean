/-
`src/base_table.rs` against the comb table's specification.

`BASE_TABLE` converts `data.rs`'s `BASE_POINTS` to field elements and checks each entry against
the curve equation. With `BaseTable.basePoints_spec` every check passes, so the table is built,
and entry `j` of row `i` stands for `(j + 1) 2^(56 i) G`.
-/
import EccP384.Proofs.Point
import EccP384.Proofs.Smul
import EccField.Proofs.Choice

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccP384.Group EccP384.Curve

namespace ecc_p384

/-! ## Masks -/

theorem from_eq_spec (a b : Std.U64) :
    _root_.ct_choice.choice.Choice.from_eq a b
      ⦃ c => _root_.ecc_field.IsMask c ∧ (c.val ≠ 0 ↔ a = b) ⦄ :=
    _root_.ecc_field.choice_from_eq_spec a b

theorem to_bool_spec (c : _root_.ct_choice.choice.Choice) :
    _root_.ct_choice.choice.Choice.to_bool c = ok (decide (c.val ≠ 0)) := by
  unfold _root_.ct_choice.choice.Choice.to_bool
  rw [_root_.ecc_field.bne_zero]

/-! ## `data.rs`'s limbs -/

theorem limbSum_digits (l : List Std.U64) (v n : Nat)
    (h : ∀ k < n, (l.getD k 0#u64).val = v / 2^(64*k) % 2^64) :
    _root_.ecc_field.limbSum l n = v % 2^(64*n) := by
  induction n with
  | zero => simp [_root_.ecc_field.limbSum_zero, Nat.mod_one]
  | succ n ih =>
    rw [_root_.ecc_field.limbSum_succ, ih (fun k hk => h k (by omega)), h n (by omega),
      show 64*(n+1) = 64*n + 64 by ring, pow_add, Nat.mod_mul]
    ring

theorem val_limbsOf (v : Nat) (hv : v < 2^384) :
    _root_.ecc_field.val (EccP384.BaseTable.limbsOf v) = v := by
  unfold _root_.ecc_field.val
  rw [show (6#usize).val = 6 from rfl, limbSum_digits _ v 6 (fun k hk => ?_), Nat.mod_eq_of_lt hv]
  have hl : (EccP384.BaseTable.limbsOf v).val = List.ofFn fun (k : Fin 6) =>
      (⟨BitVec.ofNat 64 (v >>> (64 * k.val))⟩ : Std.U64) := rfl
  rw [hl, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hk, Option.getD_some]
  show (BitVec.ofNat 64 (v >>> (64 * k))).toNat = _
  rw [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]

/-! ## The curve equation -/

theorem doubleB (x : FeB) (a : P384.Fp) (hx : ReprB x a) :
    ecc_field.element.Fe.double field.BaseField.Insts.Ecc_fieldElementFieldParams6 x
      ⦃ z => ReprB z (a + a) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := base_modulus
  exact double_q _ m hm hv hp x a hx

theorem ct_eqB (x y : FeB) (a b : P384.Fp) (hx : ReprB x a) (hy : ReprB y b) :
    ecc_field.element.Fe.ct_eq field.BaseField.Insts.Ecc_fieldElementFieldParams6 x y
      ⦃ c => _root_.ecc_field.IsMask c ∧ (c.val ≠ 0 ↔ a = b) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := base_modulus
  exact ct_eq_q _ m hm hv hp x y a b hx hy

theorem eq_vartimeB (x y : FeB) (a b : P384.Fp) (hx : ReprB x a) (hy : ReprB y b) :
    ecc_field.element.Fe.eq_vartime field.BaseField.Insts.Ecc_fieldElementFieldParams6 x y
      ⦃ r => (r = true ↔ a = b) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := base_modulus
  exact eq_vartime_q _ m hm hv hp x y a b hx hy

theorem equation_right_spec {x : FeB} {a : P384.curve.F} (hx : ReprB x a) :
    point.equation_right x ⦃ r => ReprB r (a * a * a + P384.curve.aF * a + P384.curve.bF) ⦄ := by
  unfold point.equation_right
  step with doubleB _ _ hx as ⟨d, hd⟩
  step with addB _ _ _ _ hd hx as ⟨t, ht⟩
  step with square_spec _ _ hx as ⟨s, hs⟩
  step with mul_spec _ _ _ _ hs hx as ⟨c3, hc3⟩
  step with subB _ _ _ _ hc3 ht as ⟨u, hu⟩
  step with B_spec as ⟨bb, hbb⟩
  apply spec_mono (addB _ _ _ _ hu hbb)
  intro r hr
  have : a * a * a - (a + a + a) + P384.curve.bF = a * a * a + P384.curve.aF * a + P384.curve.bF := by
    apply toZ_injective
    simp only [toZ_add, toZ_sub, toZ_mul, toZ_aF]
    ring
  rwa [← this]

/-- `satisfies_equation` is a mask, set exactly for a point of the curve. -/
theorem satisfies_equation_spec {x y : FeB} {a b : P384.curve.F} (hx : ReprB x a) (hy : ReprB y b) :
    point.satisfies_equation x y ⦃ c => _root_.ecc_field.IsMask c ∧
      (c.val ≠ 0 ↔ P384.curve.onCurve (.affine a b) = true) ⦄ := by
  unfold point.satisfies_equation
  step with square_spec _ _ hy as ⟨f, hf⟩
  step with equation_right_spec hx as ⟨r, hr⟩
  apply spec_mono (ct_eqB _ _ _ _ hf hr)
  rintro c ⟨hc, hiff⟩
  refine ⟨hc, hiff.trans ?_⟩
  simp only [Curve.onCurve, Curve.satisfiesEquation, decide_eq_true_eq]
  exact Iff.rfl

/-- `satisfies_equation_vartime` is `true` exactly for a point of the curve. -/
theorem satisfies_equation_vartime_spec {x y : FeB} {a b : P384.curve.F} (hx : ReprB x a)
    (hy : ReprB y b) :
    point.satisfies_equation_vartime x y
      ⦃ r => (r = true ↔ P384.curve.onCurve (.affine a b) = true) ⦄ := by
  unfold point.satisfies_equation_vartime
  step with square_spec _ _ hy as ⟨f, hf⟩
  step with equation_right_spec hx as ⟨r, hr⟩
  apply spec_mono (eq_vartimeB _ _ _ _ hf hr)
  intro c hc
  refine hc.trans ?_
  simp only [Curve.onCurve, Curve.satisfiesEquation, decide_eq_true_eq]
  exact Iff.rfl

/-! ## The table -/

/-- The coordinates of entry `j` of row `i`. -/
def entryX (i j : Nat) : P384.curve.F := Fp.ofNat ((EccP384.BaseTable.basePoints[i]!)[j]!).1
def entryY (i j : Nat) : P384.curve.F := Fp.ofNat ((EccP384.BaseTable.basePoints[i]!)[j]!).2

/-- `ent` holds entry `j` of row `i`. -/
def EntryRepr (ent : Array FeB 2#usize) (i j : Nat) : Prop :=
  ∃ x y, ent.val = [x, y] ∧ ReprB x (entryX i j) ∧ ReprB y (entryY i j)

/-- The first `k` entries of `row` hold row `i`'s. -/
def RowRepr (row : Array (Array FeB 2#usize) 8#usize) (i k : Nat) : Prop :=
  ∀ j < k, ∃ ent, row.val[j]? = some ent ∧ EntryRepr ent i j

/-- The first `k` rows of `t` hold the table's. -/
def TableRepr (t : Array (Array (Array FeB 2#usize) 8#usize) 7#usize) (k : Nat) : Prop :=
  ∀ i < k, ∃ row, t.val[i]? = some row ∧ RowRepr row i 8

theorem entry_onC {i j : Nat} (hi : i < 7) (hj : j < 8) :
    P384.curve.onCurve (.affine (entryX i j) (entryY i j)) = true := (base_entry hi hj).1

theorem entry_lt {i j : Nat} (hi : i < 7) (hj : j < 8) :
    ((EccP384.BaseTable.basePoints[i]!)[j]!).1 < P384.p ∧
      ((EccP384.BaseTable.basePoints[i]!)[j]!).2 < P384.p := by
  obtain ⟨h1, h2, -⟩ := EccP384.BaseTable.basePoints_spec i hi j hj
  exact ⟨h1, h2⟩

theorem p_lt : P384.p < 2^384 := by decide +kernel

theorem base_points_eq :
    base_table.data.BASE_POINTS = ok (Array.make 7#usize (List.ofFn fun (i : Fin 7) =>
      Array.make 8#usize (List.ofFn fun (j : Fin 8) =>
        let e := (EccP384.BaseTable.basePoints[i.val]!)[j.val]!
        Array.make 2#usize [EccP384.BaseTable.limbsOf e.1, EccP384.BaseTable.limbsOf e.2]))) :=
  rfl

/-- The entry `data.rs` holds at row `i`, column `j`: the two coordinates' limbs. -/
theorem base_points_spec : base_table.data.BASE_POINTS ⦃ bp => ∀ i < 7, ∀ j < 8,
    ∃ ri, bp.val[i]? = some ri ∧ ∃ e, ri.val[j]? = some e ∧
      e.val = [EccP384.BaseTable.limbsOf ((EccP384.BaseTable.basePoints[i]!)[j]!).1,
        EccP384.BaseTable.limbsOf ((EccP384.BaseTable.basePoints[i]!)[j]!).2] ⦄ := by
  rw [base_points_eq, WP.spec_ok]
  intro i hi j hj
  refine ⟨Array.make 8#usize (List.ofFn fun (j : Fin 8) =>
      Array.make 2#usize
        [EccP384.BaseTable.limbsOf ((EccP384.BaseTable.basePoints[i]!)[j.val]!).1,
          EccP384.BaseTable.limbsOf ((EccP384.BaseTable.basePoints[i]!)[j.val]!).2]), ?_, Array.make 2#usize
    [EccP384.BaseTable.limbsOf ((EccP384.BaseTable.basePoints[i]!)[j]!).1,
      EccP384.BaseTable.limbsOf ((EccP384.BaseTable.basePoints[i]!)[j]!).2], ?_, Array.make_val _ _ _⟩
  · rw [Array.make_val, List.getElem?_ofFn, dite_cond_eq_true (eq_true hi)]
  · rw [Array.make_val, List.getElem?_ofFn, dite_cond_eq_true (eq_true hj)]

theorem fromConstB (value : Array Std.U64 6#usize) (hval : _root_.ecc_field.val value < P384.p) :
    ecc_field.element.Fe.from_canonical_const field.BaseField.Insts.Ecc_fieldElementFieldParams6
      value ⦃ x => ReprB x (Fp.ofNat (_root_.ecc_field.val value)) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := base_modulus
  exact from_canonical_const_q _ m hm hv hp value hval

theorem table_row_loop_spec (row : Std.Usize) (hrow : row.val < 7)
    (table : Array (Array (Array FeB 2#usize) 8#usize) 7#usize) (entry : Std.Usize)
    (he : entry.val ≤ 8) (ht : TableRepr table row.val)
    (hr : ∃ r, table.val[row.val]? = some r ∧ RowRepr r row.val entry.val) :
    base_table.base_table_loop0_loop0 table row entry ⦃ t => TableRepr t (row.val + 1) ⦄ := by
  unfold base_table.base_table_loop0_loop0
  apply loop.spec_decr_nat
    (fun (x : Array (Array (Array FeB 2#usize) 8#usize) 7#usize × Std.Usize) => 8 - x.2.val)
    (fun x => x.2.val ≤ 8 ∧ TableRepr x.1 row.val ∧
      ∃ r, x.1.val[row.val]? = some r ∧ RowRepr r row.val x.2.val)
  · rintro ⟨table, entry⟩ ⟨he, ht, r, hr, hrr⟩
    simp only at he ht hr hrr ⊢
    unfold base_table.base_table_loop0_loop0.body
    rw [show base_table.ROW_ENTRIES = 8#usize by unfold base_table.ROW_ENTRIES; rfl]
    split
    · rename_i hlt
      have hj : entry.val < 8 := by scalar_tac
      step with base_points_spec as ⟨bp, hbp⟩
      obtain ⟨ri, hri, e, hei, hev⟩ := hbp row.val hrow entry.val hj
      clear hbp
      step as ⟨a1, ha1⟩
      have ha1' : a1 = ri := by
        rw [List.getElem?_eq_getElem (by scalar_tac)] at hri
        rw [ha1]; exact Option.some.inj hri
      subst ha1'
      step as ⟨a2, ha2⟩
      have ha2' : a2 = e := by
        rw [List.getElem?_eq_getElem (by scalar_tac)] at hei
        rw [ha2]; exact Option.some.inj hei
      subst ha2'
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      obtain ⟨hlx, hly⟩ := entry_lt hrow hj
      have hxv : x = EccP384.BaseTable.limbsOf
          ((EccP384.BaseTable.basePoints[row.val]!)[entry.val]!).1 := by
        rw [hx]; simp only [hev, List.getElem_cons_zero]
      have hyv : y = EccP384.BaseTable.limbsOf
          ((EccP384.BaseTable.basePoints[row.val]!)[entry.val]!).2 := by
        rw [hy]; simp only [hev, List.getElem_cons_succ, List.getElem_cons_zero]
      step with fromConstB x (by rw [hxv, val_limbsOf _ (by have := p_lt; omega)]; exact hlx)
        as ⟨x1, hx1⟩
      step with fromConstB y (by rw [hyv, val_limbsOf _ (by have := p_lt; omega)]; exact hly)
        as ⟨y1, hy1⟩
      rw [hxv, val_limbsOf _ (by have := p_lt; omega)] at hx1
      rw [hyv, val_limbsOf _ (by have := p_lt; omega)] at hy1
      step with satisfies_equation_vartime_spec hx1 hy1 as ⟨c, hci⟩
      have hcn : c = true := hci.mpr (entry_onC hrow hj)
      simp only [hcn, decide_true, massert, ↓reduceIte, bind_ok]
      step as ⟨a3, back, ha3, hback⟩
      step as ⟨a4, ha4⟩
      step as ⟨entry1, hentry1⟩
      have hlen : (table.val).length = 7 := by simp
      have hra : r = a3 := by
        rw [List.getElem?_eq_getElem (by omega)] at hr
        rw [ha3]; exact (Option.some.inj hr).symm
      subst hra
      have hx1' : ReprB x1 (entryX row.val entry.val) := hx1
      have hy1' : ReprB y1 (entryY row.val entry.val) := hy1
      have hrlen : (r.val).length = 8 := by simp
      refine ⟨by omega, ?_, ⟨a4, ?_, ?_⟩, by omega⟩
      · intro i hi
        obtain ⟨rw', h1, h2⟩ := ht i hi
        refine ⟨rw', ?_, h2⟩
        rw [hback, Array.set_val_eq, List.getElem?_set_ne (by omega)]
        exact h1
      · rw [hback, Array.set_val_eq, List.getElem?_set_self (by omega)]
      · intro j hj
        by_cases hje : j = entry.val
        · subst hje
          refine ⟨Array.make 2#usize [x1, y1], ?_, x1, y1, Array.make_val _ _ _, hx1', hy1'⟩
          rw [ha4, Array.set_val_eq, List.getElem?_set_self (by omega)]
        · obtain ⟨ent, h1, h2⟩ := hrr j (by omega)
          refine ⟨ent, ?_, h2⟩
          rw [ha4, Array.set_val_eq, List.getElem?_set_ne (Ne.symm hje)]
          exact h1
    · rw [WP.spec_ok]
      have he8 : entry.val = 8 := by scalar_tac
      intro i hi
      by_cases hir : i = row.val
      · subst hir
        rw [he8] at hrr
        exact ⟨r, hr, hrr⟩
      · exact ht i (by omega)
  · exact ⟨he, ht, hr⟩


theorem table_loop_spec (table : Array (Array (Array FeB 2#usize) 8#usize) 7#usize)
    (row : Std.Usize) (hrow : row.val ≤ 7) (ht : TableRepr table row.val) :
    base_table.base_table_loop0 table row ⦃ t => TableRepr t 7 ⦄ := by
  unfold base_table.base_table_loop0
  apply loop.spec_decr_nat
    (fun (x : Array (Array (Array FeB 2#usize) 8#usize) 7#usize × Std.Usize) => 7 - x.2.val)
    (fun x => x.2.val ≤ 7 ∧ TableRepr x.1 x.2.val)
  · rintro ⟨table, row⟩ ⟨hrow, ht⟩
    simp only at hrow ht ⊢
    unfold base_table.base_table_loop0.body
    rw [show base_table.BASE_ROWS = 7#usize by unfold base_table.BASE_ROWS; rfl]
    split
    · have hr7 : row.val < 7 := by scalar_tac
      step with table_row_loop_spec row hr7 table 0#usize (by simp) ht
        ⟨table.val[row.val]'(by scalar_tac), List.getElem?_eq_getElem _, fun j hj => by simp at hj⟩
        as ⟨t1, ht1⟩
      step as ⟨row1, hrow1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [show row1.val = row.val + 1 by scalar_tac]
      exact ht1
    · rw [WP.spec_ok]
      have : row.val = 7 := by scalar_tac
      exact (this ▸ ht : TableRepr table 7)
  · exact ⟨hrow, ht⟩

/-- **`BASE_TABLE`**: every entry's check passes, and entry `j` of row `i` holds the coordinates
of `(j + 1) 2^(56 i) G`. -/
theorem base_table_spec : base_table.BASE_TABLE ⦃ t => TableRepr t 7 ⦄ := by
  unfold base_table.BASE_TABLE base_table.base_table
  step with zeroB as ⟨z, hz⟩
  exact table_loop_spec _ 0#usize (by simp) (fun i hi => by simp at hi)

end ecc_p384
