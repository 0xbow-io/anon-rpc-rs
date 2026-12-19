/-
`src/base_table.rs` against the comb table's specification.

`BASE_TABLE` converts `data.rs`'s `BASE_POINTS` to field elements and checks each entry against
the curve equation. With `BaseTable.basePoints_spec` every check passes, so the table is built,
and entry `j` of row `i` stands for `(j + 1) 256^i G`.
-/
import EccK256.Proofs.Point
import EccK256.Proofs.Smul

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccK256.Group EccK256.Curve

namespace ecc_k256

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

theorem val_limbsOf (v : Nat) (hv : v < 2^256) :
    _root_.ecc_field.val (EccK256.BaseTable.limbsOf v) = v := by
  unfold _root_.ecc_field.val
  rw [show (4#usize).val = 4 from rfl, limbSum_digits _ v 4 (fun k hk => ?_), Nat.mod_eq_of_lt hv]
  have hl : (EccK256.BaseTable.limbsOf v).val = List.ofFn fun (k : Fin 4) =>
      (⟨BitVec.ofNat 64 (v >>> (64 * k.val))⟩ : Std.U64) := rfl
  rw [hl, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hk, Option.getD_some]
  show (BitVec.ofNat 64 (v >>> (64 * k))).toNat = _
  rw [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]

/-! ## The table -/

/-- The coordinates of entry `j` of row `i`. -/
def entryX (i j : Nat) : Secp256k1.curve.F := Fp.ofNat ((EccK256.BaseTable.basePoints[i]!)[j]!).1
def entryY (i j : Nat) : Secp256k1.curve.F := Fp.ofNat ((EccK256.BaseTable.basePoints[i]!)[j]!).2

/-- `ent` holds entry `j` of row `i`: the four limbs of `x`, then those of `y`. -/
def EntryRepr (ent : Array Std.U64 8#usize) (i j : Nat) : Prop :=
  ∀ w < 4, ent.val.getD w 0#u64 = (EccK256.BaseTable.limbsOf
      ((EccK256.BaseTable.basePoints[i]!)[j]!).1).val.getD w 0#u64 ∧
    ent.val.getD (4 + w) 0#u64 = (EccK256.BaseTable.limbsOf
      ((EccK256.BaseTable.basePoints[i]!)[j]!).2).val.getD w 0#u64

/-- The first `k` entries of `row` hold row `i`'s. -/
def RowRepr (row : Array (Array Std.U64 8#usize) 8#usize) (i k : Nat) : Prop :=
  ∀ j < k, ∃ ent, row.val[j]? = some ent ∧ EntryRepr ent i j

/-- The first `k` rows of `t` hold the table's. -/
def TableRepr (t : Array (Array (Array Std.U64 8#usize) 8#usize) 33#usize) (k : Nat) : Prop :=
  ∀ i < k, ∃ row, t.val[i]? = some row ∧ RowRepr row i 8

theorem entry_onC {i j : Nat} (hi : i < 33) (hj : j < 8) :
    Secp256k1.curve.onCurve (.affine (entryX i j) (entryY i j)) = true := (base_entry hi hj).1

theorem entry_lt {i j : Nat} (hi : i < 33) (hj : j < 8) :
    ((EccK256.BaseTable.basePoints[i]!)[j]!).1 < Secp256k1.p ∧
      ((EccK256.BaseTable.basePoints[i]!)[j]!).2 < Secp256k1.p := by
  exact (EccK256.BaseTable.rows_ok i hi).1 j hj

theorem p_lt : Secp256k1.p < 2^256 := by decide +kernel

/-- The entry `data.rs` holds at row `i`, column `j`: the two coordinates' limbs. -/
theorem base_points_spec : base_table.data.BASE_POINTS ⦃ bp => ∀ i < 33, ∀ j < 8,
    ∃ ri, bp.val[i]? = some ri ∧ ∃ e, ri.val[j]? = some e ∧
      e.val = [EccK256.BaseTable.limbsOf ((EccK256.BaseTable.basePoints[i]!)[j]!).1,
        EccK256.BaseTable.limbsOf ((EccK256.BaseTable.basePoints[i]!)[j]!).2] ⦄ := by
  unfold base_table.data.BASE_POINTS
  rw [WP.spec_ok]
  intro i hi j hj
  rw [Array.make_val, List.getElem?_ofFn, dite_cond_eq_true (eq_true hi)]
  refine ⟨_, rfl, ?_⟩
  rw [Array.make_val, List.getElem?_ofFn, dite_cond_eq_true (eq_true hj)]
  exact ⟨_, rfl, Array.make_val _ _ _⟩

/-- The words `y`'s copy leaves alone, and the one it writes. -/
theorem getD_set (l : List Std.U64) (i k : Nat) (x : Std.U64) (hi : i < l.length) :
    (l.set i x).getD k 0#u64 = if k = i then x else l.getD k 0#u64 :=
  _root_.ecc_field.getD_set_eq l i k x 0#u64 hi

/-- The innermost loop writes `x`'s limbs, then `y`'s, into entry `entry` of row `row` and
leaves the rest of the table alone. -/
theorem table_word_loop_spec (row entry : Std.Usize) (hrow : row.val < 33) (he : entry.val < 8)
    (x y : Array Std.U64 4#usize)
    (table : Array (Array (Array Std.U64 8#usize) 8#usize) 33#usize)
    (r : Array (Array Std.U64 8#usize) 8#usize) (hr : table.val[row.val]? = some r) :
    base_table.base_table_loop0_loop0_loop0 table row entry x y 0#usize ⦃ t =>
      ∃ (r' : Array (Array Std.U64 8#usize) 8#usize) (e : Array Std.U64 8#usize),
        t.val = table.val.set row.val r' ∧ r'.val = r.val.set entry.val e ∧
        ∀ w < 4, e.val.getD w 0#u64 = x.val.getD w 0#u64 ∧
          e.val.getD (4 + w) 0#u64 = y.val.getD w 0#u64 ⦄ := by
  unfold base_table.base_table_loop0_loop0_loop0
  have htl : table.val.length = 33 := by simp
  have hrl : r.val.length = 8 := by simp
  apply loop.spec_decr_nat
    (fun (z : Array (Array (Array Std.U64 8#usize) 8#usize) 33#usize × Std.Usize) => 4 - z.2.val)
    (fun z => z.2.val ≤ 4 ∧
      ∃ (r' : Array (Array Std.U64 8#usize) 8#usize) (e : Array Std.U64 8#usize),
        z.1.val = table.val.set row.val r' ∧ r'.val = r.val.set entry.val e ∧
        ∀ w < z.2.val, e.val.getD w 0#u64 = x.val.getD w 0#u64 ∧
          e.val.getD (4 + w) 0#u64 = y.val.getD w 0#u64)
  · rintro ⟨t, word⟩ ⟨hw, r1, e, ht, hr1, hinv⟩
    simp only at hw ht hr1 hinv ⊢
    unfold base_table.base_table_loop0_loop0_loop0.body
    split
    · have hw4 : word.val < 4 := by scalar_tac
      have hel : e.val.length = 8 := by simp
      step as ⟨i, hi⟩
      step as ⟨a, ha⟩
      have ha' : a = r1 := by rw [ha]; simp only [ht, List.getElem_set_self]
      step as ⟨_, _⟩
      step as ⟨a1, b1, ha1, hb1⟩
      have ha1' : a1 = r1 := by rw [ha1]; simp only [ht, List.getElem_set_self]
      step as ⟨a2, b2, ha2, hb2⟩
      have ha2' : a2 = e := by rw [ha2]; simp only [ha1', hr1, List.getElem_set_self]
      step as ⟨a3, ha3⟩
      step as ⟨i1, hi1⟩
      step as ⟨a5, ha5⟩
      have ha5' : a5 = a1.set entry a3 := by
        rw [ha5, hb1, hb2]
        simp only [Array.set_val_eq, List.getElem_set_self]
      step
      step as ⟨i2, hi2⟩
      step as ⟨_, _⟩
      step as ⟨a6, b6, ha6, hb6⟩
      have ha6' : a6 = a1.set entry a3 := by
        rw [ha6, hb1, hb2]
        simp only [Array.set_val_eq, List.getElem_set_self]
      step as ⟨a7, b7, ha7, hb7⟩
      have ha7' : a7 = a3 := by
        rw [ha7]
        simp only [ha6', Array.set_val_eq, List.getElem_set_self]
      step as ⟨a8, ha8⟩
      step as ⟨word1, hword1⟩
      refine ⟨by omega, ⟨b7 a8, a8, ?_, ?_, ?_⟩, by omega⟩
      · rw [hb6, hb1, hb2]
        simp only [Array.set_val_eq, ht, List.set_set]
      · rw [hb7, ha6', ha1']
        simp only [Array.set_val_eq, hr1, List.set_set]
      · intro w hw'
        rw [ha8, ha7', ha3, ha2', hi1, hi]
        simp only [Array.set_val_eq]
        have hset (l : List Std.U64) (h8 : l.length = 8) (i m : Nat) (u : Std.U64) (hi : i < 8) :
            (l.set i u).getD m 0#u64 = if m = i then u else l.getD m 0#u64 :=
          getD_set l i m u (by omega)
        have hel' (u : Std.U64) : (e.val.set word.val u).length = 8 := by
          rw [List.length_set]; exact hel
        rw [hset _ (hel' _) _ _ _ (by omega), hset _ (hel' _) _ _ _ (by omega),
          hset _ hel _ _ _ (by omega), hset _ hel _ _ _ (by omega)]
        by_cases h : w = word.val
        · subst h
          rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega),
            _root_.ecc_field.getElem_eq_getD, _root_.ecc_field.getElem_eq_getD]
          exact ⟨rfl, rfl⟩
        · rw [ite_eq_right (by omega), ite_eq_right h, ite_eq_right (by omega),
            ite_eq_right (by omega)]
          exact hinv w (by omega)
    · rw [WP.spec_ok]
      have h4 : word.val = 4 := by scalar_tac
      rw [h4] at hinv
      exact ⟨r1, e, ht, hr1, hinv⟩
  · refine ⟨by simp, r, r.val[entry.val]'(by omega), ?_, ?_, by simp⟩
    · rw [List.getElem?_eq_getElem (by omega)] at hr
      rw [← Option.some.inj hr, List.set_getElem_self]
    · rw [List.set_getElem_self]

theorem table_row_loop_spec (row : Std.Usize) (hrow : row.val < 33)
    (table : Array (Array (Array Std.U64 8#usize) 8#usize) 33#usize) (entry : Std.Usize)
    (he : entry.val ≤ 8) (ht : TableRepr table row.val)
    (hr : ∃ r, table.val[row.val]? = some r ∧ RowRepr r row.val entry.val) :
    base_table.base_table_loop0_loop0 table row entry ⦃ t => TableRepr t (row.val + 1) ⦄ := by
  unfold base_table.base_table_loop0_loop0
  apply loop.spec_decr_nat
    (fun (x : Array (Array (Array Std.U64 8#usize) 8#usize) 33#usize × Std.Usize) => 8 - x.2.val)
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
      have hxv : x = EccK256.BaseTable.limbsOf
          ((EccK256.BaseTable.basePoints[row.val]!)[entry.val]!).1 := by
        rw [hx]; simp only [hev, List.getElem_cons_zero]
      have hyv : y = EccK256.BaseTable.limbsOf
          ((EccK256.BaseTable.basePoints[row.val]!)[entry.val]!).2 := by
        rw [hy]; simp only [hev, List.getElem_cons_succ, List.getElem_cons_zero]
      step with fromConstB x (by rw [hxv, val_limbsOf _ (by have := p_lt; omega)]; exact hlx)
        as ⟨x1, hx1⟩
      step with fromConstB y (by rw [hyv, val_limbsOf _ (by have := p_lt; omega)]; exact hly)
        as ⟨y1, hy1⟩
      rw [hxv, val_limbsOf _ (by have := p_lt; omega)] at hx1
      rw [hyv, val_limbsOf _ (by have := p_lt; omega)] at hy1
      step with satisfies_equation_vartime_spec _ _ _ _ hx1 hy1 as ⟨c, hci⟩
      have hcn : c = true := hci.mpr (entry_onC hrow hj)
      simp only [hcn, massert, ↓reduceIte, bind_ok]
      step with table_word_loop_spec row entry hrow hj x y table r hr as ⟨t', r', e', ht', hr', he'⟩
      step as ⟨entry1, hentry1⟩
      have hlen : (table.val).length = 33 := by simp
      have hrlen : (r.val).length = 8 := by simp
      refine ⟨by omega, ?_, ⟨r', ?_, ?_⟩, by omega⟩
      · intro i hi
        obtain ⟨rw', h1, h2⟩ := ht i hi
        refine ⟨rw', ?_, h2⟩
        rw [ht', List.getElem?_set_ne (by omega)]
        exact h1
      · rw [ht', List.getElem?_set_self (by omega)]
      · intro j hj'
        by_cases hje : j = entry.val
        · subst hje
          refine ⟨e', by rw [hr', List.getElem?_set_self (by omega)], ?_⟩
          intro w hw
          rw [(he' w hw).1, (he' w hw).2, hxv, hyv]
          exact ⟨rfl, rfl⟩
        · obtain ⟨ent, h1, h2⟩ := hrr j (by omega)
          refine ⟨ent, ?_, h2⟩
          rw [hr', List.getElem?_set_ne (Ne.symm hje)]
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


theorem table_loop_spec (table : Array (Array (Array Std.U64 8#usize) 8#usize) 33#usize)
    (row : Std.Usize) (hrow : row.val ≤ 33) (ht : TableRepr table row.val) :
    base_table.base_table_loop0 table row ⦃ t => TableRepr t 33 ⦄ := by
  unfold base_table.base_table_loop0
  apply loop.spec_decr_nat
    (fun (x : Array (Array (Array Std.U64 8#usize) 8#usize) 33#usize × Std.Usize) => 33 - x.2.val)
    (fun x => x.2.val ≤ 33 ∧ TableRepr x.1 x.2.val)
  · rintro ⟨table, row⟩ ⟨hrow, ht⟩
    simp only at hrow ht ⊢
    unfold base_table.base_table_loop0.body
    rw [show base_table.BASE_ROWS = 33#usize by unfold base_table.BASE_ROWS; rfl]
    split
    · have hr33 : row.val < 33 := by scalar_tac
      step with table_row_loop_spec row hr33 table 0#usize (by simp) ht
        ⟨table.val[row.val]'(by scalar_tac), List.getElem?_eq_getElem _, fun j hj => by simp at hj⟩
        as ⟨t1, ht1⟩
      step as ⟨row1, hrow1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [show row1.val = row.val + 1 by scalar_tac]
      exact ht1
    · rw [WP.spec_ok]
      have : row.val = 33 := by scalar_tac
      exact (this ▸ ht : TableRepr table 33)
  · exact ⟨hrow, ht⟩

/-- **`BASE_TABLE`**: every entry's check passes, and entry `j` of row `i` holds the coordinates
of `(j + 1) 256^i G`. -/
theorem base_table_spec : base_table.BASE_TABLE ⦃ t => TableRepr t 33 ⦄ := by
  unfold base_table.BASE_TABLE base_table.base_table
  exact table_loop_spec _ 0#usize (by simp) (fun i hi => by simp at hi)

end ecc_k256
