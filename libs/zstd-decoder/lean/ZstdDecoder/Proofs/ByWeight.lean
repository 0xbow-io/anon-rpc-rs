/-
`by_weight` (src/lib.rs), the counting sort of the symbols by weight that `Huffman::of` runs,
proved on the extracted code. It splits the first `4 * quarter` symbols into four parts of
`quarter`, counts each part's weights, lays the counts out weight by weight and part by part, and
writes each symbol to its place: the symbols of each weight end up in symbol order, and `starts`
holds where each weight's run begins.

The proofs index the 48 runs, of weights 0 to 11 and parts 0 to 3, by `j = 4 * weight + part`.
-/
module
public import ZstdDecoder.Proofs.Weights
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace zstd_decoder

/-- The weight `by_weight` files the symbol `s` under: its byte, modulo 16. -/
def wt (ws : List Std.U8) (s : Nat) : Nat := (ws.getD s 0#u8).val % 16

/-- How many of the first `a` symbols of part `p`, of `q` symbols each, have weight `w`. -/
def cnt (ws : List Std.U8) (q p w a : Nat) : Nat :=
  ((List.range a).filter fun a' => wt ws (q * p + a') = w).length

/-- The count of run `j`, weight `j / 4` in part `j % 4`, over the first `a` symbols of the part. -/
def cntJ (ws : List Std.U8) (q j a : Nat) : Nat := cnt ws q (j % 4) (j / 4) a

/-- Where run `j` starts: the counts of the runs before it. -/
def rankJ (ws : List Std.U8) (q j : Nat) : Nat := ((List.range j).map fun i => cntJ ws q i q).sum

/-- The shape of `counts` and `places`. -/
abbrev Grid := Std.Array (Std.Array Std.U8 16#usize) 4#usize

/-- The count `counts[p][w]`, or 0 outside the arrays. -/
def cell (c : Std.Array (Std.Array Std.U8 16#usize) 4#usize) (p w : Nat) : Nat :=
  (((c.val[p]?).bind fun r => r.val[w]?).map (·.val)).getD 0

theorem cnt_succ (ws : List Std.U8) (q p w a : Nat) :
    cnt ws q p w (a + 1) = cnt ws q p w a + if wt ws (q * p + a) = w then 1 else 0 := by
  simp only [cnt, List.range_succ, List.filter_append, List.length_append]
  split <;> simp_all

theorem cnt_le (ws : List Std.U8) (q p w a : Nat) : cnt ws q p w a ≤ a := by
  simp only [cnt]
  exact le_trans (List.length_filter_le _ _) (by simp)

theorem rankJ_succ (ws : List Std.U8) (q j : Nat) :
    rankJ ws q (j + 1) = rankJ ws q j + cntJ ws q j q := by
  simp [rankJ, List.range_succ]

theorem rankJ_mono (ws : List Std.U8) (q j j' : Nat) (h : j ≤ j') : rankJ ws q j ≤ rankJ ws q j' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih => rw [← Nat.add_assoc, rankJ_succ]; omega

/-- Runs lie apart: run `j` ends at or before run `j'` starts, for `j < j'`. -/
theorem rankJ_apart (ws : List Std.U8) (q j j' : Nat) (h : j < j') :
    rankJ ws q j + cntJ ws q j q ≤ rankJ ws q j' := by
  rw [← rankJ_succ]; exact rankJ_mono ws q _ _ h

/-- The value of `counts[p][w]` after `counts[part][w0] = v`. -/
theorem cell_set (c : Std.Array (Std.Array Std.U8 16#usize) 4#usize) (part w0 : Std.Usize)
    (v : Std.U8) (hp : part.val < 4) (hw : w0.val < 16) (p w : Nat) :
    cell (c.set part ((c.val[part.val]'(by simp; omega)).set w0 v)) p w =
      if p = part.val ∧ w = w0.val then v.val else cell c p w := by
  have hlen : ∀ r : Std.Array Std.U8 16#usize, r.val.length = 16 := fun r => by simp
  have hc : part.val < c.val.length := by simp; omega
  simp only [cell, Array.set_val_eq]
  by_cases hpp : p = part.val
  · subst hpp
    rw [List.getElem?_set_self hc, List.getElem?_eq_getElem hc]
    by_cases hww : w = w0.val
    · subst hww
      simp only [Option.bind_some, and_self, ite_true, Array.set_val_eq]
      rw [List.getElem?_set_self (by rw [hlen]; omega)]
      rfl
    · simp only [Option.bind_some, Array.set_val_eq, List.getElem?_set_ne (Ne.symm hww), hww,
        and_false, ite_false]
  · simp only [hpp, false_and, ite_false]
    rw [List.getElem?_set_ne (Ne.symm hpp)]

theorem cell_get (c : Std.Array (Std.Array Std.U8 16#usize) 4#usize) (p w : Nat) (hp : p < 4)
    (hw : w < 16) : cell c p w = ((c.val[p]'(by simp; omega)).val[w]'(by simp; omega)).val := by
  simp only [cell]
  rw [List.getElem?_eq_getElem (by simp; omega)]
  simp only [Option.bind_some]
  rw [List.getElem?_eq_getElem (by simp; omega)]
  rfl

theorem wt_get (ws : List Std.U8) (s : Nat) (h : s < ws.length) :
    wt ws s = (ws[s]'h).val % 16 := by
  simp [wt, List.getElem?_eq_getElem h]

theorem by_weight_WEIGHTS_val : by_weight.WEIGHTS.val = 16 := by unfold by_weight.WEIGHTS; rfl

/-- The symbol `quarter * part + at` of a part lies below 256, and its weight is `wt`'s. -/
theorem part_index (q p a : Nat) (hq : q ≤ 64) (hp : p < 4) (ha : a < q) : q * p + a < 256 := by
  have : q * p ≤ q * 3 := Nat.mul_le_mul_left q (by omega)
  omega

/-- What the first counting loop has done after `a` rounds and `part` parts of the next. -/
def Counted (ws : List Std.U8) (q a part : Nat) (c : Std.Array (Std.Array Std.U8 16#usize) 4#usize) :
    Prop :=
  ∀ p < 4, ∀ w < 16, cell c p w = cnt ws q p w (a + if p < part then 1 else 0)

/-- The inner counting loop counts the `at`-th symbol of each part. -/
theorem count_parts_spec (weights : Std.Array Std.U8 256#usize) (quarter : Std.Usize)
    (hq : quarter.val ≤ 64) (at' : Std.Usize) (hat : at'.val < quarter.val)
    (counts : Std.Array (Std.Array Std.U8 16#usize) 4#usize)
    (hc : Counted weights.val quarter.val at'.val 0 counts) :
    by_weight_loop0_loop0 weights quarter counts at' 0#usize ⦃ r =>
      Counted weights.val quarter.val at'.val 4 r ⦄ := by
  unfold by_weight_loop0_loop0
  refine loop_run _ (fun x : Std.Array (Std.Array Std.U8 16#usize) 4#usize × Std.Usize =>
      4 - x.2.val)
    (fun x => x.2.val ≤ 4 ∧ Counted weights.val quarter.val at'.val x.2.val x.1)
    (fun _ r => Counted weights.val quarter.val at'.val 4 r) ?_ _ ⟨by simp, hc⟩
  rintro ⟨c, part⟩ ⟨hpart, hcnt⟩
  dsimp only at hpart hcnt ⊢
  unfold by_weight_loop0_loop0.body
  simp only [lift, bind_ok]
  have hW := by_weight_WEIGHTS_val
  split
  · rename_i hlt
    have hp4 : part.val < 4 := by scalar_tac
    have hidx := part_index quarter.val part.val at'.val hq hp4 hat
    step*
    case hmax =>
      have hi5 : i5.val < 16 := by rw [i5_post, hW]; exact Nat.mod_lt _ (by norm_num)
      have hi6 : i6.val = cell c part.val i5.val := by
        rw [cell_get c _ _ hp4 hi5, i6_post, a_post]
      have := hcnt part.val hp4 i5.val hi5
      have := cnt_le weights.val quarter.val part.val i5.val (at'.val + 0)
      simp only [Nat.lt_irrefl, ite_false] at *
      scalar_tac
    have hi2 : i2.val = quarter.val * part.val + at'.val := by
      rw [i2_post, i1_post, i_post, Nat.mod_eq_of_lt hidx]
    have hwt : i5.val = wt weights.val (quarter.val * part.val + at'.val) := by
      rw [i5_post, hW, fromUsizeU8_val, i3_post, wt_get _ _ (by simp; omega)]
      simp only [hi2]
    have hi5 : i5.val < 16 := by rw [i5_post, hW]; exact Nat.mod_lt _ (by norm_num)
    have hi6 : i6.val = cell c part.val i5.val := by
      rw [cell_get c _ _ hp4 hi5, i6_post, a_post]
    refine ⟨⟨by scalar_tac, ?_⟩, by scalar_tac, fun _ h => h⟩
    intro p hp w hw
    rw [index_mut_back_post, a2_post, a1_post, cell_set c part i5 i7 hp4 hi5 p w]
    have hold := hcnt p hp w hw
    split
    · rename_i he
      obtain ⟨rfl, rfl⟩ := he
      rw [i7_post, hi6, hcnt part.val hp4 i5.val hi5, part1_post]
      simp only [Nat.lt_irrefl, ite_false, Nat.add_zero, Nat.lt_succ_self, ite_true]
      rw [cnt_succ, ← hwt]
      simp
    · rename_i hne
      rw [hold, part1_post]
      by_cases hpp : p = part.val
      · subst hpp
        have hw' : w ≠ i5.val := fun h => hne ⟨rfl, h⟩
        simp only [Nat.lt_irrefl, ite_false, Nat.add_zero, Nat.lt_succ_self, ite_true]
        rw [cnt_succ, ← hwt]
        simp [Ne.symm hw']
      · have : (p < part.val) ↔ (p < part.val + 1) := by omega
        simp only [this]
  · rename_i hge
    step*
    simp only [Steps]
    have : part.val = 4 := by scalar_tac
    rw [this] at hcnt
    exact hcnt

/-- The counting loop counts each part's weights. -/
theorem count_spec (weights : Std.Array Std.U8 256#usize) (quarter : Std.Usize)
    (hq : quarter.val ≤ 64) :
    by_weight_loop0 weights quarter (Array.repeat 4#usize (Array.repeat 16#usize 0#u8)) 0#usize
      ⦃ r => ∀ p < 4, ∀ w < 16, cell r p w = cnt weights.val quarter.val p w quarter.val ⦄ := by
  unfold by_weight_loop0
  refine loop_run _ (fun x : Std.Array (Std.Array Std.U8 16#usize) 4#usize × Std.Usize =>
      quarter.val - x.2.val)
    (fun x => x.2.val ≤ quarter.val ∧ Counted weights.val quarter.val x.2.val 0 x.1)
    (fun _ r => ∀ p < 4, ∀ w < 16, cell r p w = cnt weights.val quarter.val p w quarter.val) ?_ _
    ⟨by simp, fun p hp w hw => by
      simp only [Nat.not_lt_zero, ite_false, Nat.add_zero, cnt, List.range_zero, List.filter_nil,
        List.length_nil, cell, Array.repeat_val]
      rw [List.getElem?_replicate_of_lt (by simp; omega)]
      simp only [Option.bind_some, Array.repeat_val]
      rw [List.getElem?_replicate_of_lt (by simp; omega)]
      rfl⟩
  rintro ⟨c, a⟩ ⟨ha, hcnt⟩
  dsimp only at ha hcnt ⊢
  unfold by_weight_loop0.body
  split
  · rename_i hlt
    have hc := count_parts_spec weights quarter hq a (by scalar_tac) c hcnt
    step*
    simp only [Steps]
    refine ⟨⟨by scalar_tac, fun p hp w hw => ?_⟩, by scalar_tac, fun _ h => h⟩
    rw [counts1_post p hp w hw, at1_post]
    simp [hp]
  · rename_i hge
    simp only [Steps, WP.spec_ok]
    have : a.val = quarter.val := by scalar_tac
    intro p hp w hw
    rw [hcnt p hp w hw, this]
    simp

/-- Each symbol has one weight below 16, so a part's counts add up to its symbols. -/
theorem cnt_sum16 (ws : List Std.U8) (q p a : Nat) :
    ((List.range 16).map fun w => cnt ws q p w a).sum = a := by
  induction a with
  | zero => simp [cnt]
  | succ a ih =>
    have h1 : ∀ x < 16, ((List.range 16).map fun w => if x = w then 1 else 0).sum = 1 := by
      decide
    have hx : wt ws (q * p + a) < 16 := Nat.mod_lt _ (by norm_num)
    simp only [cnt_succ]
    rw [List.sum_map_add, ih, h1 _ hx]

/-- Four runs on, past a whole weight. -/
theorem rankJ_four (ws : List Std.U8) (q w : Nat) :
    rankJ ws q (4 * (w + 1)) = rankJ ws q (4 * w) + cnt ws q 0 w q + cnt ws q 1 w q +
      cnt ws q 2 w q + cnt ws q 3 w q := by
  have e : 4 * (w + 1) = 4 * w + 1 + 1 + 1 + 1 := by omega
  rw [e, rankJ_succ, rankJ_succ, rankJ_succ, rankJ_succ]
  simp only [cntJ]
  have h0 : (4 * w) % 4 = 0 ∧ (4 * w) / 4 = w := by omega
  have h1 : (4 * w + 1) % 4 = 1 ∧ (4 * w + 1) / 4 = w := by omega
  have h2 : (4 * w + 1 + 1) % 4 = 2 ∧ (4 * w + 1 + 1) / 4 = w := by omega
  have h3 : (4 * w + 1 + 1 + 1) % 4 = 3 ∧ (4 * w + 1 + 1 + 1) / 4 = w := by omega
  rw [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- The start of weight `w`'s runs: every part's symbols of lower weight. -/
theorem rankJ_weight (ws : List Std.U8) (q w : Nat) :
    rankJ ws q (4 * w) = ((List.range w).map fun w' => cnt ws q 0 w' q + cnt ws q 1 w' q +
      cnt ws q 2 w' q + cnt ws q 3 w' q).sum := by
  induction w with
  | zero => simp [rankJ]
  | succ w ih => rw [rankJ_four, ih, List.range_succ, List.map_append, List.sum_append]; simp; omega

/-- All 64 runs hold every symbol of the four parts. -/
theorem rankJ_all (ws : List Std.U8) (q : Nat) : rankJ ws q 64 = 4 * q := by
  have := rankJ_weight ws q 16
  simp only [show 4 * 16 = 64 from rfl] at this
  rw [this]
  have e : ∀ f g h k : Nat → Nat, ((List.range 16).map fun w => f w + g w + h w + k w).sum =
      ((List.range 16).map f).sum + ((List.range 16).map g).sum + ((List.range 16).map h).sum +
        ((List.range 16).map k).sum := by
    intro f g h k; simp only [List.sum_map_add]
  rw [e, cnt_sum16, cnt_sum16, cnt_sum16, cnt_sum16]
  omega

theorem rankJ_le (ws : List Std.U8) (q j : Nat) (h : j ≤ 64) : rankJ ws q j ≤ 4 * q := by
  rw [← rankJ_all ws q]; exact rankJ_mono ws q _ _ h

/-- The runs from `j` up are empty when no symbol of the parts has a weight of `j / 4` or more. -/
theorem rankJ_high (ws : List Std.U8) (q : Nat) (hq : q ≤ 64)
    (h : ∀ s < 4 * q, wt ws s < 12) : rankJ ws q 48 = 4 * q := by
  have hz : ∀ i, 48 ≤ i → cntJ ws q i q = 0 := by
    intro i hi
    simp only [cntJ, cnt, List.length_eq_zero_iff, List.filter_eq_nil_iff, List.mem_range,
      decide_eq_true_eq]
    intro a ha
    have : q * (i % 4) + a < 4 * q := by
      have : q * (i % 4) ≤ q * 3 := Nat.mul_le_mul_left q (by omega)
      omega
    have := h _ this
    omega
  have : ∀ d, rankJ ws q (48 + d) = rankJ ws q 48 := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih => rw [← Nat.add_assoc, rankJ_succ, ih, hz _ (by omega), Nat.add_zero]
  rw [← this 16]
  exact rankJ_all ws q

/-- The places of the runs before `j`: their starts, capped at 255. -/
def Placed (ws : List Std.U8) (q j : Nat) (places : Std.Array (Std.Array Std.U8 16#usize) 4#usize) :
    Prop :=
  ∀ i < j, cell places (i % 4) (i / 4) = min (rankJ ws q i) 255

/-- The inner layout loop gives the four runs of `weight` their places. -/
theorem place_parts_spec (counts : Std.Array (Std.Array Std.U8 16#usize) 4#usize)
    (ws : List Std.U8) (q : Nat) (hq : q ≤ 64)
    (hcounts : ∀ p < 4, ∀ w < 16, cell counts p w = cnt ws q p w q)
    (weight : Std.Usize) (hw : weight.val < 12)
    (places : Std.Array (Std.Array Std.U8 16#usize) 4#usize) (before : Std.Usize)
    (hb : before.val = rankJ ws q (4 * weight.val)) (hp : Placed ws q (4 * weight.val) places) :
    by_weight_loop1_loop0 counts places before weight 0#usize ⦃ r =>
      r.2.val = rankJ ws q (4 * weight.val + 4) ∧ Placed ws q (4 * weight.val + 4) r.1 ⦄ := by
  unfold by_weight_loop1_loop0
  refine loop_run _ (fun x : Grid × Std.Usize × Std.Usize => 4 - x.2.2.val)
    (fun x : Grid × Std.Usize × Std.Usize => x.2.2.val ≤ 4 ∧
      x.2.1.val = rankJ ws q (4 * weight.val + x.2.2.val) ∧
      Placed ws q (4 * weight.val + x.2.2.val) x.1)
    (fun _ (r : Grid × Std.Usize) => r.2.val = rankJ ws q (4 * weight.val + 4) ∧
      Placed ws q (4 * weight.val + 4) r.1) ?_ _ ⟨by simp, by simpa using hb, by simpa using hp⟩
  rintro ⟨pl, bf, part⟩ ⟨hpart, hbf, hpl⟩
  dsimp only at hpart hbf hpl ⊢
  unfold by_weight_loop1_loop0.body
  simp only [lift, bind_ok]
  split
  · rename_i hlt
    have hp4 : part.val < 4 := by scalar_tac
    have hle := rankJ_le ws q (4 * weight.val + part.val) (by omega)
    have hcj : cell counts part.val weight.val = cntJ ws q (4 * weight.val + part.val) q := by
      rw [hcounts part.val hp4 weight.val (by omega)]
      simp only [cntJ]
      congr 1 <;> omega
    have hcl := cnt_le ws q part.val weight.val q
    rw [u8_try_from_usize]
    step*
    have hsat := u8_saturate bf
    have hi1 : i1.val = cntJ ws q (4 * weight.val + part.val) q := by
      rw [← hcj, cell_get counts _ _ hp4 (by omega), i1_post, a2_post]
    simp only [Steps]
    refine ⟨⟨by scalar_tac, ?_, ?_⟩, by scalar_tac, fun _ h => h⟩
    · rw [before1_post, fromUsizeU8_val, hi1, hbf, part1_post, ← Nat.add_assoc, rankJ_succ]
    · intro i hi
      rw [index_mut_back_post, a1_post, a_post, cell_set pl part weight _ hp4 (by omega)]
      rw [part1_post] at hi
      split
      · rename_i he
        have : i = 4 * weight.val + part.val := by omega
        rw [hsat, hbf, this]
      · rename_i hne
        have : i < 4 * weight.val + part.val := by
          rcases Nat.lt_or_ge i (4 * weight.val + part.val) with h | h
          · exact h
          · exfalso; apply hne; constructor <;> omega
        exact hpl i this
  · rename_i hge
    simp only [Steps, WP.spec_ok]
    have : part.val = 4 := by scalar_tac
    rw [this] at hbf hpl
    exact ⟨hbf, hpl⟩

/-- `starts[w]`, or 0 past the array. -/
def startOf (starts : Std.Array Std.Usize 13#usize) (w : Nat) : Nat :=
  (starts.val[w]?.map (·.val)).getD 0

theorem startOf_set (starts : Std.Array Std.Usize 13#usize) (w0 : Std.Usize) (v : Std.Usize)
    (h : w0.val < 13) (w : Nat) :
    startOf (starts.set w0 v) w = if w = w0.val then v.val else startOf starts w := by
  simp only [startOf, Array.set_val_eq]
  split
  · rename_i he; subst he; rw [List.getElem?_set_self (by simp; omega)]; rfl
  · rename_i hne; rw [List.getElem?_set_ne (Ne.symm hne)]

theorem huffman_bits_val : HUFFMAN_BITS.val = 11 := by unfold HUFFMAN_BITS; rfl

/-- The layout loop gives every run of weights 0 to 11 its place, and each weight its start. -/
theorem place_spec (counts : Grid) (ws : List Std.U8) (q : Nat) (hq : q ≤ 64)
    (hcounts : ∀ p < 4, ∀ w < 16, cell counts p w = cnt ws q p w q) :
    by_weight_loop1 counts (Array.repeat 4#usize (Array.repeat 16#usize 0#u8))
      (Array.repeat 13#usize 0#usize) 0#usize 0#usize ⦃ r =>
      r.2.2.val = rankJ ws q 48 ∧ Placed ws q 48 r.1 ∧
      ∀ w < 12, startOf r.2.1 w = rankJ ws q (4 * w) ⦄ := by
  unfold by_weight_loop1
  refine loop_run _ (fun x : Grid × Std.Array Std.Usize 13#usize × Std.Usize × Std.Usize =>
      12 - x.2.2.2.val)
    (fun x : Grid × Std.Array Std.Usize 13#usize × Std.Usize × Std.Usize => x.2.2.2.val ≤ 12 ∧
      x.2.2.1.val = rankJ ws q (4 * x.2.2.2.val) ∧ Placed ws q (4 * x.2.2.2.val) x.1 ∧
      ∀ w < x.2.2.2.val, startOf x.2.1 w = rankJ ws q (4 * w))
    (fun _ (r : Grid × Std.Array Std.Usize 13#usize × Std.Usize) =>
      r.2.2.val = rankJ ws q 48 ∧ Placed ws q 48 r.1 ∧
      ∀ w < 12, startOf r.2.1 w = rankJ ws q (4 * w)) ?_
    (Array.repeat 4#usize (Array.repeat 16#usize 0#u8), Array.repeat 13#usize 0#usize, 0#usize,
      0#usize)
    ⟨by simp, by simp [rankJ], fun i hi => absurd hi (by simp), fun w hw => absurd hw (by simp)⟩
  rintro ⟨pl, st, bf, weight⟩ ⟨hw, hbf, hpl, hst⟩
  dsimp only at hw hbf hpl hst ⊢
  unfold by_weight_loop1.body
  simp only [lift, bind_ok]
  have hcast : (UScalar.cast .Usize HUFFMAN_BITS).val = 11 := by
    rw [UScalar.cast_val_eq, huffman_bits_val]
    have := usize_bits_ge32
    exact Nat.mod_eq_of_lt (by omega)
  split
  · rename_i hle
    have hw11 : weight.val < 12 := by scalar_tac
    have hin := place_parts_spec counts ws q hq hcounts weight hw11 pl bf hbf hpl
    step*
    simp only [Steps]
    refine ⟨⟨by scalar_tac, ?_, ?_, ?_⟩, by scalar_tac, fun _ h => h⟩
    · rw [weight1_post, Nat.mul_add, Nat.mul_one]; exact places1_post
    · rw [weight1_post, Nat.mul_add, Nat.mul_one]; exact places1_post1
    · intro w hw'
      rw [a_post, startOf_set st weight bf (by omega)]
      rw [weight1_post] at hw'
      split
      · rename_i he; rw [he, hbf]
      · exact hst w (by omega)
  · rename_i hgt
    simp only [Steps, WP.spec_ok]
    have : weight.val = 12 := by scalar_tac
    rw [this] at hbf hpl hst
    exact ⟨hbf, hpl, hst⟩

/-- The places within part `p` of its symbols of weight `w`, among its first `d`. -/
def partSyms (ws : List Std.U8) (q p w d : Nat) : List Nat :=
  (List.range d).filter fun a => wt ws (q * p + a) = w

theorem partSyms_length (ws : List Std.U8) (q p w d : Nat) :
    (partSyms ws q p w d).length = cnt ws q p w d := rfl

/-- The first symbols of a part keep their order among all of it. -/
theorem partSyms_prefix (ws : List Std.U8) (q p w d e : Nat) :
    partSyms ws q p w (d + e) = partSyms ws q p w d ++
      ((List.range e).map (d + ·)).filter fun a => wt ws (q * p + a) = w := by
  simp only [partSyms, List.range_add, List.filter_append]

/-- The symbol at `a` of weight `w` is the `cnt … a`-th of its part's weight `w` symbols. -/
theorem partSyms_at (ws : List Std.U8) (q p w a : Nat) (ha : a < q) (hw : wt ws (q * p + a) = w) :
    (partSyms ws q p w q)[cnt ws q p w a]? = some a := by
  have h := partSyms_prefix ws q p w a (1 + (q - a - 1))
  rw [show a + (1 + (q - a - 1)) = q by omega] at h
  rw [h, List.getElem?_append_right (by rw [partSyms_length])]
  rw [partSyms_length, Nat.sub_self, List.range_add, List.map_append, List.filter_append]
  simp [hw]

/-- Element `k` of a part's weight-`w` symbols, among the first `d`, stays element `k` of all. -/
theorem partSyms_get (ws : List Std.U8) (q p w d k : Nat) (hd : d ≤ q)
    (hk : k < cnt ws q p w d) :
    (partSyms ws q p w q)[k]? = (partSyms ws q p w d)[k]? := by
  have h := partSyms_prefix ws q p w d (q - d)
  rw [Nat.add_sub_cancel' hd] at h
  rw [h, List.getElem?_append_left (by rw [partSyms_length]; exact hk)]

/-- How many symbols of part `p` count, after `a` rounds and `part` parts of the next. -/
def dOf (a part p : Nat) : Nat := a + if p < part then 1 else 0

theorem cnt_mono (ws : List Std.U8) (q p w d e : Nat) (h : d ≤ e) : cnt ws q p w d ≤ cnt ws q p w e := by
  have hp := partSyms_prefix ws q p w d (e - d)
  rw [Nat.add_sub_cancel' h] at hp
  rw [← partSyms_length, ← partSyms_length, hp, List.length_append]
  omega

/-- One more symbol counted, of part `part`: only its run, `4 * weight + part`, grows. -/
theorem cntJ_step (ws : List Std.U8) (q a part j : Nat) (hp : part < 4) :
    cntJ ws q j (dOf a (part + 1) (j % 4)) =
      cntJ ws q j (dOf a part (j % 4)) + if j = 4 * wt ws (q * part + a) + part then 1 else 0 := by
  unfold cntJ dOf
  by_cases h : j % 4 = part
  · rw [h]
    simp only [Nat.lt_irrefl, ite_false, Nat.add_zero, Nat.lt_succ_self, ite_true, cnt_succ]
    congr 1
    by_cases hw : wt ws (q * part + a) = j / 4
    · rw [if_pos hw, if_pos (show j = 4 * wt ws (q * part + a) + part by omega)]
    · rw [if_neg hw, if_neg (show ¬ j = 4 * wt ws (q * part + a) + part by omega)]
  · have e1 : (if j % 4 < part + 1 then 1 else 0) = (if j % 4 < part then 1 else 0) := by
      split <;> split <;> omega
    rw [e1, if_neg (show ¬ j = 4 * wt ws (q * part + a) + part by omega), Nat.add_zero]

/-- Where the next symbol of each run goes. -/
def Placing (ws : List Std.U8) (q a part : Nat) (pl : Grid) : Prop :=
  ∀ j < 48, cell pl (j % 4) (j / 4) = (min (rankJ ws q j) 255 + cntJ ws q j (dOf a part (j % 4))) % 256

/-- The symbols placed so far: element `k` of run `j` is the `k`-th of its part and weight. -/
def Sorting (ws : List Std.U8) (q a part : Nat) (sorted : Std.Array Std.U8 256#usize) : Prop :=
  ∀ j < 48, ∀ k < cntJ ws q j (dOf a part (j % 4)),
    (sorted.val[rankJ ws q j + k]?).map (·.val) =
      ((partSyms ws q (j % 4) (j / 4) q)[k]?).map (q * (j % 4) + ·)

theorem j_split (j : Nat) : j = 4 * (j / 4) + j % 4 := by omega

/-- The inner writing loop places the `at`-th symbol of each part. -/
theorem write_parts_spec (weights : Std.Array Std.U8 256#usize) (quarter : Std.Usize)
    (hq : quarter.val ≤ 64) (hwt : ∀ s < 4 * quarter.val, wt weights.val s < 12)
    (at' : Std.Usize) (hat : at'.val < quarter.val) (pl : Grid) (sorted : Std.Array Std.U8 256#usize)
    (hpl : Placing weights.val quarter.val at'.val 0 pl)
    (hs : Sorting weights.val quarter.val at'.val 0 sorted) :
    by_weight_loop2_loop0 weights quarter pl sorted at' 0#usize ⦃ r =>
      Placing weights.val quarter.val at'.val 4 r.1 ∧ Sorting weights.val quarter.val at'.val 4 r.2 ⦄ := by
  unfold by_weight_loop2_loop0
  refine loop_run _ (fun x : Grid × Std.Array Std.U8 256#usize × Std.Usize => 4 - x.2.2.val)
    (fun x : Grid × Std.Array Std.U8 256#usize × Std.Usize => x.2.2.val ≤ 4 ∧
      Placing weights.val quarter.val at'.val x.2.2.val x.1 ∧
      Sorting weights.val quarter.val at'.val x.2.2.val x.2.1)
    (fun _ (r : Grid × Std.Array Std.U8 256#usize) =>
      Placing weights.val quarter.val at'.val 4 r.1 ∧ Sorting weights.val quarter.val at'.val 4 r.2)
    ?_ (pl, sorted, 0#usize) ⟨by simp, hpl, hs⟩
  rintro ⟨c, so, part⟩ ⟨hpart, hc, hso⟩
  dsimp only at hpart hc hso ⊢
  unfold by_weight_loop2_loop0.body
  simp only [lift, bind_ok]
  have hW := by_weight_WEIGHTS_val
  split
  · rename_i hlt
    have hp4 : part.val < 4 := by scalar_tac
    have hidx := part_index quarter.val part.val at'.val hq hp4 hat
    simp only [u8_try_from_usize]
    step*
    have hsym : symbol.val = quarter.val * part.val + at'.val := by
      rw [symbol_post, i1_post, i_post, Nat.mod_eq_of_lt hidx]
    simp only [show symbol.val ≤ 255 by omega, ite_true, core.result.Result.expect, bind_ok]
    step*
    have hs4 : quarter.val * part.val + at'.val < 4 * quarter.val := by
      have : quarter.val * part.val ≤ quarter.val * 3 := Nat.mul_le_mul_left _ (by omega)
      omega
    have hwv : weight.val = wt weights.val (quarter.val * part.val + at'.val) := by
      rw [weight_post, hW, fromUsizeU8_val, i2_post, wt_get _ _ (by simp; omega)]
      simp only [hsym]
    have hw12 : weight.val < 12 := by rw [hwv]; exact hwt _ hs4
    have hplace : place.val = cell c part.val weight.val := by
      rw [cell_get c _ _ hp4 (by omega), place_post, a_post]
    -- The run of the symbol.
    have hj0m : (4 * weight.val + part.val) % 4 = part.val := by omega
    have hj0d : (4 * weight.val + part.val) / 4 = weight.val := by omega
    have hold := hc (4 * weight.val + part.val) (by omega)
    rw [hj0m, hj0d] at hold
    have hcj : ∀ d, cntJ weights.val quarter.val (4 * weight.val + part.val) d =
        cnt weights.val quarter.val part.val weight.val d := by
      intro d; simp only [cntJ, hj0m, hj0d]
    have hdpart : dOf at'.val part.val part.val = at'.val := by simp [dOf]
    rw [hcj, hdpart] at hold
    have hgrow := cnt_succ weights.val quarter.val part.val weight.val at'.val
    rw [if_pos hwv.symm] at hgrow
    have hcntq : cnt weights.val quarter.val part.val weight.val at'.val <
        cntJ weights.val quarter.val (4 * weight.val + part.val) quarter.val := by
      rw [hcj]; have := cnt_mono weights.val quarter.val part.val weight.val (at'.val + 1)
        quarter.val (by omega)
      omega
    have h48 := rankJ_high weights.val quarter.val hq hwt
    have hend := rankJ_apart weights.val quarter.val (4 * weight.val + part.val) 48 (by omega)
    have hpv : place.val = rankJ weights.val quarter.val (4 * weight.val + part.val) +
        cnt weights.val quarter.val part.val weight.val at'.val := by
      rw [hplace, hold]
      rw [Nat.min_eq_left (by omega), Nat.mod_eq_of_lt (by omega)]
    have hstep := fun j => cntJ_step weights.val quarter.val at'.val part.val j hp4
    rw [← hwv] at hstep
    simp only [Steps]
    refine ⟨⟨by scalar_tac, ?_, ?_⟩, by scalar_tac, fun _ h => h⟩
    · intro j hj
      rw [part1_post, index_mut_back_post, a3_post, a2_post,
        cell_set c part weight _ hp4 (by omega) (j % 4) (j / 4), hstep j]
      split
      · rename_i he
        have hjj : j = 4 * weight.val + part.val := by omega
        rw [if_pos hjj, core.num.U8.wrapping_add_val_eq, hpv, hjj, hj0m, hcj, hdpart]
        have : (1#u8 : Std.U8).val = 1 := rfl
        have hsz : UScalar.size UScalarTy.U8 = 256 := by simp [UScalar.size_UScalarTyU8, U8.size, U8.numBits]
        rw [this, Nat.min_eq_left (by omega), hsz]
        omega
      · rename_i hne
        rw [if_neg (by omega), Nat.add_zero]
        exact hc j hj
    · intro j hj k hk
      rw [part1_post, hstep j] at hk
      rw [a1_post, Array.set_val_eq, fromUsizeU8_val]
      by_cases hk0 : j = 4 * weight.val + part.val ∧ k = cnt weights.val quarter.val part.val weight.val at'.val
      · obtain ⟨rfl, rfl⟩ := hk0
        rw [← hpv, List.getElem?_set_self (by simp; omega), hj0m, hj0d,
          partSyms_at _ _ _ _ _ hat hwv.symm]
        simp only [Option.map_some, UScalar.cast_val_eq, UScalarTy.numBits]
        rw [hsym]
        simp only [Option.some.injEq]
        exact Nat.mod_eq_of_lt (by omega)
      · have hkold : k < cntJ weights.val quarter.val j (dOf at'.val part.val (j % 4)) := by
          split at hk
          · rename_i hjj
            subst hjj
            rw [hj0m, hdpart, hcj] at hk
            rw [hj0m, hdpart, hcj]
            have : k ≠ cnt weights.val quarter.val part.val weight.val at'.val :=
              fun h => hk0 ⟨rfl, h⟩
            omega
          · omega
        have hkq : k < cntJ weights.val quarter.val j quarter.val := by
          have := cnt_mono weights.val quarter.val (j % 4) (j / 4)
            (dOf at'.val part.val (j % 4)) quarter.val (by simp only [dOf]; split <;> omega)
          simp only [cntJ] at hkold ⊢
          omega
        have hne : place.val ≠ rankJ weights.val quarter.val j + k := by
          rw [hpv]
          by_cases hjj : j = 4 * weight.val + part.val
          · subst hjj
            have : k ≠ cnt weights.val quarter.val part.val weight.val at'.val :=
              fun h => hk0 ⟨rfl, h⟩
            omega
          · rcases Nat.lt_or_gt_of_ne hjj with h | h
            · have := rankJ_apart weights.val quarter.val j _ h
              omega
            · have := rankJ_apart weights.val quarter.val _ j h
              omega
        rw [List.getElem?_set_ne hne]
        exact hso j hj k hkold
  · rename_i hge
    step*
    simp only [Steps]
    have : part.val = 4 := by scalar_tac
    rw [this] at hc hso
    exact ⟨hc, hso⟩

theorem dOf_four (a p : Nat) (hp : p < 4) : dOf a 4 p = dOf (a + 1) 0 p := by
  simp [dOf, hp]

/-- The writing loop places every symbol of the four parts. -/
theorem write_sorted_spec (weights : Std.Array Std.U8 256#usize) (quarter : Std.Usize)
    (hq : quarter.val ≤ 64) (hwt : ∀ s < 4 * quarter.val, wt weights.val s < 12) (pl : Grid)
    (hpl : Placing weights.val quarter.val 0 0 pl) :
    by_weight_loop2 weights quarter pl (Array.repeat 256#usize 0#u8) 0#usize ⦃ r =>
      Sorting weights.val quarter.val quarter.val 0 r ⦄ := by
  unfold by_weight_loop2
  refine loop_run _ (fun x : Grid × Std.Array Std.U8 256#usize × Std.Usize =>
      quarter.val - x.2.2.val)
    (fun x : Grid × Std.Array Std.U8 256#usize × Std.Usize => x.2.2.val ≤ quarter.val ∧
      Placing weights.val quarter.val x.2.2.val 0 x.1 ∧
      Sorting weights.val quarter.val x.2.2.val 0 x.2.1)
    (fun _ (r : Std.Array Std.U8 256#usize) => Sorting weights.val quarter.val quarter.val 0 r)
    ?_ (pl, Array.repeat 256#usize 0#u8, 0#usize)
    ⟨by simp, hpl, fun j _ k hk => absurd hk (by simp [cntJ, cnt, dOf])⟩
  rintro ⟨c, so, a⟩ ⟨ha, hc, hso⟩
  dsimp only at ha hc hso ⊢
  unfold by_weight_loop2.body
  split
  · rename_i hlt
    have hin := write_parts_spec weights quarter hq hwt a (by scalar_tac) c so hc hso
    step*
    simp only [Steps]
    have h1 := places1_post
    have h2 := places1_post1
    refine ⟨⟨by scalar_tac, ?_, ?_⟩, by scalar_tac, fun _ h => h⟩
    · intro j hj
      rw [at1_post, ← dOf_four _ _ (Nat.mod_lt _ (by norm_num))]
      exact h1 j hj
    · intro j hj k hk
      rw [at1_post, ← dOf_four _ _ (Nat.mod_lt _ (by norm_num))] at hk
      exact h2 j hj k hk
  · rename_i hge
    simp only [Steps, WP.spec_ok]
    have : a.val = quarter.val := by scalar_tac
    rw [this] at hso
    exact hso

/-- `by_weight`'s symbol count, in parts: `ceil(symbols / 4)`. -/
def quarterOf (n : Nat) : Nat := (n + 3) / 4

/-- What `by_weight` returns: each run `j` (weight `j / 4`, part `j % 4`) holds that part's
symbols of that weight in order, from `rankJ j`, and `starts` holds where each weight begins. -/
def ByWeight (ws : List Std.U8) (q : Nat) (sorted : Std.Array Std.U8 256#usize)
    (starts : Std.Array Std.Usize 13#usize) : Prop :=
  (∀ w < 12, startOf starts w = rankJ ws q (4 * w)) ∧ startOf starts 12 = 4 * q ∧
    ∀ j < 48, ∀ k < cntJ ws q j q,
      (sorted.val[rankJ ws q j + k]?).map (·.val) =
        ((partSyms ws q (j % 4) (j / 4) q)[k]?).map (q * (j % 4) + ·)

/-- `by_weight` on at most 256 symbols, all of them weighted below 12. -/
theorem by_weight_spec (weights : Std.Array Std.U8 256#usize) (symbols : Std.Usize)
    (hs : symbols.val ≤ 256)
    (hwt : ∀ s < 4 * quarterOf symbols.val, wt weights.val s < 12) :
    by_weight weights symbols ⦃ r => ByWeight weights.val (quarterOf symbols.val) r.1 r.2 ⦄ := by
  unfold by_weight
  step with core.num.Usize.div_ceil.spec_bounds
  have hq : quarter1.val = quarterOf symbols.val := by
    simp only [quarterOf]; scalar_tac
  have hq64 : quarter1.val ≤ 64 := by rw [hq]; simp only [quarterOf]; omega
  rw [← hq] at hwt ⊢
  have hcount := count_spec weights quarter1 hq64
  have hcast : (UScalar.cast .Usize HUFFMAN_BITS).val = 11 := by
    rw [UScalar.cast_val_eq, huffman_bits_val]
    have := usize_bits_ge32
    exact Nat.mod_eq_of_lt (by omega)
  step*
  have hlay := place_spec counts1 weights.val quarter1.val hq64 counts1_post
  have h48 := rankJ_high weights.val quarter1.val hq64 hwt
  step
  have hbf := places1_post
  have hpl := places1_post1
  have hst := places1_post2
  have hpl0 : Placing weights.val quarter1.val 0 0 places1 := by
    intro j hj
    rw [hpl j hj]
    simp only [dOf, Nat.not_lt_zero, ite_false, Nat.add_zero, cntJ, cnt, List.range_zero,
      List.filter_nil, List.length_nil]
    omega
  have hwr := write_sorted_spec weights quarter1 hq64 hwt places1 hpl0
  simp only [lift, bind_ok]
  step*
  refine ⟨fun w hw => ?_, ?_, fun j hj k hk => ?_⟩
  · rw [starts2_post, startOf_set _ _ _ (by scalar_tac), if_neg (by scalar_tac)]
    exact hst w hw
  · rw [starts2_post, startOf_set _ _ _ (by scalar_tac), if_pos (by scalar_tac)]
    omega
  · have := sorted1_post j hj k (by simpa [dOf] using hk)
    exact this

/-- The first `n` symbols of weight `w`, in symbol order. -/
def ofWeight (ws : List Std.U8) (n w : Nat) : List Nat := (List.range n).filter fun s => wt ws s = w

/-- The symbols of weight `w` among `m` parts of `q`: each part's, part by part. -/
theorem ofWeight_parts (ws : List Std.U8) (q w m : Nat) :
    ofWeight ws (q * m) w = (List.range m).flatMap fun p => (partSyms ws q p w q).map (q * p + ·) := by
  induction m with
  | zero => simp [ofWeight]
  | succ m ih =>
    rw [Nat.mul_succ, List.range_succ, List.flatMap_append, ← ih]
    simp only [ofWeight, partSyms, List.range_add, List.filter_append, List.filter_map,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl

/-- Run `j` of the sorted symbols, read as a list. -/
theorem run_list (ws : List Std.U8) (q : Nat) (sorted : Std.Array Std.U8 256#usize)
    (starts : Std.Array Std.Usize 13#usize) (hb : ByWeight ws q sorted starts) (hq : q ≤ 64)
    (h48 : rankJ ws q 48 = 4 * q) (j : Nat) (hj : j < 48) :
    ((sorted.val.map (·.val)).drop (rankJ ws q j)).take (cntJ ws q j q) =
      (partSyms ws q (j % 4) (j / 4) q).map (q * (j % 4) + ·) := by
  have hend := rankJ_apart ws q j 48 hj
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_take, List.getElem?_drop, List.getElem?_map]
  split
  · rename_i hk
    rw [hb.2.2 j hj k hk, List.getElem?_map]
  · rename_i hk
    rw [List.getElem?_eq_none]
    rw [List.length_map, partSyms_length]
    simp only [cntJ] at hk
    omega

/-- The runs of weight `w` in parts `0` to `m - 1`, read as a list. -/
theorem weight_list_parts (ws : List Std.U8) (q : Nat) (sorted : Std.Array Std.U8 256#usize)
    (starts : Std.Array Std.Usize 13#usize) (hb : ByWeight ws q sorted starts) (hq : q ≤ 64)
    (h48 : rankJ ws q 48 = 4 * q) (w : Nat) (hw : w < 12) (m : Nat) (hm : m ≤ 4) :
    ((sorted.val.map (·.val)).drop (rankJ ws q (4 * w))).take
        (rankJ ws q (4 * w + m) - rankJ ws q (4 * w)) =
      (List.range m).flatMap fun p => (partSyms ws q p w q).map (q * p + ·) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, ← ih (by omega), ← Nat.add_assoc, rankJ_succ]
    have hmono := rankJ_mono ws q (4 * w) (4 * w + m) (by omega)
    rw [show rankJ ws q (4 * w + m) + cntJ ws q (4 * w + m) q - rankJ ws q (4 * w) =
      (rankJ ws q (4 * w + m) - rankJ ws q (4 * w)) + cntJ ws q (4 * w + m) q by omega]
    rw [List.take_add, List.drop_drop, Nat.add_sub_cancel' hmono]
    have hr := run_list ws q sorted starts hb hq h48 (4 * w + m) (by omega)
    rw [show (4 * w + m) % 4 = m by omega, show (4 * w + m) / 4 = w by omega] at hr
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 1

/-- The symbols `by_weight` files under weight `w`, from `starts[w]` to `starts[w + 1]`, are
the symbols of weight `w` among the first `4 * q`, in symbol order. -/
theorem weight_list (ws : List Std.U8) (q : Nat) (sorted : Std.Array Std.U8 256#usize)
    (starts : Std.Array Std.Usize 13#usize) (hb : ByWeight ws q sorted starts) (hq : q ≤ 64)
    (h48 : rankJ ws q 48 = 4 * q) (w : Nat) (hw : w < 12) :
    ((sorted.val.map (·.val)).drop (startOf starts w)).take
        (startOf starts (w + 1) - startOf starts w) = ofWeight ws (4 * q) w := by
  have hw1 : startOf starts (w + 1) = rankJ ws q (4 * w + 4) := by
    by_cases h : w + 1 < 12
    · rw [hb.1 _ h]; rfl
    · rw [show w + 1 = 12 by omega, hb.2.1, ← h48]
      rw [show 4 * w + 4 = 48 by omega]
  rw [hw1, hb.1 w hw, weight_list_parts ws q sorted starts hb hq h48 w hw 4 (le_refl _),
    Nat.mul_comm 4 q, ofWeight_parts]

end zstd_decoder
