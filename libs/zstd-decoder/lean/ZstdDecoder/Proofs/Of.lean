/-
`Huffman::of` (src/lib.rs), proved on the extracted code: from the explicit weights of a tree
header it refuses exactly the trees `spec.weights` (RFC 8878 section 4.2.1, in `Spec.Huffman`)
refuses, with `LONG_CODES` for codes longer than 11 bits and `WEIGHTS` otherwise, and otherwise
builds the decoding table of the tree, every symbol of weight `w` over `2^(w-1)` runs of
`2^(11-maxBits)` entries, weight by weight from 1 and symbol by symbol.
-/
module
public import ZstdDecoder.Proofs.Codes
public import ZstdDecoder.Spec.Huffman
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
open zstd_decoder.spec

namespace zstd_decoder

theorem share_eq : share = huffShare := by
  funext w; simp [share, huffShare]

/-- The symbols of weight `w` in a list of weights, in symbol order. -/
def withWeight (full : List Nat) (w : Nat) : List Nat :=
  (List.range full.length).filter fun s => full.getD s 0 = w

/-- The table of a tree: weights 1 to `maxBits`, each symbol of weight `i + 1` over
`2^(i + 11 - maxBits)` entries of code length `maxBits - i`. -/
def treeTable (full : List Nat) (maxBits : Nat) : List Nat := tbl maxBits (withWeight full) maxBits

/-- The counts of code lengths: `lengths[c]` is the number of symbols with `c` bits, for
`c` from 1, and 0 for `c = 0`. -/
def lengthsOf (full : List Nat) (maxBits c : Nat) : Nat :=
  if 0 < c ∧ c ≤ maxBits then (withWeight full (maxBits + 1 - c)).length else 0

/-- What `of` leaves: the refusal of `spec.weights` on the explicit weights `ws`, or `Ok` with
the tree's table, code-length counts and Max_Number_of_Bits. -/
def OfAgrees (ws : List Nat) (self : Huffman) (r : core.result.Result Unit Error) (h : Huffman) :
    Prop :=
  h.paired = false ∧ h.pairs = self.pairs ∧
  match spec.weights ws with
  | .tree full maxBits => r = .Ok () ∧ h.longest.val = maxBits ∧
      h.entries.val.map (·.val) = treeTable full maxBits ∧
      ∀ c < 12, (h.lengths.val[c]?).map (·.val) = some (lengthsOf full maxBits c)
  | .longCodes => r = .Err LONG_CODES
  | _ => r = .Err WEIGHTS

theorem withWeight_length (l : List Nat) (v : Nat) : (withWeight l v).length = l.count v := by
  induction l with
  | nil => simp [withWeight]
  | cons a t ih =>
    simp only [withWeight, List.length_cons, List.range_succ_eq_map, List.filter_cons,
      List.getD_cons_zero, List.filter_map, List.length_map] at ih ⊢
    have e : ((List.range t.length).filter ((fun s => decide ((a :: t).getD s 0 = v)) ∘ Nat.succ)) =
        (List.range t.length).filter fun s => decide (t.getD s 0 = v) := by
      congr 1
    rw [e, List.count_cons]
    split <;> simp_all <;> omega

theorem share_parity (l : List Nat) : (l.map huffShare).sum % 2 = l.count 1 % 2 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.count_cons]
    rcases Nat.lt_or_ge a 2 with h | h
    · rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> simp [huffShare] <;> omega
    · have : huffShare a % 2 = 0 := by
        simp only [huffShare, show a ≠ 0 by omega, ite_false]
        rw [show a - 1 = (a - 2) + 1 by omega, Nat.pow_succ]; simp
      have hne : (a == 1) = false := by simp; omega
      rw [hne]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; omega

theorem share_sum_range (a B : Nat) :
    ((List.range B).map fun i => if a = i + 1 then 2 ^ i else 0).sum =
      if 1 ≤ a ∧ a ≤ B then huffShare a else 0 := by
  induction B with
  | zero => simp only [List.range_zero, List.map_nil, List.sum_nil]; rw [if_neg (by omega)]
  | succ B ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases h : a = B + 1
    · subst h; rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]; simp [huffShare]
    · rw [if_neg h, Nat.add_zero]
      by_cases h2 : 1 ≤ a ∧ a ≤ B
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg (by omega)]

/-- The shares of weights at most `B`, counted weight by weight. -/
theorem share_sum_count (l : List Nat) (B : Nat) (h : ∀ w ∈ l, w ≤ B) :
    (l.map huffShare).sum = ((List.range B).map fun i => l.count (i + 1) * 2 ^ i).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ht : ∀ w ∈ t, w ≤ B := fun w hw => h w (List.mem_cons_of_mem a hw)
    have ha := h a List.mem_cons_self
    rw [List.map_cons, List.sum_cons, ih ht]
    simp only [List.count_cons, Nat.add_mul]
    rw [List.sum_map_add]
    have : (fun i => (if (a == i + 1) = true then 1 else 0) * 2 ^ i) =
        fun i => if a = i + 1 then 2 ^ i else 0 := by
      funext i; by_cases hi : a = i + 1 <;> simp [hi]
    rw [this, share_sum_range, Nat.add_comm]
    by_cases h0 : a = 0
    · subst h0; simp [huffShare]
    · rw [if_pos ⟨by omega, ha⟩]

theorem filter_range_stop (p : Nat → Bool) (m n : Nat) (hmn : m ≤ n)
    (h : ∀ s, m ≤ s → s < n → p s = false) : (List.range n).filter p = (List.range m).filter p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have : ((List.range d).map (m + ·)).filter p = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    simp [h (m + a) (by omega) (by omega)]
  rw [List.range_add, List.filter_append, this, List.append_nil]

/-- The weights `of` hands to `by_weight`: the explicit ones, the last one at `count`, and
zeros after it, read as the full list of weights. -/
theorem wt_full (weights : Std.Array Std.U8 256#usize) (count : Nat) (hc : count < 256)
    (lw : Std.U8) (hlw : lw.val < 16) (hw : ∀ w ∈ firstWeights weights count, w ≤ 11)
    (l : List Std.U8) (z : List Std.U8) (hz : ∀ x ∈ z, x = 0#u8)
    (hzl : z.length = 256 - (count + 1)) (hl : l = (weights.val.set count lw).setSlice! (count + 1) z) (s : Nat) :
    wt l s = (firstWeights weights count ++ [lw.val]).getD s 0 := by
  have hlen : weights.val.length = 256 := by simp
  have hfl : (firstWeights weights count).length = count := firstWeights_length weights count (by omega)
  simp only [wt, List.getD_eq_getElem?_getD]
  subst hl
  rcases Nat.lt_or_ge s count with h1 | h1
  · rw [List.setSlice!_getElem?_prefix _ _ _ _ (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_append_left (by omega)]
    have hm := mem_firstWeights weights h1 (by omega)
    have h11 := hw _ hm
    simp only [firstWeights, List.getElem?_map, List.getElem?_take, if_pos h1,
      List.getElem?_eq_getElem (show s < weights.val.length by omega), Option.map_some,
      Option.getD_some]
    omega
  rcases Nat.lt_or_ge count s with h2 | h2
  · rw [List.getElem?_append_right (by omega), hfl]
    simp only [List.getElem?_cons, show s - count ≠ 0 by omega, ite_false]
    by_cases h4 : s < 256
    · have h3 : s - (count + 1) < z.length ∧ s < (weights.val.set count lw).length := by
        simp only [List.length_set]; omega
      rw [List.setSlice!_getElem?_middle _ _ _ _ ⟨by omega, h3⟩]
      have := hz _ (List.getElem_mem h3.1)
      rw [List.getElem?_eq_getElem h3.1, this, List.getElem?_eq_none (by simp)]
      simp
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none]
      · simp
      · simp [List.setSlice!]
  · have : s = count := by omega
    subst this
    rw [List.setSlice!_getElem?_prefix _ _ _ _ (by omega), List.getElem?_set_self (by omega),
      List.getElem?_append_right (by omega), hfl]
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, Option.map_some]
    omega

/-- Read past the last weight, `by_weight`'s symbols of a weight are the tree's. -/
theorem ofWeight_full (l : List Std.U8) (full : List Nat) (n w : Nat) (hw : w ≠ 0)
    (hn : full.length ≤ n) (hwt : ∀ s, wt l s = full.getD s 0) :
    ofWeight l n w = withWeight full w := by
  simp only [ofWeight, withWeight, hwt]
  apply filter_range_stop _ _ _ hn
  intro s hs _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hs]
  simp; omega

theorem tbl_length_eq (bits : Nat) (syms : Nat → List Nat) (n : Nat) :
    (tbl bits syms n).length =
      ((List.range n).map fun i => (syms (i + 1)).length * 2 ^ (i + (11 - bits))).sum := by
  induction n with
  | zero => simp [tbl]
  | succ n ih =>
    rw [tbl_succ, List.length_append, ih, tbl_piece_length, List.range_succ, List.map_append,
      List.sum_append]
    simp

theorem sum_map_mul_right (l : List Nat) (f : Nat → Nat) (c : Nat) :
    (l.map fun i => f i * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

/-- A complete tree fills the 2048 entries. -/
theorem tree_table_length (full : List Nat) (bits : Nat) (hb : bits ≤ 11)
    (hle : ∀ w ∈ full, w ≤ bits) (htot : (full.map huffShare).sum = 2 ^ bits) :
    (tbl bits (withWeight full) bits).length = 2048 := by
  rw [tbl_length_eq]
  have : (fun i => (withWeight full (i + 1)).length * 2 ^ (i + (11 - bits))) =
      fun i => full.count (i + 1) * 2 ^ i * 2 ^ (11 - bits) := by
    funext i; rw [withWeight_length, Nat.pow_add, Nat.mul_assoc]
  rw [this, sum_map_mul_right, ← share_sum_count full bits hle, htot, ← Nat.pow_add,
    show bits + (11 - bits) = 11 by omega]

/-- `u8::try_from(u32)` as a value. -/
theorem u8_try_from_u32 (x : Std.U32) :
    U8.Insts.CoreConvertTryFromU32TryFromIntError.try_from x =
      ok (if x.val ≤ 255 then .Ok (UScalar.cast .U8 x) else .Err ()) := by
  simp only [U8.Insts.CoreConvertTryFromU32TryFromIntError.try_from, core.num.tryFromUScalar,
    u8_max_val]
  by_cases h : x.val ≤ 255 <;> simp [h]

theorem huffman_bits_11 : HUFFMAN_BITS.val = 11 := by unfold HUFFMAN_BITS; rfl

/-- `1usize.wrapping_shl(HUFFMAN_BITS)` is 2048. -/
theorem wrap_2048 : (Usize.wrapping_shl 1#usize HUFFMAN_BITS).val = 2048 := by
  have h := Usize.wrapping_shl_bv_eq 1#usize HUFFMAN_BITS
  have hn := usize_bits_ge32
  show (Usize.wrapping_shl 1#usize HUFFMAN_BITS).bv.toNat = 2048
  rw [h, huffman_bits_11]
  rcases System.Platform.numBits_eq with h3 | h6
  · simp [h3]
  · simp [h6]

theorem share_le_total (ws : List Nat) (w : Nat) (h : w ∈ ws) :
    huffShare w ≤ (ws.map huffShare).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem h)

/-- A weight above 11 makes Max_Number_of_Bits above 11. -/
theorem weights_long (ws : List Nat) (h : ∃ w ∈ ws, 11 < w) : spec.weights ws = .longCodes := by
  obtain ⟨w, hw, hlt⟩ := h
  have hle := share_le_total ws w hw
  have hsh : huffShare w = 2 ^ (w - 1) := by simp [huffShare]; omega
  have h11 : 2 ^ 11 ≤ (ws.map huffShare).sum := by
    rw [hsh] at hle
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hle
  have hne : (ws.map huffShare).sum ≠ 0 := by omega
  have hlog : 11 ≤ Nat.log2 (ws.map huffShare).sum := (Nat.le_log2 hne).mpr h11
  simp only [spec.weights, hne, ite_false]
  rw [if_pos (by omega)]

theorem total_le (ws : List Nat) (h : ∀ w ∈ ws, w ≤ 11) :
    (ws.map huffShare).sum ≤ ws.length * 1024 := by
  have : ∀ x ∈ ws.map huffShare, x ≤ 1024 := by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    have := h w hw
    simp only [huffShare]
    split
    · omega
    · exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega : w - 1 ≤ 10)) (by norm_num)
  have := List.sum_le_length_nsmul _ 1024 this
  simpa using this

theorem of_spec (self : Huffman) (weights : Std.Array Std.U8 256#usize) (count : Std.Usize)
    (hc : count.val ≤ 256) :
    Huffman.of self weights count ⦃ r =>
      OfAgrees (firstWeights weights count.val) self r.1 r.2.1 ⦄ := by
  unfold Huffman.of
  have htl := too_long_spec weights count hc
  step*
  case h1 =>
    rename_i hb
    rw [b_post] at hb
    have := weights_long _ (of_decide_eq_true hb)
    simp [OfAgrees, this]
  case h2 =>
    rename_i hb
    rw [b_post] at hb
    have hw : ∀ w ∈ firstWeights weights count.val, w ≤ 11 := by
      intro w hw; by_contra h; exact hb (decide_eq_true ⟨w, hw, by omega⟩)
    have hsum := sum_spec weights count hc hw
    rw [share_eq] at hsum
    step
    simp only [core.num.U32.checked_ilog2]
    by_cases h0 : sum.val = 0
    · have hv : spec.weights (firstWeights weights count.val) = .empty := by
        simp only [spec.weights, ← sum_post, h0, ite_true]
      simp [h0, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, OfAgrees, hv]
    · simp only [h0, ite_false, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        bind_ok]
      set T := ((firstWeights weights count.val).map huffShare).sum with hT
      have hlen := firstWeights_length weights count.val hc
      have hTle : T ≤ 2 ^ 18 := by
        have := total_le _ hw; rw [hlen] at this; simp only [T]; omega
      have hT0 : T ≠ 0 := by rw [← sum_post]; exact h0
      have hL : Nat.log2 T < 19 := (Nat.log2_lt hT0).mpr (by omega)
      have hlt := Nat.lt_log2_self (n := T)
      have hge := Nat.log2_self_le hT0
      have hlogv : (⟨BitVec.ofNat _ (Nat.log2 sum.val)⟩ : Std.U32).val = Nat.log2 T := by
        simp only [UScalar.val, BitVec.toNat_ofNat, UScalarTy.numBits]
        rw [show sum.bv.toNat = T from sum_post]
        exact Nat.mod_eq_of_lt (by omega)
      step
      have hbv : bits.val = Nat.log2 T + 1 := by rw [bits_post, hlogv]
      have hsumT : sum.val = T := sum_post
      have hp32 : 2 ^ (Nat.log2 T + 1) < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
      step
      have hi1 : i1.val = 2 ^ (Nat.log2 T + 1) := by
        rw [i1_post, hbv, Nat.one_shiftLeft]
        exact Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)
      step
      have hleft : left.val = 2 ^ (Nat.log2 T + 1) - T := by rw [left_post, hi1, hsumT]
      have hbits : HUFFMAN_BITS.val = 11 := by unfold HUFFMAN_BITS; rfl
      by_cases hlong : 11 < Nat.log2 T + 1
      · have hv : spec.weights (firstWeights weights count.val) = .longCodes := by
          simp only [spec.weights, ← hT, hT0, ite_false]
          rw [if_pos hlong]
        rw [if_pos (by scalar_tac)]
        simp [OfAgrees, hv]
      rw [if_neg (by scalar_tac)]
      simp only [core.num.U32.is_power_of_two, UScalar.is_power_of_two, bind_ok, hleft]
      have hbase : spec.weights (firstWeights weights count.val) =
          if ¬ (2 ^ (Nat.log2 T + 1) - T).isPowerOfTwo then .incomplete
          else if 255 < count.val then .tooMany
          else if ((firstWeights weights count.val) ++ [Nat.log2 (2 ^ (Nat.log2 T + 1) - T) + 1]).count 1 < 2
            then .fewOnes
          else .tree ((firstWeights weights count.val) ++ [Nat.log2 (2 ^ (Nat.log2 T + 1) - T) + 1])
            (Nat.log2 T + 1) := by
        simp only [spec.weights, ← hT, hT0, ite_false, hlen]
        rw [if_neg hlong]
      by_cases hp2 : (2 ^ (Nat.log2 T + 1) - T).isPowerOfTwo
      swap
      · rw [if_pos hp2] at hbase
        simp [hp2, OfAgrees, hbase]
      rw [if_neg (by simpa using hp2)] at hbase
      simp only [hp2, decide_true, ite_true]
      step
      have hs1 : s1.len.val = 256 := by rw [s1_post]; simp
      by_cases hc256 : 255 < count.val
      · rw [if_pos hc256] at hbase
        rw [if_pos (by scalar_tac)]
        simp [OfAgrees, hbase]
      rw [if_neg hc256] at hbase
      rw [if_neg (by scalar_tac)]
      set L := 2 ^ (Nat.log2 T + 1) - T with hLdef
      have hL0 : L ≠ 0 := by omega
      have hl0 : left.val ≠ 0 := by rw [hleft]; exact hL0
      have hLlt : Nat.log2 L < Nat.log2 T + 1 := (Nat.log2_lt hL0).mpr (by omega)
      have hlogL : (⟨BitVec.ofNat _ (Nat.log2 left.val)⟩ : Std.U32).val = Nat.log2 L := by
        simp only [UScalar.val, BitVec.toNat_ofNat, UScalarTy.numBits]
        rw [show left.bv.toNat = L from hleft]
        exact Nat.mod_eq_of_lt (by omega)
      simp only [core.num.U32.ilog2, hl0, ite_false, bind_ok]
      step
      have hi4 : i4.val = Nat.log2 L + 1 := by rw [i4_post, hlogL]
      simp only [u8_try_from_u32, if_pos (show i4.val ≤ 255 by omega), core.result.Result.expect,
        bind_ok]
      step*
      -- The weights `by_weight` reads.
      set B := Nat.log2 T + 1 with hB
      set full := firstWeights weights count.val ++ [Nat.log2 L + 1] with hfull
      have hlwv : (UScalar.cast .U8 i4 : Std.U8).val = Nat.log2 L + 1 := by
        rw [UScalar.cast_val_eq, hi4]; simp; omega
      have hwtl : ∀ s, wt (index_mut_back s3).val s = full.getD s 0 := by
        intro s
        have h := wt_full weights count.val (by omega) (UScalar.cast .U8 i4) (by rw [hlwv]; omega)
          hw (index_mut_back s3).val s3.val
          (by intro x hx; rw [s3_post1] at hx; exact List.eq_of_mem_replicate hx)
          (by rw [s3_post1, List.length_replicate, s2_post1, i6_post])
          (by rw [s2_post2, weights1_post, Array.set_val_eq, i6_post]) s
        rw [hlwv] at h; exact h
      have hflen : full.length = count.val + 1 := by
        simp only [hfull, List.length_append, firstWeights_length weights count.val hc,
          List.length_singleton]
      have hfle11 : ∀ w ∈ full, w ≤ 11 := by
        intro w hw'
        rcases List.mem_append.mp hw' with h | h
        · exact hw w h
        · simp only [List.mem_singleton] at h; omega
      have hq64 : quarterOf i6.val ≤ 64 := by simp only [quarterOf]; omega
      have hq4 : count.val + 1 ≤ 4 * quarterOf i6.val := by simp only [quarterOf]; omega
      have hwt12 : ∀ s < 4 * quarterOf i6.val, wt (index_mut_back s3).val s < 12 := by
        intro s _
        rw [hwtl, List.getD_eq_getElem?_getD]
        cases h : full[s]? with
        | none => simp
        | some v => have := hfle11 v (List.mem_of_getElem? h); simp; omega
      apply WP.spec_bind (by_weight_spec (index_mut_back s3) i6 (by omega) hwt12)
      rintro ⟨sorted, starts⟩ hbw
      set q := quarterOf i6.val with hqd
      have h48 := rankJ_high (index_mut_back s3).val q hq64 hwt12
      have hst : ∀ w, w ≤ 12 → startOf starts w = rankJ (index_mut_back s3).val q (4 * w) := by
        intro w hw'
        by_cases h : w < 12
        · exact hbw.1 w h
        · rw [show w = 12 by omega, hbw.2.1, h48]
      have hmono : ∀ w w', w ≤ w' → w' ≤ 12 → startOf starts w ≤ startOf starts w' := by
        intro w w' h h'
        rw [hst w (by omega), hst w' h']
        exact rankJ_mono _ _ _ _ (by omega)
      have h256 : ∀ w, w ≤ 12 → startOf starts w ≤ 256 := by
        intro w hw'
        have := hmono w 12 hw' (le_refl _)
        rw [hbw.2.1] at this; omega
      have hlist : ∀ w, 1 ≤ w → w < 12 →
          ((sorted.val.map (·.val)).drop (startOf starts w)).take
            (startOf starts (w + 1) - startOf starts w) = withWeight full w := by
        intro w h1 h2
        rw [weight_list _ q sorted starts hbw hq64 h48 w h2,
          ofWeight_full _ full _ w (by omega) (by omega) hwtl]
      have hslen : ∀ w, 1 ≤ w → w < 12 →
          startOf starts (w + 1) - startOf starts w = full.count w := by
        intro w h1 h2
        have hL := congrArg List.length (hlist w h1 h2)
        have hsl : sorted.val.length = 256 := by simp
        rw [withWeight_length, List.length_take, List.length_drop, List.length_map, hsl] at hL
        have := hmono w (w + 1) (by omega) (by omega)
        have := h256 (w + 1) (by omega)
        omega
      -- The tree: complete, its weights at most Max_Number_of_Bits.
      have hLp : 2 ^ Nat.log2 L = L := by
        have := (Nat.isPowerOfTwo'_iff L).mpr hp2
        simpa [Nat.isPowerOfTwo'] using this
      have htot : (full.map huffShare).sum = 2 ^ B := by
        simp only [hfull, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          ← hT]
        simp only [huffShare, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, hLp]
        omega
      have hfleB : ∀ w ∈ full, w ≤ B := by
        intro w hw'
        rcases List.mem_append.mp hw' with h | h
        · have := share_le_total _ w h
          rw [← hT] at this
          by_cases h0 : w = 0
          · omega
          · simp only [huffShare, h0, ite_false] at this
            have : 2 ^ (w - 1) < 2 ^ B := by omega
            have := (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
            omega
        · simp only [List.mem_singleton] at h; omega
      have hpar : full.count 1 % 2 = 0 := by
        rw [← share_parity, htot, hB, Nat.pow_succ]; simp
      have hones := hslen 1 (le_refl _) (by omega)
      have hs12 := hmono 1 2 (by omega) (by omega)
      have hidx : ∀ w (hw : w < 13), (starts.val[w]'(by simp; omega)).val = startOf starts w := by
        intro w hw
        simp [startOf, List.getElem?_eq_getElem (show w < starts.val.length by simp; omega)]
      have hbB : bits.val = B := hbv
      step*
      case h1 =>
        rename_i hn2
        have hov : ones.val = full.count 1 := by
          rw [ones_post, i7_post, i8_post, hidx 2 (by omega), hidx 1 (by omega)]; exact hones
        have hc1 : full.count 1 < 2 := by scalar_tac
        rw [if_pos hc1] at hbase
        simp [OfAgrees, hbase]
      case h2 =>
        rename_i hn2 hodd
        have hov : ones.val = full.count 1 := by
          rw [ones_post, i7_post, i8_post, hidx 2 (by omega), hidx 1 (by omega)]; exact hones
        have hc1 : ¬ full.count 1 < 2 := by intro h; apply hn2; scalar_tac
        rw [if_neg hc1] at hbase
        simp only [Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from, core.num.tryFromUScalar]
        rw [if_pos (show bits.val ≤ UScalar.max .Usize by scalar_tac)]
        simp only [bind_ok]
        have hsl : Slices sorted starts bits.val (withWeight full) := by
          intro w h1 h2
          rw [hbB] at h2
          exact ⟨hmono w (w + 1) (by omega) (by omega), h256 (w + 1) (by omega), hlist w h1 (by omega)⟩
        have hfit := tree_table_length full B (by omega) hfleB htot
        apply WP.spec_bind (spread_codes_spec _ sorted starts bits ⟨by omega, by omega⟩
          (withWeight full) hsl (by rw [hbB, hfit]))
        rintro ⟨at', self1⟩ ⟨hat, hent, hcnt, hpairs, hpaired, hlong⟩
        simp only at hat hent hcnt hpairs hpaired hlong ⊢
        have hat' : at'.val = 2048 := by rw [hat, hbB, hfit]
        have heq : at' = Usize.wrapping_shl 1#usize HUFFMAN_BITS := by
          apply UScalar.eq_of_val_eq; rw [hat', wrap_2048]
        step*
        simp only [OfAgrees, hbase, hpairs, hpaired, true_and]
        refine ⟨?_, ?_, fun c hc => ?_⟩
        · have hsz : bits.val < 2 ^ UScalarTy.Usize.numBits := by have := usize_bits_ge32; omega
          rw [hlong, UScalar.cast_val_eq, Nat.mod_eq_of_lt hsz, hbB]
        · rw [treeTable, ← hbB, ← hent, hat']
          exact (List.take_of_length_le (by simp)).symm
        · have := hcnt c hc
          rw [this, lengthsOf, hbB]
          by_cases h : 0 < c ∧ c ≤ B
          · rw [if_pos (by omega), if_pos h]
          · rw [if_neg (by omega), if_neg h]
            simp only [Array.repeat_val, List.getElem?_replicate]
            rw [if_pos (by simp; omega)]
            rfl

end zstd_decoder
