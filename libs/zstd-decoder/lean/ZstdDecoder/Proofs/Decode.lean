/-
The table `Huffman::of` builds decodes as RFC 8878 section 4.2.2 does: for every 11-bit window
`y`, entry `y` holds the symbol whose prefix code (section 4.2.1.3, `spec.code`) the top
Max_Number_of_Bits bits of `y` start with, and that code's Number_of_Bits.
-/
module
public import ZstdDecoder.Proofs.Of
@[expose] public section
open Aeneas Aeneas.Std Result
open zstd_decoder.spec

namespace zstd_decoder

/-- Group `i` of the code order: the symbols of weight `i + 1`, in symbol order. -/
abbrev grp (full : List Nat) (i : Nat) : List Nat := withWeight full (i + 1)

/-- The code space the groups below `i` take. -/
def below (full : List Nat) (i : Nat) : Nat :=
  ((List.range i).map fun j => (grp full j).length * 2 ^ j).sum

theorem below_zero (full : List Nat) : below full 0 = 0 := by simp [below]

theorem below_succ (full : List Nat) (i : Nat) :
    below full (i + 1) = below full i + (grp full i).length * 2 ^ i := by
  simp [below, List.range_succ, List.sum_append]

theorem below_mono (full : List Nat) (i j : Nat) (h : i ≤ j) : below full i ≤ below full j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih => rw [← Nat.add_assoc, below_succ]; omega

theorem codeOrder_eq (full : List Nat) (B : Nat) :
    codeOrder full B = (List.range B).flatMap (grp full) := rfl

theorem mem_grp (full : List Nat) (i s : Nat) (h : s ∈ grp full i) : full.getD s 0 = i + 1 := by
  simp only [grp, withWeight, List.mem_filter, decide_eq_true_eq] at h
  exact h.2

theorem grp_nodup (full : List Nat) (i : Nat) : (grp full i).Nodup :=
  List.Nodup.filter _ List.nodup_range

/-- A flat map over `range B` split at `j`. -/
theorem flatMap_range_split {α : Type _} (g : Nat → List α) (B j : Nat) (h : j < B) :
    ∃ R, (List.range B).flatMap g = (List.range j).flatMap g ++ g j ++ R := by
  obtain ⟨d, rfl⟩ : ∃ d, B = j + 1 + d := ⟨B - j - 1, by omega⟩
  refine ⟨((List.range d).map (j + 1 + ·)).flatMap g, ?_⟩
  rw [List.range_add, List.flatMap_append, List.range_succ, List.flatMap_append]
  simp

theorem share_grp (full : List Nat) (j : Nat) (l : List Nat) (h : ∀ t ∈ l, t ∈ grp full j) :
    (l.map fun t => huffShare (full.getD t 0)).sum = l.length * 2 ^ j := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ih (fun t ht => h t (List.mem_cons_of_mem a ht)), mem_grp full j a (h a List.mem_cons_self)]
    simp only [huffShare, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem share_below (full : List Nat) (j : Nat) :
    (((List.range j).flatMap (grp full)).map fun t => huffShare (full.getD t 0)).sum =
      below full j := by
  induction j with
  | zero => simp [below]
  | succ j ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih, below_succ]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [share_grp full j _ (fun t ht => ht)]

theorem takeWhile_ne (A C : List Nat) (t : Nat) (h : t ∉ A) :
    (A ++ t :: C).takeWhile (fun x => decide (x ≠ t)) = A := by
  induction A with
  | nil => simp
  | cons a A ih =>
    have ha : a ≠ t := fun e => h (e ▸ List.mem_cons_self)
    rw [List.cons_append, List.takeWhile_cons_of_pos (by simpa using ha),
      ih (fun hm => h (List.mem_cons_of_mem a hm))]

/-- Section 4.2.1.3: the `k`-th symbol of weight `j + 1` starts its code after the groups below
and the `k` symbols before it. -/
theorem codeStart_at (full : List Nat) (B j k : Nat) (hj : j < B) (hk : k < (grp full j).length) :
    codeStart full B ((grp full j)[k]) = below full j + k * 2 ^ j := by
  obtain ⟨R, hR⟩ := flatMap_range_split (grp full) B j hj
  have hsplit : grp full j = (grp full j).take k ++ (grp full j)[k] :: (grp full j).drop (k + 1) := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  have hnot : (grp full j)[k] ∉ (List.range j).flatMap (grp full) ++ (grp full j).take k := by
    intro hm
    rcases List.mem_append.mp hm with h1 | h1
    · obtain ⟨j', hj', hm'⟩ := List.mem_flatMap.mp h1
      have e1 := mem_grp full j' _ hm'
      have e2 := mem_grp full j _ (List.getElem_mem hk)
      simp only [List.mem_range] at hj'
      omega
    · obtain ⟨m, hm, he⟩ := List.mem_take_iff_getElem.mp h1
      have := (List.Nodup.getElem_inj_iff (grp_nodup full j)).mp he
      omega
  have horder : codeOrder full B = ((List.range j).flatMap (grp full) ++ (grp full j).take k) ++
      (grp full j)[k] :: ((grp full j).drop (k + 1) ++ R) := by
    rw [codeOrder_eq, hR]
    conv => lhs; rw [hsplit]
    simp only [List.append_assoc, List.cons_append]
  unfold codeStart
  rw [horder, takeWhile_ne _ _ _ hnot, List.map_append, List.sum_append, share_below,
    share_grp full j _ (fun t ht => List.mem_of_mem_take ht), List.length_take,
    Nat.min_eq_left (by omega)]

/-- The groups fill the code space: `below B` is 2^Max_Number_of_Bits. -/
theorem below_top (full : List Nat) (B : Nat) (hle : ∀ w ∈ full, w ≤ B)
    (htot : (full.map huffShare).sum = 2 ^ B) : below full B = 2 ^ B := by
  rw [← htot, share_sum_count full B hle, below]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [grp, withWeight_length]

/-- Each group starts on a multiple of its symbols' share. -/
theorem below_aligned (full : List Nat) (B j : Nat) (hj : j ≤ B) (hle : ∀ w ∈ full, w ≤ B)
    (htot : (full.map huffShare).sum = 2 ^ B) : 2 ^ j ∣ below full j := by
  have hstep : ∀ d, ∃ Q, below full (j + d) = below full j + 2 ^ j * Q := by
    intro d
    induction d with
    | zero => exact ⟨0, by simp⟩
    | succ d ih =>
      obtain ⟨Q, hQ⟩ := ih
      refine ⟨Q + (grp full (j + d)).length * 2 ^ d, ?_⟩
      rw [← Nat.add_assoc, below_succ, hQ, Nat.pow_add]
      ring
  obtain ⟨Q, hQ⟩ := hstep (B - j)
  rw [show j + (B - j) = B by omega, below_top full B hle htot] at hQ
  have hd : 2 ^ j ∣ 2 ^ B := Nat.pow_dvd_pow 2 hj
  rw [hQ] at hd
  exact (Nat.dvd_add_left (Nat.dvd_mul_right _ _)).mp hd

theorem numberOfBits_grp (B j : Nat) (hj : j < B) : numberOfBits B (j + 1) = B - j := by
  simp only [numberOfBits, Nat.add_one_ne_zero, ite_false]; omega

theorem div_eq_iff_range (x c p : Nat) (hp : 0 < p) : x / p = c ↔ c * p ≤ x ∧ x < (c + 1) * p := by
  constructor
  · rintro rfl
    exact ⟨Nat.div_mul_le_self x p, by rw [Nat.succ_mul]; exact Nat.lt_div_mul_add hp⟩
  · rintro ⟨h1, h2⟩
    exact Nat.div_eq_of_lt_le h1 h2

/-- The decoding test of section 4.2.2 for the `k`-th symbol of weight `j + 1`: the window
starts with its code exactly when it falls in the symbol's share of the code space. -/
theorem window_test (full : List Nat) (B j k x : Nat) (hj : j < B) (hk : k < (grp full j).length)
    (hal : 2 ^ j ∣ below full j) :
    (x / 2 ^ (B - numberOfBits B (full.getD (grp full j)[k] 0)) =
      spec.code full B (grp full j)[k]) ↔
      below full j + k * 2 ^ j ≤ x ∧ x < below full j + (k + 1) * 2 ^ j := by
  have hw := mem_grp full j _ (List.getElem_mem hk)
  obtain ⟨a, ha⟩ := hal
  have hp : 0 < 2 ^ j := Nat.two_pow_pos j
  have e0 : below full j + k * 2 ^ j = (a + k) * 2 ^ j := by rw [ha]; ring
  have e1 : below full j + (k + 1) * 2 ^ j = (a + k + 1) * 2 ^ j := by rw [ha]; ring
  rw [hw, numberOfBits_grp B j hj, show B - (B - j) = j by omega, spec.code,
    codeStart_at full B j k hj hk, hw, e0, e1]
  simp only [huffShare, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
  rw [Nat.mul_div_cancel _ hp]
  exact div_eq_iff_range x (a + k) (2 ^ j) hp

theorem codeOrder_split (full : List Nat) (B j k : Nat) (hj : j < B) (hk : k < (grp full j).length) :
    ∃ R, codeOrder full B = ((List.range j).flatMap (grp full) ++ (grp full j).take k) ++
      (grp full j)[k] :: R := by
  obtain ⟨R, hR⟩ := flatMap_range_split (grp full) B j hj
  refine ⟨(grp full j).drop (k + 1) ++ R, ?_⟩
  have hsplit : grp full j = (grp full j).take k ++ (grp full j)[k] :: (grp full j).drop (k + 1) := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  rw [codeOrder_eq, hR]
  conv => lhs; rw [hsplit]
  simp only [List.append_assoc, List.cons_append]

/-- Section 4.2.2: a window in the share of the `k`-th symbol of weight `j + 1` decodes to that
symbol, with Number_of_Bits `Max_Number_of_Bits - j`. -/
theorem decodeWindow_at (full : List Nat) (B j k x : Nat) (hj : j < B)
    (hk : k < (grp full j).length) (hle : ∀ w ∈ full, w ≤ B)
    (htot : (full.map huffShare).sum = 2 ^ B)
    (hx1 : below full j + k * 2 ^ j ≤ x) (hx2 : x < below full j + (k + 1) * 2 ^ j) :
    decodeWindow full B x = some ((grp full j)[k], B - j) := by
  obtain ⟨R, hR⟩ := codeOrder_split full B j k hj hk
  unfold decodeWindow
  rw [hR, List.find?_append, List.find?_cons_of_pos]
  · rw [List.find?_eq_none.mpr]
    · simp only [Option.none_or, Option.map_some, mem_grp full j _ (List.getElem_mem hk),
        numberOfBits_grp B j hj]
    intro a ha
    simp only [decide_eq_true_eq]
    rcases List.mem_append.mp ha with h1 | h1
    · obtain ⟨j', hj', hm'⟩ := List.mem_flatMap.mp h1
      simp only [List.mem_range] at hj'
      obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hm'
      rw [window_test full B j' k' x (by omega) hk' (below_aligned full B j' (by omega) hle htot)]
      have h3 : (k' + 1) * 2 ^ j' ≤ (grp full j').length * 2 ^ j' :=
        Nat.mul_le_mul_right _ (by omega)
      have h4 := below_succ full j'
      have h5 := below_mono full (j' + 1) j (by omega)
      omega
    · obtain ⟨k', hk', rfl⟩ := List.mem_take_iff_getElem.mp h1
      have hk'' : k' < k := by omega
      rw [window_test full B j k' x hj (by omega) (below_aligned full B j (by omega) hle htot)]
      have h3 : (k' + 1) * 2 ^ j ≤ k * 2 ^ j := Nat.mul_le_mul_right _ (by omega)
      omega
  · simp only [decide_eq_true_eq]
    rw [window_test full B j k x hj hk (below_aligned full B j (by omega) hle htot)]
    exact ⟨hx1, hx2⟩

/-- Every window of a complete tree lies in the share of one symbol. -/
theorem locate (full : List Nat) (B x : Nat) (hB : 1 ≤ B) (htop : below full B = 2 ^ B)
    (hx : x < 2 ^ B) :
    ∃ j k, ∃ hj : j < B, ∃ hk : k < (grp full j).length,
      below full j + k * 2 ^ j ≤ x ∧ x < below full j + (k + 1) * 2 ^ j := by
  have hex : ∃ i, x < below full (i + 1) :=
    ⟨B - 1, by rw [show B - 1 + 1 = B by omega, htop]; exact hx⟩
  have hi := Nat.find_spec hex
  have hiB : Nat.find hex ≤ B - 1 :=
    Nat.find_min' hex (by rw [show B - 1 + 1 = B by omega, htop]; exact hx)
  have hlow : below full (Nat.find hex) ≤ x := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, below_zero]; omega
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
      omega
  set j := Nat.find hex
  have hsucc := below_succ full j
  have hp : 0 < 2 ^ j := Nat.two_pow_pos j
  have hlt : x - below full j < (grp full j).length * 2 ^ j := by omega
  refine ⟨j, (x - below full j) / 2 ^ j, by omega, (Nat.div_lt_iff_lt_mul hp).mpr hlt, ?_, ?_⟩
  · have := Nat.div_mul_le_self (x - below full j) (2 ^ j)
    omega
  · have := Nat.lt_div_mul_add (a := x - below full j) hp
    rw [Nat.succ_mul]
    omega

/-- Entry `y` of the table: the `k`-th symbol of weight `j + 1` when the top bits of `y` fall
in its share. -/
theorem treeTable_at (full : List Nat) (B j k y : Nat) (hj : j < B)
    (hk : k < (grp full j).length)
    (hy1 : below full j + k * 2 ^ j ≤ y / 2 ^ (11 - B))
    (hy2 : y / 2 ^ (11 - B) < below full j + (k + 1) * 2 ^ j) :
    (treeTable full B)[y]? = some (entryVal (B - j) (grp full j)[k]) := by
  set K := 2 ^ (11 - B) with hKd
  have hK : 0 < K := Nat.two_pow_pos _
  have hp : 0 < 2 ^ j := Nat.two_pow_pos j
  let piece : Nat → List Nat := fun i =>
    (withWeight full (i + 1)).flatMap fun s => List.replicate (2 ^ (i + (11 - B))) (entryVal (B - i) s)
  obtain ⟨R, hR⟩ := flatMap_range_split piece B j hj
  have hA : ((List.range j).flatMap piece).length = below full j * K := by
    have : (List.range j).flatMap piece = tbl B (withWeight full) j := rfl
    rw [this, tbl_length_eq, below, ← sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro i _
    rw [Nat.pow_add, Nat.mul_assoc]
  have hP : (piece j).length = (grp full j).length * (2 ^ j * K) := by
    have := tbl_piece_length B (withWeight full) j
    simp only [piece]
    rw [this, Nat.pow_add]
  -- Where `y` falls.
  set x := y / K with hxd
  have hyx := Nat.div_mul_le_self y K
  have hAy : below full j * K ≤ y := le_trans (Nat.mul_le_mul_right K (by omega)) hyx
  set m := y - below full j * K with hmd
  have hym : y = m + below full j * K := by omega
  have hmK : m / K = x - below full j := by
    have := Nat.add_mul_div_right m (below full j) hK
    rw [← hym] at this
    omega
  have hn : 2 ^ (j + (11 - B)) = K * 2 ^ j := by rw [Nat.pow_add, Nat.mul_comm]
  have hmn : m / (K * 2 ^ j) = k := by
    rw [← Nat.div_div_eq_div_mul, hmK, div_eq_iff_range _ _ _ hp]
    omega
  have hmlt : m < (grp full j).length * (2 ^ j * K) := by
    have h1 := Nat.lt_mul_div_succ m hK
    have h2 : m / K + 1 ≤ (grp full j).length * 2 ^ j := by
      have := Nat.mul_le_mul_right (2 ^ j) (show k + 1 ≤ (grp full j).length by omega)
      omega
    have h3 := Nat.mul_le_mul_left K h2
    calc m < K * (m / K + 1) := h1
      _ ≤ K * ((grp full j).length * 2 ^ j) := h3
      _ = (grp full j).length * (2 ^ j * K) := by ring
  have htt : treeTable full B = (List.range j).flatMap piece ++ (piece j ++ R) := by
    rw [List.append_assoc] at hR
    exact hR
  rw [htt, List.getElem?_append_right (by omega), hA, ← hmd,
    List.getElem?_append_left (by rw [hP]; exact hmlt)]
  simp only [piece]
  rw [flatMap_replicate_getElem? _ _ (Nat.two_pow_pos _), if_pos (by rw [hn]; rw [Nat.mul_comm K]; simpa [Nat.mul_comm] using hmlt),
    hn, hmn, List.getElem?_eq_getElem hk]
  rfl

/-- RFC 8878 section 4.2.2 on the table `of` builds: for every 11-bit window `y`, the symbol
whose prefix code the window's top Max_Number_of_Bits bits start with sits at entry `y`, with
its Number_of_Bits. -/
theorem treeTable_decode (full : List Nat) (B : Nat) (hB1 : 1 ≤ B) (hB : B ≤ 11)
    (hle : ∀ w ∈ full, w ≤ B) (htot : (full.map huffShare).sum = 2 ^ B) (y : Nat)
    (hy : y < 2048) :
    ∃ s n, decodeWindow full B (y / 2 ^ (11 - B)) = some (s, n) ∧
      (treeTable full B)[y]? = some (entryVal n s) := by
  have htop := below_top full B hle htot
  have hx : y / 2 ^ (11 - B) < 2 ^ B := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show B + (11 - B) = 11 by omega]
    exact hy
  obtain ⟨j, k, hj, hk, h1, h2⟩ := locate full B _ hB1 htop hx
  exact ⟨_, _, decodeWindow_at full B j k _ hj hk hle htot h1 h2, treeTable_at full B j k y hj hk h1 h2⟩

/-- What section 4.2.1 guarantees of a tree it accepts: Max_Number_of_Bits from 1 to 11, no
weight above it, and shares that fill the code space. -/
theorem tree_facts (ws full : List Nat) (B : Nat) (h : spec.weights ws = .tree full B) :
    1 ≤ B ∧ B ≤ 11 ∧ (∀ w ∈ full, w ≤ B) ∧ (full.map huffShare).sum = 2 ^ B := by
  simp only [spec.weights] at h
  split at h
  · cases h
  rename_i hT0
  split at h
  · cases h
  rename_i hlong
  split at h
  · cases h
  rename_i hp2
  split at h
  · cases h
  split at h
  · cases h
  injection h with hf hB
  subst hf hB
  set T := (ws.map huffShare).sum
  have hlt := Nat.lt_log2_self (n := T)
  set L := 2 ^ (Nat.log2 T + 1) - T
  have hL0 : L ≠ 0 := by omega
  have hLlt : Nat.log2 L < Nat.log2 T + 1 := (Nat.log2_lt hL0).mpr (by omega)
  have hLp : 2 ^ Nat.log2 L = L := by
    have := (Nat.isPowerOfTwo'_iff L).mpr (not_not.mp hp2)
    simpa [Nat.isPowerOfTwo'] using this
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro w hw'
    rcases List.mem_append.mp hw' with h | h
    · have := share_le_total _ w h
      by_cases h0 : w = 0
      · omega
      · simp only [huffShare, h0, ite_false] at this
        have : 2 ^ (w - 1) < 2 ^ (Nat.log2 T + 1) := by omega
        have := (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
        omega
    · simp only [List.mem_singleton] at h; omega
  · simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    simp only [huffShare, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, hLp]
    omega

/-- What `of` leaves, against RFC 8878 sections 4.2.1 and 4.2.2: `OfAgrees`, and on an accepted
tree every 11-bit window `y` finds at entry `y` the symbol whose prefix code the window's top
Max_Number_of_Bits bits start with, and its Number_of_Bits. -/
def OfRfc (ws : List Nat) (self : Huffman) (r : core.result.Result Unit Error) (h : Huffman) :
    Prop :=
  OfAgrees ws self r h ∧
    ∀ full B, spec.weights ws = .tree full B →
      ∀ y < 2048, ∃ s n, decodeWindow full B (y / 2 ^ (11 - B)) = some (s, n) ∧
        (h.entries.val[y]?).map (·.val) = some (entryVal n s)

/-- `Huffman::of` against RFC 8878 sections 4.2.1 and 4.2.2: the refusals of `of_spec`, and on
an accepted tree every 11-bit window `y` finds at entry `y` the symbol whose prefix code the
window's top Max_Number_of_Bits bits start with, and its Number_of_Bits. -/
theorem of_rfc (self : Huffman) (weights : Std.Array Std.U8 256#usize) (count : Std.Usize)
    (hc : count.val ≤ 256) :
    Huffman.of self weights count ⦃ r => OfRfc (firstWeights weights count.val) self r.1 r.2.1 ⦄ := by
  apply WP.spec_mono (of_spec self weights count hc)
  intro r hr
  refine ⟨hr, fun full B hw y hy => ?_⟩
  obtain ⟨h1, h2, hle, htot⟩ := tree_facts _ full B hw
  obtain ⟨s, n, hd, ht⟩ := treeTable_decode full B h1 h2 hle htot y hy
  refine ⟨s, n, hd, ?_⟩
  have hent : r.2.1.entries.val.map (·.val) = treeTable full B := by
    have := hr.2.2
    simp only [hw] at this
    exact this.2.2.1
  rw [← List.getElem?_map, hent, ht]

end zstd_decoder
