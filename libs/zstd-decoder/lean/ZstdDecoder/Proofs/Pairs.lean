/-
`Huffman::build_pairs` and `Huffman::pair` against RFC 8878 section 4.2.2: the paired table,
whose entry for each 11-bit window holds the one or two symbols whose codes the window starts
with, and the bits they read.
-/
module
public import ZstdDecoder.Proofs.FourStreams
import ZstdDecoder.Proofs.Scatter
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
open zstd_decoder.spec

namespace zstd_decoder

/-- RFC 8878 section 4.2.2, two symbols at a time. For an 11-bit window `x` of a stream (the
next bits to read, highest first), the first symbol is the one whose code the window's top
Max_Number_of_Bits bits start with, of `n1` bits. When the code after it also lies within the
11 bits, of `n2` bits, the entry gives both symbols and `n1 + n2` bits read; otherwise the first
symbol and its `n1` bits. The entry holds the bits read in its low byte, the symbols in bytes 1
and 2, and the count of symbols in its top two bits. -/
def pairEntry (full : List Nat) (B x : Nat) : Nat :=
  match decodeWindow full B (x / 2 ^ (11 - B)) with
  | none => 0
  | some (s1, n1) =>
    match decodeWindow full B (x * 2 ^ n1 % 2048 / 2 ^ (11 - B)) with
    | some (s2, n2) =>
      if n1 + n2 ≤ 11 then n1 + n2 + 256 * s1 + 65536 * s2 + 2 * 2 ^ 30 else n1 + 256 * s1 + 2 ^ 30
    | none => n1 + 256 * s1 + 2 ^ 30

/-- A pair entry without its first symbol: what a row holds for the windows whose first code is
`n` bits long and whose bits after it are `j`. -/
def rowEntry (full : List Nat) (B n j : Nat) : Nat :=
  match decodeWindow full B (j * 2 ^ n % 2048 / 2 ^ (11 - B)) with
  | some (s2, n2) => if n + n2 ≤ 11 then n + n2 + 65536 * s2 + 2 * 2 ^ 30 else n + 2 ^ 30
  | none => n + 2 ^ 30

theorem u16_bytes (x : Std.U16) :
    (core.num.U16.to_le_bytes x).val.map UScalar.val = [x.val % 256, x.val / 256 % 256] := by
  have h : (core.num.U16.to_le_bytes x).val = x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8) := by
    have := core.num.U16.to_le_bytes.step_spec x
    simpa [lift, WP.spec_ok] using this
  have hx : x.bv.toLEBytes = [x.bv.setWidth 8, ((x.bv >>> 8).setWidth 8).setWidth 8] := by
    rw [BitVec.toLEBytes, if_pos (by omega), BitVec.toLEBytes, if_pos (by omega), BitVec.toLEBytes,
      if_neg (by omega)]
  rw [h, hx]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  constructor
  · show (x.bv.setWidth 8).toNat = x.bv.toNat % 256
    simp [BitVec.toNat_setWidth]
  · show (((x.bv >>> 8).setWidth 8).setWidth 8).toNat = x.bv.toNat / 256 % 256
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := x.bv.isLt
    omega

theorem u16_byte0' (x : Std.U16) (b : Std.U8) (hl : 0 < (core.num.U16.to_le_bytes x).val.length)
    (h : b = (core.num.U16.to_le_bytes x).val[0]) : b.val = x.val % 256 := by
  have := congrArg (·[0]?) (u16_bytes x)
  simp only [List.getElem?_map, List.getElem?_eq_getElem hl, Option.map_some, List.getElem?_cons_zero,
    Option.some.injEq] at this
  rw [h]; exact this

theorem u16_byte1' (x : Std.U16) (b : Std.U8) (hl : 1 < (core.num.U16.to_le_bytes x).val.length)
    (h : b = (core.num.U16.to_le_bytes x).val[1]) : b.val = x.val / 256 % 256 := by
  have := congrArg (·[1]?) (u16_bytes x)
  simp only [List.getElem?_map, List.getElem?_eq_getElem hl, Option.map_some, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.some.injEq] at this
  rw [h]; exact this

theorem u32_from_le (a b c d : Std.U8) :
    (core.num.U32.from_le_bytes (Array.make 4#usize [a, b, c, d] (by simp))).val =
      a.val + 256 * b.val + 65536 * c.val + 16777216 * d.val := by
  rw [show (core.num.U32.from_le_bytes (Array.make 4#usize [a, b, c, d] (by simp))).val =
      (BitVec.fromLEBytes [a.bv, b.bv, c.bv, d.bv]).toNat by
    simp only [core.num.U32.from_le_bytes, UScalar.val, BitVec.toNat_cast]; rfl]
  rw [fromLEBytes_toNat]
  simp only [leBits]
  show a.val + 256 * (b.val + 256 * (c.val + 256 * (d.val + 256 * 0))) = _
  ring

theorem tree_entry (full : List Nat) (B : Nat) (hc : Complete full B) (entries : Std.Array Std.U16 2048#usize)
    (he : entries.val.map UScalar.val = treeTable full B) (y : Nat) (hy : y < 2048) :
    ∃ s n, decodeWindow full B (y / 2 ^ (11 - B)) = some (s, n) ∧ 1 ≤ n ∧ n ≤ B ∧ s < 256 ∧
      (entries.val[y]!).val = n + 256 * s := by
  obtain ⟨hB1, hB, hle, htot⟩ := hc
  obtain ⟨s, n, hdw, hent⟩ := treeTable_decode full B hB1 hB hle htot y hy
  have hx : y / 2 ^ (11 - B) < 2 ^ B := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show B + (11 - B) = 11 by omega]
    exact hy
  obtain ⟨s', n', hdw', hn1, hnB, -⟩ := decode_prefix full B _ ⟨hB1, hB, hle, htot⟩ hx
  rw [hdw] at hdw'
  injection hdw' with h; injection h with hs hn; subst hs hn
  have hl : entries.val.length = 2048 := by simp
  have h2 : (List.map UScalar.val entries.val)[y]? = some (entryVal n s) := by rw [he]; exact hent
  rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)] at h2
  simp only [Option.map_some, Option.some.injEq] at h2
  have hb := (entries.val[y]'(by omega)).hBounds
  simp only [UScalar.size_def, UScalarTy.U16_numBits_eq] at hb
  refine ⟨s, n, hdw, hn1, hnB, ?_, ?_⟩
  · rw [h2] at hb; simp only [entryVal] at hb; omega
  · rw [getElem!_pos _ y (by omega), h2]; rfl

theorem getElem!_append_left' {α : Type _} [Inhabited α] {l1 l2 : List α} {i : Nat} (h : i < l1.length) :
    (l1 ++ l2)[i]! = l1[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]

theorem getElem!_append_right' {α : Type _} [Inhabited α] {l1 l2 : List α} {i : Nat} (h : l1.length ≤ i) :
    (l1 ++ l2)[i]! = l2[i - l1.length]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_right h]

theorem getElem!_set_ne' {α : Type _} [Inhabited α] {l : List α} {i j : Nat} {x : α} (h : i ≠ j) :
    (l.set i x)[j]! = l[j]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne h]


theorem select_unpredictable_spec {T : Type _} (b : Bool) (t f : T) :
    core.hint.select_unpredictable b t f ⦃ r => r = if b then t else f ⦄ := by
  unfold core.hint.select_unpredictable; simp

theorem pair_row_loop_spec (full : List Nat) (B : Nat) (hc : Complete full B)
    (i : Std.Usize) (hi : i.val = 2048) (entries : Std.Array Std.U16 2048#usize)
    (he : entries.val.map UScalar.val = treeTable full B) (n : Std.U32) (hn1 : 1 ≤ n.val) (hn : n.val ≤ 11)
    (first_bits : Std.U8) (hfb : first_bits.val = n.val) (row : Std.Array Std.U32 1024#usize)
    (run : Std.Usize) (hrun : run.val = 2 ^ (11 - n.val)) :
    pair_row_loop i entries n first_bits row run 0#usize ⦃ r =>
      ∀ j < run.val, (r.val[j]!).val = rowEntry full B n.val j ⦄ := by
  have hB := hc.2.1
  unfold pair_row_loop
  refine loop_run _ (fun x : Std.Array Std.U32 1024#usize × Std.Usize => run.val - x.2.val)
    (fun x => x.2.val ≤ run.val ∧ ∀ j < x.2.val, (x.1.val[j]!).val = rowEntry full B n.val j)
    (fun _ (r : Std.Array Std.U32 1024#usize) => ∀ j < run.val, (r.val[j]!).val = rowEntry full B n.val j)
    ?_ (row, 0#usize) ⟨by simp, fun j hj => absurd hj (by simp)⟩
  rintro ⟨rw0, rest⟩ ⟨hr, hd⟩
  dsimp only at hr hd ⊢
  unfold pair_row_loop.body
  split
  · rename_i hlt
    have hp : 2 ^ (11 - n.val) * 2 ^ n.val = 2048 := by
      rw [← Nat.pow_add, show 11 - n.val + n.val = 11 by omega]
    have hrn : rest.val * 2 ^ n.val < 2048 := by
      have : rest.val < 2 ^ (11 - n.val) := by scalar_tac
      nlinarith
    have hnb : n.val < System.Platform.numBits := by rcases System.Platform.numBits_eq with h | h <;> omega
    step as ⟨i1, hi1, hi1b⟩
    have hW : rest.val * 2 ^ n.val < Usize.size := by have := usize_ge32; omega
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hW] at hi1
    step as ⟨i2, hi2⟩
    rw [hi1, hi, Nat.mod_eq_of_lt hrn] at hi2
    obtain ⟨s2, n2, hdw, hn21, hn2B, hs2, hent⟩ := tree_entry full B hc entries he _ hrn
    step as ⟨i3, hi3⟩
    have hi3v : i3.val = n2 + 256 * s2 := by
      rw [hi3, ← getElem!_pos entries.val i2.val (by simp; omega), hi2]; exact hent
    simp only [lift, bind_ok]
    step as ⟨sb, hsb⟩
    step as ⟨sc, hsc⟩
    have hsbv : sb.val = n2 := by rw [u16_byte0' i3 sb (by simp) hsb, hi3v]; omega
    have hscv : sc.val = s2 := by rw [u16_byte1' i3 sc (by simp) hsc, hi3v]; omega
    step*
    have h7 : i7.val = 128 := by rw [i7_post]; simp [U8.size, U8.numBits]
    have h9 : i9.val = 64 := by rw [i9_post]; simp [U8.size, U8.numBits]
    step with select_unpredictable_spec as ⟨i11, hi11⟩
    have hrw : rest.val < rw0.length := by
      have h1 : rw0.length = 1024 := by simp [Std.Array.length]
      have h2 : run.val ≤ 1024 := by
        rw [hrun]; exact le_trans (Nat.pow_le_pow_right (by norm_num) (show 11 - n.val ≤ 10 by omega)) (by norm_num)
      have : rest.val < run.val := by scalar_tac
      omega
    step*
    have h5 : i5.val = n.val + n2 := by rw [i5_post, core.convert.num.FromU32U8.from_val_eq, hsbv]
    have h6 : i6.val = n.val + n2 := by rw [i6_post, hfb, hsbv]
    refine ⟨⟨by scalar_tac, fun j hj => ?_⟩, by scalar_tac, fun _ h => h⟩
    rw [a1_post, Array.set_val_eq]
    by_cases hjr : j = rest.val
    · subst hjr
      rw [getElem!_pos _ _ (by simp [Std.Array.length] at hrw ⊢; omega), List.getElem_set_self, hi11]
      simp only [rowEntry, Nat.mod_eq_of_lt hrn, hdw]
      have h11 : HUFFMAN_BITS.val = 11 := huffman_bits_11
      by_cases hb : n.val + n2 ≤ 11
      · have : (i5 ≤ HUFFMAN_BITS) := by scalar_tac
        rw [if_pos (by simpa using this), if_pos hb, u32_from_le, h6, h7, hscv]
        simp
      · have : ¬ (i5 ≤ HUFFMAN_BITS) := by scalar_tac
        rw [if_neg (by simpa using this), if_neg hb, u32_from_le, h9, hfb]
        simp
    · rw [getElem!_set_ne' (Ne.symm hjr)]
      exact hd j (by scalar_tac)
  · rename_i hge
    simp only [Steps, WP.spec_ok]
    have : rest.val = run.val := by scalar_tac
    exact fun j hj => hd j (by omega)

/-- Setting a byte of a value whose byte is clear: `a ||| b << 8` adds `b << 8`. -/
theorem lor_byte1 (lo hi b : Nat) (hlo : lo < 256) (hb : b < 256) :
    (lo + 65536 * hi) ||| (b * 256) = lo + 65536 * hi + b * 256 := by
  have e : lo + 65536 * hi = ((hi * 256) <<< 8) ||| lo := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega : lo < 2 ^ 8), Nat.shiftLeft_eq]; ring
  have e2 : b * 256 = b <<< 8 := by rw [Nat.shiftLeft_eq]
  have e3 : (hi * 256) ||| b = hi * 256 + b := by
    rw [show hi * 256 = hi <<< 8 by rw [Nat.shiftLeft_eq],
      Nat.shiftLeft_add_eq_or_of_lt (by omega : b < 2 ^ 8)]
  conv_lhs => rw [e, e2, Nat.lor_assoc, Nat.lor_comm lo, ← Nat.lor_assoc, ← Nat.shiftLeft_or_distrib, e3,
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega : lo < 2 ^ 8), Nat.shiftLeft_eq]
  ring

theorem at_most_two_spec (row : Slice Std.U32) (h : ∀ k < row.length, (row.val[k]!).val / 2 ^ 30 ≤ 2) :
    at_most_two row ⦃ b => b = true ⦄ := by
  unfold at_most_two at_most_two_loop
  refine loop_run _ (fun k : Std.Usize => row.length - k.val) (fun _ => True)
    (fun _ (b : Bool) => b = true) ?_ 0#usize trivial
  intro k _
  unfold at_most_two_loop.body
  simp only [Slice.len]
  split
  · rename_i hlt
    have hk : k.val < row.length := by scalar_tac
    step as ⟨x, hx⟩
    step as ⟨y, hy, _⟩
    have hyv : y.val = x.val / 2 ^ 30 := by rw [hy, Nat.shiftRight_eq_div_pow]
    have hxk : x.val / 2 ^ 30 ≤ 2 := by
      have := h k.val hk; rw [getElem!_pos _ _ (by simpa using hk)] at this; rw [hx]; exact this
    split
    · rename_i hgt; exfalso; scalar_tac
    · step*
      simp only [Steps]
      exact ⟨trivial, by scalar_tac, fun _ h => h⟩
  · simp [Steps]

theorem pairs_const_spec : PAIRS ⦃ v => v.val = 2048 ⦄ := by
  unfold PAIRS
  have h11 := huffman_bits_11
  have : HUFFMAN_BITS.val < System.Platform.numBits := by rcases System.Platform.numBits_eq with h | h <;> omega
  step as ⟨v, hv, _⟩
  rw [hv, h11]
  have := usize_ge32
  rw [Nat.mod_eq_of_lt (by simp; omega)]
  rfl

/-- A row entry's top two bits count one or two symbols. -/
theorem rowEntry_top (full : List Nat) (B : Nat) (hc : Complete full B) (entries : Std.Array Std.U16 2048#usize)
    (he : entries.val.map UScalar.val = treeTable full B) (n j : Nat) (hn : n ≤ 11) :
    rowEntry full B n j / 2 ^ 30 ≤ 2 := by
  have hB := hc.2.1
  obtain ⟨s2, n2, hdw, -, hn2B, hs2, -⟩ := tree_entry full B hc entries he (j * 2 ^ n % 2048)
    (Nat.mod_lt _ (by norm_num))
  unfold rowEntry
  rw [hdw]
  simp only
  split <;> omega

theorem pair_row_spec (full : List Nat) (B : Nat) (hc : Complete full B) (entries : Std.Array Std.U16 2048#usize)
    (he : entries.val.map UScalar.val = treeTable full B) (n : Std.U32) (hn1 : 1 ≤ n.val) (hn : n.val ≤ 11)
    (first_bits : Std.U8) (hfb : first_bits.val = n.val) (row : Std.Array Std.U32 1024#usize) :
    pair_row entries n first_bits row ⦃ r => ∀ j < 2 ^ (11 - n.val), (r.val[j]!).val = rowEntry full B n.val j ⦄ := by
  unfold pair_row
  step with pairs_const_spec as ⟨i, hi⟩
  have hnb : n.val < System.Platform.numBits := by rcases System.Platform.numBits_eq with h | h <;> omega
  step as ⟨run, hrun, _⟩
  have hrun' : run.val = 2 ^ (11 - n.val) := by
    rw [hrun, hi, Nat.shiftRight_eq_div_pow, show (2048 : Nat) = 2 ^ (11 - n.val) * 2 ^ n.val by
      rw [← Nat.pow_add, show 11 - n.val + n.val = 11 by omega], Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have hr1024 : run.val ≤ 1024 := by
    rw [hrun']; exact le_trans (Nat.pow_le_pow_right (by norm_num) (show 11 - n.val ≤ 10 by omega)) (by norm_num)
  simp only [lift, bind_ok, massert, Slice.len]
  have hrl : run ≤ Usize.ofNatCore (row.to_slice.val).length (by simp; scalar_tac) := by
    have : (row.to_slice.val).length = 1024 := by simp
    scalar_tac
  rw [if_pos hrl, bind_ok]
  apply WP.spec_bind (pair_row_loop_spec full B hc i hi entries he n hn1 hn first_bits hfb row run hrun')
  intro row1 hrow1
  step as ⟨s1, hs1, hs1l⟩
  apply WP.spec_bind (at_most_two_spec s1 (fun k hk => by
    have hkr : k < run.val := by omega
    have : (s1.val)[k]! = row1.val[k]! := by
      rw [hs1]
      simp [List.slice, List.getElem!_eq_getElem?_getD, List.getElem?_take, hkr]
    rw [this, hrow1 k hkr]
    exact rowEntry_top full B hc entries he n.val k hn))
  intro b hb
  rw [hb]
  simp only [if_true, bind_ok, WP.spec_ok]
  rw [← hrun']; exact hrow1

theorem flatMap_arr_get {α : Type _} [Inhabited α] {N : Std.Usize} (hN : 0 < N.val) :
    ∀ (L : List (Std.Array α N)) (i : Nat), i < L.length * N.val →
      (L.flatMap (·.val))[i]! = (L[i / N.val]!).val[i % N.val]!
  | [], i, h => by simp at h
  | a :: L, i, h => by
    have ha : a.val.length = N.val := a.property
    rw [List.flatMap_cons]
    by_cases hi : i < N.val
    · have h1 : (a.val ++ L.flatMap (·.val))[i]! = a.val[i]! := by
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (show i < a.val.length by omega)]
      rw [h1, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
      simp
    · have h1 : (a.val ++ L.flatMap (·.val))[i]! = (L.flatMap (·.val))[i - N.val]! := by
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (show a.val.length ≤ i by omega), ha]
      rw [h1, flatMap_arr_get hN L (i - N.val) (by simp [List.length_cons, Nat.succ_mul] at h; omega)]
      have e1 : i / N.val = (i - N.val) / N.val + 1 := by
        rw [Nat.div_eq_sub_div hN (by omega)]
      have e2 : i % N.val = (i - N.val) % N.val := by
        rw [Nat.mod_eq_sub_mod (by omega)]
      rw [e1, e2]
      simp

/-- What `pair_runs` and `long_pair_runs` write over a region of runs of `run` entries: entry
`i` is the row's entry `i % run` with its run's first symbol, byte 1 of the run's first table
entry, set in byte 1. -/
def PairRunsPost (tolen : Nat) (fromv : List Std.U16) (row : List Std.U32) (run : Nat) (r : List Std.U32) :
    Prop :=
  r.length = tolen ∧ ∀ i < tolen, (r[i]!).val = (row[i % run]!).val ||| ((fromv[i / run * run]!).val / 256 % 256 * 256)

theorem first_byte1 (a : Std.U16) (i3 : Std.U32) (b : Std.U8)
    (hl : 1 < (core.num.U16.to_le_bytes a).val.length) (hb : b = (core.num.U16.to_le_bytes a).val[1])
    (h3 : i3.val = (core.convert.num.FromU32U8.from b).val <<< 8 % U32.size) :
    i3.val = a.val / 256 % 256 * 256 := by
  have hbv := u16_byte1' a b hl hb
  rw [h3, core.convert.num.FromU32U8.from_val_eq, hbv, Nat.shiftLeft_eq]
  have : a.val / 256 % 256 < 256 := Nat.mod_lt _ (by norm_num)
  rw [Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)]

theorem pair_runs_inner_spec {N : Std.Usize} (row : Std.Array Std.U32 N) (k : Std.Usize) (first : Std.U32)
    (tov : Slice (Std.Array Std.U32 N)) (hk : k.val < tov.length) :
    pair_runs_loop0_loop0 row tov k first 0#usize ⦃ r => r.length = tov.length ∧
      (∀ k' ≠ k.val, r.val[k']! = tov.val[k']!) ∧
      ∀ j < N.val, ((r.val[k.val]!).val[j]!).val = (row.val[j]!).val ||| first.val ⦄ := by
  unfold pair_runs_loop0_loop0
  refine loop_run _ (fun x : Slice (Std.Array Std.U32 N) × Std.Usize => N.val - x.2.val)
    (fun x => x.2.val ≤ N.val ∧ x.1.length = tov.length ∧ (∀ k' ≠ k.val, x.1.val[k']! = tov.val[k']!) ∧
      ∀ j < x.2.val, ((x.1.val[k.val]!).val[j]!).val = (row.val[j]!).val ||| first.val)
    (fun _ (r : Slice (Std.Array Std.U32 N)) => r.length = tov.length ∧
      (∀ k' ≠ k.val, r.val[k']! = tov.val[k']!) ∧
      ∀ j < N.val, ((r.val[k.val]!).val[j]!).val = (row.val[j]!).val ||| first.val)
    ?_ (tov, 0#usize) ⟨by simp, rfl, fun _ _ => rfl, fun j hj => absurd hj (by simp)⟩
  rintro ⟨t, j⟩ ⟨hj, htl, hne, hd⟩
  dsimp only at hj htl hne hd ⊢
  unfold pair_runs_loop0_loop0.body
  split
  · rename_i hlt
    have hjN : j.val < N.val := by scalar_tac
    have hkt : k.val < t.length := by omega
    step*
    have hkt' : k.val < t.val.length := by simpa [Slice.length] using hkt
    refine ⟨⟨by scalar_tac, by rw [index_mut_back_post]; simp [Slice.length] at htl ⊢; exact htl,
      fun k' hk' => ?_, fun j' hj' => ?_⟩, by scalar_tac, fun _ h => h⟩
    · rw [index_mut_back_post, Slice.set_val_eq, getElem!_set_ne' (Ne.symm hk')]; exact hne k' hk'
    · rw [index_mut_back_post, Slice.set_val_eq, getElem!_pos (t.val.set k.val _) k.val (by simpa using hkt'),
        List.getElem_set_self,
        a1_post, Array.set_val_eq]
      have haN : a.val.length = N.val := a.property
      by_cases hjj : j' = j.val
      · subst hjj
        rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self, i1_post, UScalar.val_or, i_post,
          getElem!_pos row.val _ (by have := row.property; simp at this ⊢; omega)]
      · rw [getElem!_set_ne' (Ne.symm hjj), a_post, ← getElem!_pos t.val k.val hkt']
        exact hd j' (by scalar_tac)
  · simp only [Steps, WP.spec_ok]
    have : j.val = N.val := by scalar_tac
    exact ⟨htl, hne, fun j' hj' => hd j' (by omega)⟩

theorem pair_runs_outer_spec {N : Std.Usize} (row : Std.Array Std.U32 N) (tov : Slice (Std.Array Std.U32 N))
    (fromv : Slice (Std.Array Std.U16 N)) (runs1 : Std.Usize) (hr : runs1.val = tov.length)
    (hf : tov.length = fromv.length) (hN : 0 < N.val) :
    pair_runs_loop0 row tov fromv runs1 0#usize ⦃ r => r.length = tov.length ∧
      ∀ k < tov.length, ∀ j < N.val, ((r.val[k]!).val[j]!).val =
        (row.val[j]!).val ||| (((fromv.val[k]!).val[0]!).val / 256 % 256 * 256) ⦄ := by
  unfold pair_runs_loop0
  refine loop_run _ (fun x : Slice (Std.Array Std.U32 N) × Std.Usize => runs1.val - x.2.val)
    (fun x => x.2.val ≤ runs1.val ∧ x.1.length = tov.length ∧ ∀ k < x.2.val, ∀ j < N.val,
      ((x.1.val[k]!).val[j]!).val = (row.val[j]!).val ||| (((fromv.val[k]!).val[0]!).val / 256 % 256 * 256))
    (fun _ (r : Slice (Std.Array Std.U32 N)) => r.length = tov.length ∧
      ∀ k < tov.length, ∀ j < N.val, ((r.val[k]!).val[j]!).val =
        (row.val[j]!).val ||| (((fromv.val[k]!).val[0]!).val / 256 % 256 * 256))
    ?_ (tov, 0#usize) ⟨by simp, rfl, fun k hk => absurd hk (by simp)⟩
  rintro ⟨t, k⟩ ⟨hk, htl, hd⟩
  dsimp only at hk htl hd ⊢
  unfold pair_runs_loop0.body
  split
  · rename_i hlt
    have hkr : k.val < runs1.val := by scalar_tac
    have hkf : k.val < fromv.length := by omega
    step as ⟨a, ha⟩
    have ha0 : 0 < (fromv.val[k.val]!).val.length := by rw [(fromv.val[k.val]!).property]; exact hN
    step as ⟨e, he⟩
    simp only [lift, bind_ok]
    step as ⟨b, hb⟩
    step as ⟨i3, hi3, _⟩
    have hfirst : i3.val = ((fromv.val[k.val]!).val[0]!).val / 256 % 256 * 256 := by
      rw [first_byte1 e i3 b (by simp) hb hi3, he, ha, ← getElem!_pos _ k.val (by simpa using hkf),
        getElem!_pos _ 0 ha0]
    apply WP.spec_bind (pair_runs_inner_spec row k i3 t (by omega))
    rintro t' ⟨htl', hne', hset⟩
    step*
    simp only [Steps]
    refine ⟨⟨by scalar_tac, by omega, fun k' hk' j hj => ?_⟩, by scalar_tac, fun _ h => h⟩
    by_cases hkk : k' = k.val
    · subst hkk; rw [hset j hj, hfirst]
    · rw [hne' k' hkk]; exact hd k' (by scalar_tac) j hj
  · simp only [Steps, WP.spec_ok]
    have : k.val = runs1.val := by scalar_tac
    exact ⟨htl, fun k' hk' j hj => hd k' (by omega) j hj⟩

theorem pair_runs_spec (N : Std.Usize) (hN : 0 < N.val) (tov : Slice Std.U32) (fromv : Slice Std.U16)
    (row : Slice Std.U32) (hl : tov.length = fromv.length) (hd : N.val ∣ tov.length)
    (hrow : N.val ≤ row.length) :
    pair_runs N tov fromv row ⦃ r => PairRunsPost tov.length fromv.val row.val N.val r.val ⦄ := by
  unfold pair_runs
  simp only [core.slice.Slice.first_chunk, dif_pos (show N.val ≤ row.val.length from hrow), bind_ok,
    core.option.Option.expect, core.slice.Slice.as_chunks_mut, core.slice.Slice.as_chunks, dif_pos hN]
  simp only [ofOption, bind_ok, lift, Slice.len]
  have hct := chunksOf_length N hN tov.val
  have hcf := chunksOf_length N hN fromv.val
  have htl : tov.val.length = tov.length := rfl
  have hfl : fromv.val.length = fromv.length := rfl
  apply WP.spec_bind (pair_runs_outer_spec _ _ _ _ (by
    rw [core.cmp.impls.OrdUsize.min_val]; simp [Slice.length, hct, hcf, hl]) (by simp [Slice.length, hct, hcf, hl]) hN)
  rintro to2 ⟨hto2l, hto2⟩
  simp only [WP.spec_ok]
  obtain ⟨m, hm⟩ := hd
  have hdrop : List.drop (tov.val.length / N.val * N.val) tov.val = [] := by
    rw [htl, hm, Nat.mul_div_cancel_left _ (by omega), Nat.mul_comm]; simp [← htl, hm]
  have hlen2 : to2.val.length = tov.length / N.val := by
    have h := hto2l; simp only [Slice.length, Slice.from_val, hct] at h; exact h
  have hfl2 : (List.flatMap (fun x => x.val) to2.val).length = tov.length := by
    rw [List.length_flatMap]
    have : ∀ x ∈ to2.val, (x.val).length = N.val := fun x _ => x.property
    rw [List.map_congr_left this, List.map_const', List.sum_replicate, hlen2, hm, smul_eq_mul,
      Nat.mul_div_cancel_left _ (by omega), Nat.mul_comm]
  simp only [hdrop, Slice.from_val, List.append_nil]
  rw [dif_pos (by rw [hfl2]; scalar_tac)]
  refine ⟨by simp only [Slice.length, Slice.from_val]; exact hfl2, fun i hi => ?_⟩
  simp only [Slice.from_val]
  have hiN : i / N.val < to2.val.length := by
    rw [hlen2]; exact Nat.div_lt_div_of_lt_of_dvd ⟨m, hm⟩ hi
  have hi2 : i < to2.val.length * N.val := by
    rw [hlen2, hm, Nat.mul_div_cancel_left _ (by omega), Nat.mul_comm, ← hm]; exact hi
  rw [flatMap_arr_get hN to2.val i hi2]
  have hiN' : i / N.val < tov.length / N.val := by rw [← hlen2]; exact hiN
  rw [hto2 (i / N.val) (by simp only [Slice.length, Slice.from_val]; rw [hct]; exact hiN') (i % N.val)
    (Nat.mod_lt _ hN)]
  have hfc : i / N.val < (chunksOf N hN fromv.val).length := by
    rw [hcf]; show i / N.val < fromv.length / N.val; rw [← hl]; exact hiN'
  have e1 : ((Array.make N (List.take N.val row.val) (by simp; omega)).val[i % N.val]!) = row.val[i % N.val]! := by
    simp [Array.make, List.getElem!_eq_getElem?_getD, List.getElem?_take, Nat.mod_lt _ hN]
  have e2 : ((Slice.from (chunksOf N hN fromv.val) (by simp [hcf]; scalar_tac)).val[i / N.val]!).val[0]! =
      fromv.val[i / N.val * N.val]! := by
    simp only [Slice.from_val]
    rw [getElem!_pos (chunksOf N hN fromv.val) (i / N.val) hfc, chunksOf_getElem N hN fromv.val _ hfc]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hN]
  rw [e1, e2]

theorem long_inner_spec (row : Slice Std.U32) (run : Std.Usize) (hrun : run.val ≤ row.length) (first : Std.U32)
    (t : Slice Std.U32) (ht : t.length = run.val) :
    long_pair_runs_loop0_loop0 row run first t 0#usize ⦃ r => r.length = run.val ∧
      ∀ j < run.val, (r.val[j]!).val = (row.val[j]!).val ||| first.val ⦄ := by
  unfold long_pair_runs_loop0_loop0
  refine loop_run _ (fun x : Slice Std.U32 × Std.Usize => run.val - x.2.val)
    (fun x => x.2.val ≤ run.val ∧ x.1.length = run.val ∧
      ∀ j < x.2.val, (x.1.val[j]!).val = (row.val[j]!).val ||| first.val)
    (fun _ (r : Slice Std.U32) => r.length = run.val ∧
      ∀ j < run.val, (r.val[j]!).val = (row.val[j]!).val ||| first.val)
    ?_ (t, 0#usize) ⟨by simp, ht, fun j hj => absurd hj (by simp)⟩
  rintro ⟨t', j⟩ ⟨hj, htl, hd⟩
  dsimp only at hj htl hd ⊢
  unfold long_pair_runs_loop0_loop0.body
  split
  · rename_i hlt
    have hjr : j.val < run.val := by scalar_tac
    step as ⟨x, hx⟩
    simp only [lift, bind_ok]
    step as ⟨t2, ht2⟩
    step*
    simp only [Steps]
    refine ⟨⟨by scalar_tac, by rw [ht2]; simp [Slice.length, htl] at *, fun j' hj' => ?_⟩,
      by scalar_tac, fun _ h => h⟩
    rw [ht2, Slice.set_val_eq]
    by_cases hjj : j' = j.val
    · subst hjj
      rw [getElem!_pos _ _ (by simp [Slice.length] at htl ⊢; omega), List.getElem_set_self, UScalar.val_or, hx,
        getElem!_pos row.val j.val (by simp [Slice.length] at hrun ⊢; omega)]
    · rw [getElem!_set_ne' (Ne.symm hjj)]; exact hd j' (by scalar_tac)
  · simp only [Steps, WP.spec_ok]
    have : j.val = run.val := by scalar_tac
    exact ⟨htl, fun j' hj' => hd j' (by omega)⟩

theorem long_pair_runs_loop_spec (tov : Slice Std.U32) (fromv : Slice Std.U16) (row : Slice Std.U32)
    (run runs1 : Std.Usize) (hrun : run.val = row.length) (hrun0 : 0 < run.val)
    (hl : tov.length = fromv.length) (hr : runs1.val * run.val = tov.length) :
    long_pair_runs_loop0 tov fromv row run runs1 0#usize ⦃ r =>
      PairRunsPost tov.length fromv.val row.val run.val r.val ⦄ := by
  unfold long_pair_runs_loop0
  refine loop_run _ (fun x : Slice Std.U32 × Std.Usize => runs1.val - x.2.val)
    (fun x => x.2.val ≤ runs1.val ∧ x.1.length = tov.length ∧ ∀ i < x.2.val * run.val,
      (x.1.val[i]!).val = (row.val[i % run.val]!).val ||| ((fromv.val[i / run.val * run.val]!).val / 256 % 256 * 256))
    (fun _ (r : Slice Std.U32) => PairRunsPost tov.length fromv.val row.val run.val r.val)
    ?_ (tov, 0#usize) ⟨by simp, rfl, fun i hi => absurd hi (by simp)⟩
  rintro ⟨t, k⟩ ⟨hk, htl, hd⟩
  dsimp only at hk htl hd ⊢
  unfold long_pair_runs_loop0.body
  simp only [lift, bind_ok]
  split
  · rename_i hlt
    have hkr : k.val < runs1.val := by scalar_tac
    have hmul : (k.val + 1) * run.val ≤ tov.length := by
      rw [← hr]; exact Nat.mul_le_mul_right _ (by omega)
    have hkm : k.val * run.val + run.val ≤ tov.length := by rw [← Nat.succ_mul]; exact hmul
    step*
    have hto1 : to2.length = run.val := by
      rw [to2_post1, i5_post, i4_post, i_post, Nat.add_mul, Nat.one_mul]; omega
    have hkf : k.val * run.val < fromv.val.length := by
      have : fromv.val.length = fromv.length := rfl
      omega
    have hfirst : first.val = (fromv.val[k.val * run.val]!).val / 256 % 256 * 256 := by
      rw [first_byte1 i1 first i2 (by simp) i2_post first_post, i1_post, ← getElem!_pos fromv.val i.val
        (by rw [i_post]; exact hkf), i_post]
    apply WP.spec_bind (long_inner_spec row run (by omega) first to2 hto1)
    rintro toB ⟨htoBl, htoB⟩
    step*
    have htv : t.val.length = tov.length := htl
    refine ⟨⟨by scalar_tac, by rw [to2_post2, Slice.setSlice!_length]; exact htl, fun i' hi' => ?_⟩,
      by scalar_tac, fun _ h => h⟩
    rw [to2_post2, Slice.setSlice!_val]
    rw [k1_post] at hi'
    by_cases hlt' : i' < k.val * run.val
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ (by rw [i_post]; exact hlt')]; exact hd i' hlt'
    · have hi'' : i' < k.val * run.val + run.val := by rw [Nat.add_mul, Nat.one_mul] at hi'; exact hi'
      have h2l : toB.val.length = run.val := htoBl
      rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by rw [i_post]; omega, by rw [i_post, h2l]; omega,
        by omega⟩]
      rw [i_post, htoB (i' - k.val * run.val) (by omega), hfirst]
      have hdiv : i' / run.val = k.val := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
      have hmod : i' % run.val = i' - k.val * run.val := by
        rw [Nat.mod_eq_sub_mul_div, hdiv, Nat.mul_comm]
      rw [hdiv, hmod]
  · simp only [Steps, WP.spec_ok]
    have : k.val = runs1.val := by scalar_tac
    refine ⟨htl, fun i hi => hd i (by rw [this, hr]; exact hi)⟩

theorem long_pair_runs_spec (tov : Slice Std.U32) (fromv : Slice Std.U16) (row : Slice Std.U32)
    (hrow : 0 < row.length) (hl : tov.length = fromv.length) (hd : row.length ∣ tov.length) :
    long_pair_runs tov fromv row ⦃ r => PairRunsPost tov.length fromv.val row.val row.length r.val ⦄ := by
  unfold long_pair_runs
  have hrl : 0 < (Slice.len row).val := by rw [Slice.len_val]; exact hrow
  have hcd := Usize.checked_div_bv_spec (Slice.len tov) (Slice.len row)
  have hcd2 := Usize.checked_div_bv_spec (Slice.len fromv) (Slice.len row)
  split at hcd
  · rename_i z hz
    obtain ⟨_, hzv, _⟩ := hcd
    split at hcd2
    · rename_i z2 hz2
      obtain ⟨_, hzv2, _⟩ := hcd2
      simp only [lift, bind_ok, hz, hz2, core.option.Option.unwrap_or_some]
      have hm := core.cmp.impls.OrdUsize.min_val z z2
      have hzz : z.val = z2.val := by rw [hzv, hzv2, Slice.len_val, Slice.len_val, Slice.len_val, hl]
      obtain ⟨m, hm'⟩ := hd
      apply long_pair_runs_loop_spec tov fromv row _ _ (by rw [Slice.len_val]) hrl hl
      rw [hm, ← hzz, Nat.min_self, hzv, Slice.len_val, Slice.len_val, hm', Nat.mul_div_cancel_left _ hrow,
        Nat.mul_comm]
    · omega
  · omega

/-- Where the run of symbol `k` of weight `j + 1` lies in the table: its windows decode to it,
and the windows' bits after its code are the place in the run. -/
theorem pair_region (full : List Nat) (B : Nat) (hc : Complete full B) (j k r : Nat) (hj : j < B)
    (hk : k < (grp full j).length) (hr : r < 2 ^ j * 2 ^ (11 - B)) :
    below full j * 2 ^ (11 - B) + k * (2 ^ j * 2 ^ (11 - B)) + r < 2048 ∧
      decodeWindow full B ((below full j * 2 ^ (11 - B) + k * (2 ^ j * 2 ^ (11 - B)) + r) / 2 ^ (11 - B)) =
        some ((grp full j)[k], B - j) ∧
      (below full j * 2 ^ (11 - B) + k * (2 ^ j * 2 ^ (11 - B)) + r) * 2 ^ (B - j) % 2048 =
        r * 2 ^ (B - j) % 2048 := by
  obtain ⟨hB1, hB, hle, htot⟩ := hc
  set K := 2 ^ (11 - B) with hK
  have hKp : 0 < K := Nat.two_pow_pos _
  have hjp : 0 < 2 ^ j := Nat.two_pow_pos _
  have htop := below_top full B hle htot
  have hnext : below full j + (k + 1) * 2 ^ j ≤ 2 ^ B := by
    have h1 := below_succ full j
    have h2 := below_mono full (j + 1) B (by omega)
    have h3 : (k + 1) * 2 ^ j ≤ (grp full j).length * 2 ^ j := Nat.mul_le_mul_right _ (by omega)
    omega
  have h2048 : 2 ^ B * K = 2048 := by rw [hK, ← Nat.pow_add, show B + (11 - B) = 11 by omega]
  have hrK : r / K < 2 ^ j := by rw [Nat.div_lt_iff_lt_mul hKp]; exact hr
  have hx : below full j * K + k * (2 ^ j * K) + r = (below full j + k * 2 ^ j) * K + r := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hx]
    have : (below full j + k * 2 ^ j) * K + r < (below full j + (k + 1) * 2 ^ j) * K := by
      have : r < 2 ^ j * K := hr
      nlinarith
    calc _ < (below full j + (k + 1) * 2 ^ j) * K := this
      _ ≤ 2 ^ B * K := Nat.mul_le_mul_right _ hnext
      _ = 2048 := h2048
  · rw [hx, Nat.add_comm _ r, Nat.add_mul_div_right _ _ hKp]
    exact decodeWindow_at full B j k _ hj hk hle htot (Nat.le_add_left _ _)
      (by rw [Nat.add_mul, Nat.one_mul]; have := hrK; omega)
  · obtain ⟨m, hm⟩ := below_aligned full B j (by omega) hle htot
    have hp : 2 ^ j * K * 2 ^ (B - j) = 2048 := by
      rw [hK, ← Nat.pow_add, ← Nat.pow_add, show j + (11 - B) + (B - j) = 11 by omega]
    rw [hm, show (2 ^ j * m * K + k * (2 ^ j * K) + r) * 2 ^ (B - j) =
      r * 2 ^ (B - j) + (m + k) * (2 ^ j * K * 2 ^ (B - j)) by ring, hp, Nat.add_mul_mod_self_right]

theorem pairEntry_region (full : List Nat) (B : Nat) (hc : Complete full B) (j k r : Nat) (hj : j < B)
    (hk : k < (grp full j).length) (hr : r < 2 ^ j * 2 ^ (11 - B)) :
    pairEntry full B (below full j * 2 ^ (11 - B) + k * (2 ^ j * 2 ^ (11 - B)) + r) =
      rowEntry full B (B - j) r + 256 * (grp full j)[k] := by
  obtain ⟨-, hd, hm⟩ := pair_region full B hc j k r hj hk hr
  unfold pairEntry rowEntry
  rw [hd]
  simp only
  rw [hm]
  split
  · split <;> ring
  · ring

theorem rowEntry_split (full : List Nat) (B n j : Nat) (hn : n ≤ 11) :
    ∃ lo hi, rowEntry full B n j = lo + 65536 * hi ∧ lo < 256 := by
  unfold rowEntry
  split
  · split
    · rename_i s2 n2 _ h
      exact ⟨n + n2, s2 + 2 * 2 ^ 14, by ring, by omega⟩
    · exact ⟨n, 2 ^ 14, by ring, by omega⟩
  · exact ⟨n, 2 ^ 14, by ring, by omega⟩

/-- An entry the paired table gets in the run of symbol `k` of weight `j + 1`: the row's entry
with the run's first symbol, byte 1 of the tree table's entry at the run's start, set in byte 1. -/
theorem region_entry (full : List Nat) (B : Nat) (hc : Complete full B) (entries : Std.Array Std.U16 2048#usize)
    (he : entries.val.map UScalar.val = treeTable full B) (j k rr : Nat) (hj : j < B)
    (hk : k < (grp full j).length) (hrr : rr < 2 ^ j * 2 ^ (11 - B)) :
    rowEntry full B (B - j) rr |||
        ((entries.val[below full j * 2 ^ (11 - B) + k * (2 ^ j * 2 ^ (11 - B))]!).val / 256 % 256 * 256) =
      pairEntry full B (below full j * 2 ^ (11 - B) + k * (2 ^ j * 2 ^ (11 - B)) + rr) := by
  have hB := hc.2.1
  have hpos : 0 < 2 ^ j * 2 ^ (11 - B) := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  obtain ⟨hx, hd0, -⟩ := pair_region full B hc j k 0 hj hk hpos
  simp only [Nat.add_zero] at hx hd0
  obtain ⟨s, n, hdw, -, hnB, hs, hent⟩ := tree_entry full B hc entries he _ hx
  rw [hd0] at hdw
  injection hdw with h; injection h with hs' hn'
  rw [hent, show (n + 256 * s) / 256 % 256 = s by omega]
  obtain ⟨lo, hi, hrow, hlo⟩ := rowEntry_split full B (B - j) rr (by omega)
  rw [pairEntry_region full B hc j k rr hj hk hrr, hrow, lor_byte1 lo hi s hlo hs]
  subst hs'
  ring

theorem lengths_get (full : List Nat) (B : Nat) (lengths : Std.Array Std.U16 12#usize)
    (hlen : ∀ c < 12, (lengths.val[c]?).map (·.val) = some (lengthsOf full B c)) (c : Nat) (hc : c < 12) :
    (lengths.val[c]!).val = lengthsOf full B c := by
  have h := hlen c hc
  have hl : lengths.val.length = 12 := by simp
  rw [List.getElem?_eq_getElem (by omega)] at h
  simp only [Option.map_some, Option.some.injEq] at h
  rw [getElem!_pos _ _ (by omega), h]

theorem slice_get! {α : Type _} [Inhabited α] (l : List α) (a b i : Nat) (h : a + i < b) (hb : b ≤ l.length) :
    (List.slice a b l)[i]! = l[a + i]! := by
  simp only [List.slice, List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  rw [if_pos (by omega)]

theorem build_pairs_loop_spec (full : List Nat) (B : Nat) (hc : Complete full B)
    (entries : Std.Array Std.U16 2048#usize) (he : entries.val.map UScalar.val = treeTable full B)
    (lengths : Std.Array Std.U16 12#usize)
    (hlen : ∀ c < 12, (lengths.val[c]?).map (·.val) = some (lengthsOf full B c))
    (pairs : Std.Array Std.U32 2048#usize) (row : Std.Array Std.U32 1024#usize) (at0 : Std.Usize)
    (n : Std.U32) (hn : n.val ≤ 11) (hat : at0.val = below full (B - n.val) * 2 ^ (11 - B))
    (hp : ∀ x < at0.val, (pairs.val[x]!).val = pairEntry full B x) :
    Huffman.build_pairs_loop entries lengths pairs row at0 n ⦃ r =>
      r.2.val = 2048 ∧ ∀ x < 2048, (r.1.val[x]!).val = pairEntry full B x ⦄ := by
  obtain ⟨hB1, hB, hle, htot⟩ := hc
  have hc' : Complete full B := ⟨hB1, hB, hle, htot⟩
  have htop := below_top full B hle htot
  have hK : 2 ^ B * 2 ^ (11 - B) = 2048 := by rw [← Nat.pow_add, show B + (11 - B) = 11 by omega]
  unfold Huffman.build_pairs_loop
  let T := Std.Array Std.U32 2048#usize × Std.Array Std.U32 1024#usize × Std.Usize × Std.U32
  refine loop_run _ (fun x : T => x.2.2.2.val)
    (fun x => x.2.2.2.val ≤ 11 ∧ x.2.2.1.val = below full (B - x.2.2.2.val) * 2 ^ (11 - B) ∧
      ∀ y < x.2.2.1.val, (x.1.val[y]!).val = pairEntry full B y)
    (fun _ (r : Std.Array Std.U32 2048#usize × Std.Usize) =>
      r.2.val = 2048 ∧ ∀ x < 2048, (r.1.val[x]!).val = pairEntry full B x)
    ?_ (pairs, row, at0, n) ⟨hn, hat, hp⟩
  rintro ⟨ps, rw0, at1, m⟩ ⟨hm, hat1, hps⟩
  dsimp only at hm hat1 hps ⊢
  unfold Huffman.build_pairs_loop.body
  split
  · rename_i hm1
    have hm1' : 1 ≤ m.val := by scalar_tac
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    simp only [lift, bind_ok]
    have hcount : (core.convert.num.FromUsizeU16.from i1).val = lengthsOf full B m.val := by
      rw [fromUsizeU16_val, hi1, ← getElem!_pos lengths.val i.val (by simp; scalar_tac),
        lengths_get full B lengths hlen i.val (by scalar_tac)]
      congr 1; scalar_tac
    split
    · rename_i hne
      have hne' : core.convert.num.FromUsizeU16.from i1 ≠ 0#usize := by simpa [bne] using hne
      have hcnz : lengthsOf full B m.val ≠ 0 := by
        intro h0; apply hne'; rw [← hcount] at h0; scalar_tac
      have hmB : m.val ≤ B := by
        by_contra h; apply hcnz; unfold lengthsOf; rw [if_neg (by omega)]
      obtain ⟨j, hjdef⟩ : ∃ j, j = B - m.val := ⟨_, rfl⟩
      have hjB : j < B := by omega
      have hcnt : lengthsOf full B m.val = (grp full j).length := by
        unfold lengthsOf grp; rw [if_pos ⟨by omega, hmB⟩, show B + 1 - m.val = j + 1 by omega]
      step with pairs_const_spec as ⟨i2, hi2⟩
      have hnb : m.val < System.Platform.numBits := by rcases System.Platform.numBits_eq with h | h <;> omega
      step as ⟨run, hrun, _⟩
      have hrun' : run.val = 2 ^ j * 2 ^ (11 - B) := by
        rw [hrun, hi2, Nat.shiftRight_eq_div_pow, ← Nat.pow_add, show (2048 : Nat) = 2 ^ (j + (11 - B)) * 2 ^ m.val by
          rw [← Nat.pow_add, show j + (11 - B) + m.val = 11 by omega], Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
      rw [u8_try_from_u32, if_pos (by omega)]
      simp only [core.result.Result.expect, bind_ok]
      have hfb : (UScalar.cast .U8 m).val = m.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
      step with pair_row_spec full B hc' entries he m hm1' hm _ hfb rw0 as ⟨row2, hrow2⟩
      have hrun2 : run.val = 2 ^ (11 - m.val) := by
        rw [hrun', ← Nat.pow_add]; congr 1; omega
      have hcv : (core.convert.num.FromUsizeU16.from i1).val = (grp full j).length := by rw [hcount, hcnt]
      have hBm : B - m.val = j := by omega
      have hend : at1.val + (grp full j).length * run.val = below full (j + 1) * 2 ^ (11 - B) := by
        rw [hat1, hBm, below_succ, hrun']; ring
      have hend2 : below full (j + 1) * 2 ^ (11 - B) ≤ 2048 := by
        rw [← hK, ← htop]; exact Nat.mul_le_mul_right _ (below_mono full _ _ (by omega))
      step as ⟨i3, hi3⟩
      step as ⟨e, hev⟩
      have hev' : e.val = below full (j + 1) * 2 ^ (11 - B) := by rw [hev, hi3, hcv, hend]
      have hate : at1.val ≤ e.val := by rw [hev, hi3]; omega
      have he2048 : e.val ≤ 2048 := by omega
      step as ⟨x, hx1, hx2, hx3⟩
      obtain ⟨dst, back⟩ := x
      dsimp only at hx1 hx2 hx3 ⊢
      step as ⟨fr, hfr1, hfr2⟩
      have hent0 : 0 < (grp full j).length := by rw [← hcnt]; omega
      have hpos : 0 < 2 ^ j * 2 ^ (11 - B) := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
      have hat1' : at1.val = below full j * 2 ^ (11 - B) := by rw [hat1, hBm]
      have hel : entries.val.length = 2048 := by simp
      have hfrget : ∀ i, at1.val + i < e.val → fr.val[i]! = entries.val[at1.val + i]! := by
        intro i hi
        rw [hfr1, Array.val_to_slice]; exact slice_get! _ _ _ _ hi (by omega)
      have hpl : ps.val.length = 2048 := by simp
      have hate' : at1.val < e.val := by
        rw [hev, hi3, hcv]
        have := Nat.mul_pos hent0 (show 0 < run.val by rw [hrun2]; exact Nat.two_pow_pos _)
        omega
      have hfr0 : 0 < fr.length := by omega
      step as ⟨i4, hi4⟩
      step as ⟨lv, hlv⟩
      have hlvv : lv.val = m.val := by
        obtain ⟨hx0, hd0, -⟩ := pair_region full B hc' j 0 0 hjB hent0 hpos
        simp only [Nat.zero_mul, Nat.add_zero] at hx0 hd0
        obtain ⟨s0, n0, hdw, -, -, hs0, hent⟩ := tree_entry full B hc' entries he _ hx0
        rw [hd0] at hdw
        injection hdw with h; injection h with _ hn0
        have hi4v : i4.val = n0 + 256 * s0 := by
          rw [hi4, ← getElem!_pos fr.val 0 (by simp [Slice.length] at hfr2 ⊢; omega), hfrget 0 (by omega),
            Nat.add_zero, hat1']
          exact hent
        rw [u16_byte0' i4 lv (by simp) hlv, hi4v]; omega
      have hlveq : lv = UScalar.cast .U8 m := UScalar.eq_of_val_eq (by rw [hlvv, hfb])
      simp only [massert, hlveq, if_true, bind_ok]
      have hdl : dst.length = (grp full j).length * run.val := by rw [hx2, hev, hi3, hcv]; omega
      have hfl : dst.length = fr.length := by rw [hx2, hfr2]
      have hpost : ∀ (rowv : List Std.U32) (r : Slice Std.U32),
          (∀ rr < run.val, (rowv[rr]!).val = rowEntry full B m.val rr) →
          PairRunsPost dst.length fr.val rowv run.val r.val →
          ∀ y < e.val, ((back r).val[y]!).val = pairEntry full B y := by
        intro rowv r hrow hr y hy
        obtain ⟨hrl, hrv⟩ := hr
        rw [hx3]
        by_cases hya : y < at1.val
        · rw [List.getElem!_setSlice!_prefix _ _ _ _ hya]; exact hps y hya
        · have hrl' : r.val.length = dst.length := hrl
          rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by rw [hrl', hx2]; omega, by omega⟩]
          have hi : y - at1.val < dst.length := by rw [hx2]; omega
          rw [hrv _ hi]
          have hrun0 : 0 < run.val := by omega
          set i := y - at1.val with hidef
          have hk : i / run.val < (grp full j).length := by
            rw [Nat.div_lt_iff_lt_mul hrun0, ← hdl]; exact hi
          have hrr : i % run.val < run.val := Nat.mod_lt _ hrun0
          have hdm : i / run.val * run.val + i % run.val = i := Nat.div_add_mod' i run.val
          have hie : at1.val + i / run.val * run.val < e.val := by
            have h1 : i / run.val * run.val ≤ i := Nat.div_mul_le_self _ _
            have h2 : at1.val + i < e.val := by omega
            omega
          rw [hrow _ hrr, hfrget _ hie, hat1', hrun', show m.val = B - j by omega]
          rw [hrun'] at hk hrr hdm
          rw [region_entry full B hc' entries he j _ _ hjB hk hrr]
          congr 1
          have := hat1'
          omega
      refine WP.spec_bind (Pₘ := fun a3 : Std.Array Std.U32 2048#usize =>
        ∀ y < e.val, (a3.val[y]!).val = pairEntry full B y) ?_ ?_
      · have hr1024 : run.val ≤ 1024 := by
          rw [hrun2]; exact le_trans (Nat.pow_le_pow_right (by norm_num) (show 11 - m.val ≤ 10 by omega)) (by norm_num)
        have hrowl : row2.to_slice.length = 1024 := by simp [Slice.length]
        split
        all_goals first
          | (rename_i hr1
             apply WP.spec_bind (pair_runs_spec _ (by decide) dst fr row2.to_slice hfl
               (by rw [hdl]; exact Dvd.intro_left _ (by rw [hr1]; rfl)) (by rw [hrowl]; decide))
             intro r hr
             simp only [WP.spec_ok]
             apply hpost row2.val r (fun rr hrr => hrow2 rr (by rw [← hrun2]; exact hrr))
             have : run.val = _ := hr1
             simpa [this] using hr)
          | (step as ⟨sr, hsr1, hsr2⟩
             have hsrl : sr.length = run.val := by rw [hsr2]
             apply WP.spec_bind (long_pair_runs_spec dst fr sr (by omega) hfl
               (by rw [hsrl, hdl]; exact Dvd.intro_left _ rfl))
             intro r hr
             simp only [WP.spec_ok]
             apply hpost sr.val r (fun rr hrr => by
               rw [hsr1]; simp [List.slice, List.getElem!_eq_getElem?_getD, List.getElem?_take, hrr]
               rw [← List.getElem!_eq_getElem?_getD]; exact hrow2 rr (by rw [← hrun2]; exact hrr))
             rw [← hsrl]; exact hr)
      · intro a3 ha3
        step*
        refine ⟨⟨by scalar_tac, by rw [n1_post, show B - (m.val - 1) = j + 1 by omega]; exact hev', ha3⟩,
          by scalar_tac, fun _ h => h⟩
    · rename_i heq
      have hc0 : lengthsOf full B m.val = 0 := by
        rw [← hcount, fromUsizeU16_val]; simpa [bne] using heq
      step*
      refine ⟨⟨by scalar_tac, ?_, fun y hy => hps y (by omega)⟩, by scalar_tac, fun _ h => h⟩
      rw [hat1, n1_post]
      by_cases hmB : m.val ≤ B
      · have hg : (grp full (B - m.val)).length = 0 := by
          unfold lengthsOf at hc0; rw [if_pos ⟨by omega, hmB⟩] at hc0
          rw [show B + 1 - m.val = B - m.val + 1 by omega] at hc0; exact hc0
        rw [show B - (m.val - 1) = B - m.val + 1 by omega, below_succ, hg]; simp
      · rw [show B - m.val = 0 by omega, show B - (m.val - 1) = 0 by omega]
  · rename_i hm0
    simp only [Steps, WP.spec_ok]
    have : m.val = 0 := by scalar_tac
    rw [this, Nat.sub_zero, htop, hK] at hat1
    exact ⟨hat1, fun x hx => hps x (by omega)⟩

/-- The paired table: every 11-bit window's entry is `pairEntry`. -/
def PairTable (p : Std.Array Std.U32 2048#usize) (full : List Nat) (B : Nat) : Prop :=
  ∀ x < 2048, (p.val[x]!).val = pairEntry full B x

/-- `build_pairs` fills the paired table from the tree's table and code-length counts. -/
theorem build_pairs_spec (self : Huffman) (full : List Nat) (B : Nat) (ht : Table self full B)
    (hlen : ∀ c < 12, (self.lengths.val[c]?).map (·.val) = some (lengthsOf full B c)) :
    Huffman.build_pairs self ⦃ h => ∃ p, h = { self with pairs := some p } ∧ PairTable p full B ⦄ := by
  obtain ⟨-, hc, he⟩ := ht
  unfold Huffman.build_pairs
  simp only [core.option.Option.take]
  have hB := hc.2.1
  have hloop : ∀ pairs : Std.Array Std.U32 2048#usize,
      Huffman.build_pairs_loop self.entries self.lengths pairs (Array.repeat 1024#usize 0#u32) 0#usize
        HUFFMAN_BITS ⦃ r => r.2.val = 2048 ∧ ∀ x < 2048, (r.1.val[x]!).val = pairEntry full B x ⦄ := by
    intro pairs
    apply build_pairs_loop_spec full B hc self.entries he self.lengths hlen pairs _ 0#usize HUFFMAN_BITS
    · rw [huffman_bits_11]
    · rw [huffman_bits_11, (show B - 11 = 0 by omega), below_zero]; simp
    · intro x hx; simp at hx
  rcases hpp : self.pairs with _ | q
  all_goals
    step with hloop as ⟨p, a, ha, hp⟩
    step with pairs_const_spec as ⟨i, hi⟩
    have : a = i := UScalar.eq_of_val_eq (by rw [ha, hi])
    simp only [massert, this, if_true, bind_ok]
    rw [WP.spec_ok]
    exact ⟨p, rfl, hp⟩

/-- RFC 8878 section 4.2.2 leaves the decoding table to the decoder; `pair` turns on the paired
table for a stream of `size` literals from `compressed` bytes when the literals are at least
4096 and the bytes at most 13/16 of them, and keeps the tree's table. -/
theorem pair_spec (self : Huffman) (full : List Nat) (B : Nat) (ht : Table self full B)
    (hlen : ∀ c < 12, (self.lengths.val[c]?).map (·.val) = some (lengthsOf full B c))
    (hinv : self.paired = true → ∃ p, self.pairs = some p ∧ PairTable p full B)
    (size compressed : Std.Usize) (h16 : 16 * compressed.val ≤ Usize.max) (h13 : 13 * size.val ≤ Usize.max) :
    Huffman.pair self size compressed ⦃ r =>
      r.1 = (decide (4096 ≤ size.val) && decide (16 * compressed.val ≤ 13 * size.val)) ∧
      r.2.entries = self.entries ∧ r.2.longest = self.longest ∧ r.2.lengths = self.lengths ∧
      (r.1 = true → r.2.paired = true) ∧
      (r.2.paired = true → ∃ p, r.2.pairs = some p ∧ PairTable p full B) ⦄ := by
  unfold Huffman.pair
  have hl : PAIRED_LEAST.val = 4096 := by unfold PAIRED_LEAST; rfl
  have hs : PAIRED_SIXTEENTHS.val = 13 := by unfold PAIRED_SIXTEENTHS; rfl
  split
  · rename_i hlt
    have : size.val < 4096 := by scalar_tac
    rw [WP.spec_ok]
    refine ⟨by simp; try omega, rfl, rfl, rfl, fun h => by simp at h; try omega, hinv⟩
  · rename_i hge
    have hge' : 4096 ≤ size.val := by scalar_tac
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    split
    · rename_i hgt
      rw [WP.spec_ok]
      refine ⟨by simp; try scalar_tac, rfl, rfl, rfl, fun h => by simp at h; try scalar_tac, hinv⟩
    · rename_i hle
      have hle' : 16 * compressed.val ≤ 13 * size.val := by scalar_tac
      split
      · rename_i hp
        rw [WP.spec_ok]
        exact ⟨by simp; try omega, rfl, rfl, rfl, fun _ => hp, hinv⟩
      · rename_i hp
        apply WP.spec_bind (build_pairs_spec self full B ht hlen)
        rintro h ⟨p, rfl, hpt⟩
        rw [WP.spec_ok]
        exact ⟨by simp; try omega, rfl, rfl, rfl, fun _ => rfl, fun _ => ⟨p, rfl, hpt⟩⟩

end zstd_decoder
