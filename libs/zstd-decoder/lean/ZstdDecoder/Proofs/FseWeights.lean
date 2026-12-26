/-
`fse_weights` and `Huffman::read` (src/lib.rs) against RFC 8878 section 4.2.1.2: a header byte
below 128 sends the Huffman weights FSE-compressed, a table description of Accuracy_Log at most 6
followed by a backward bit stream two interleaved states decode, the last weight left to `of`.
-/
module
public import ZstdDecoder.Proofs.FseCounts
public import ZstdDecoder.Proofs.FseStates
public import ZstdDecoder.Proofs.Read
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
open zstd_decoder.spec

namespace zstd_decoder

theorem u32_bytes (x : Std.U32) :
    (core.num.U32.to_le_bytes x).val.map UScalar.val =
      [x.val % 256, x.val / 256 % 256, x.val / 65536 % 256, x.val / 16777216 % 256] := by
  have h : (core.num.U32.to_le_bytes x).val = x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8) := by
    have := core.num.U32.to_le_bytes.step_spec x
    simpa [lift, WP.spec_ok] using this
  rw [h]
  rw [BitVec.toLEBytes, if_pos (by omega), BitVec.toLEBytes, if_pos (by omega), BitVec.toLEBytes,
    if_pos (by omega), BitVec.toLEBytes, if_pos (by omega), BitVec.toLEBytes, if_neg (by omega)]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  have := x.bv.isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    show BitVec.toNat _ = _
    simp [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
    try omega

theorem getD_append_one' (a : List Nat) (c : Nat) (i : Nat) :
    (a ++ [c]).getD i 0 = if i = a.length then c else a.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD]
  rcases Nat.lt_trichotomy i a.length with h | h | h
  · rw [if_neg (by omega), List.getElem?_append_left h]
  · subst h; simp
  · rw [if_neg (by omega), List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-- A table cell's bytes: Number_of_Bits, then the symbol, then the Baseline above. -/
theorem entry_parts (e : Std.U32) (b s base : Nat) (h : e.val = b + 256 * s + 65536 * base)
    (hb : b < 256) (hs : s < 256) :
    ((core.num.U32.to_le_bytes e).val[0]!).val = b ∧ ((core.num.U32.to_le_bytes e).val[1]!).val = s ∧
      e.val / 65536 = base := by
  have hu := u32_bytes e
  have hl : (core.num.U32.to_le_bytes e).val.length = 4 := by
    have := congrArg List.length hu; simpa using this
  have h0 := congrArg (·[0]?) hu
  have h1 := congrArg (·[1]?) hu
  simp only [List.getElem?_map, List.getElem?_eq_getElem (show 0 < (core.num.U32.to_le_bytes e).val.length by omega),
    List.getElem?_eq_getElem (show 1 < (core.num.U32.to_le_bytes e).val.length by omega), Option.map_some,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h0 h1
  rw [getElem!_pos _ 0 (by omega), getElem!_pos _ 1 (by omega), h0, h1, h]
  omega

/-- Where the decode of an FSE-compressed tree description stands after `cnt` states, against
`weightsLoop`: while at most 255 weights are out, the weights so far, and the states `a` (next)
and `b` at places `cnt % 2` and `cnt % 2 + 1` with `p` bits left; past that, a refusal. -/
def Track (log : Nat) (counts : List Int) (stream : List Nat) (target : Option (List Nat))
    (cnt : Nat) (st : List Std.U32) (p : Nat) (w : List Std.U8) : Prop :=
  (cnt ≤ 255 → ∃ acc : List Nat, acc.length = cnt ∧ (∀ i < cnt, (w[i]!).val = acc.getD i 0) ∧
      target = weightsLoop log counts stream (255 - cnt) p (st[cnt % 2]!).val
        (st[(cnt + 1) % 2]!).val acc) ∧
  (255 ≤ cnt → target = none)

/-- The decode after its last state: the weights, the state holding the last weight, and the
whole list `weightsLoop` gives. -/
def Ended (log : Nat) (counts : List Int) (target : Option (List Nat)) (cnt : Nat)
    (st : List Std.U32) (w : List Std.U8) : Prop :=
  (cnt ≤ 255 → ∃ acc : List Nat, acc.length = cnt ∧ (∀ i < cnt, (w[i]!).val = acc.getD i 0) ∧
      (st[cnt % 2]!).val < 2 ^ log ∧
      target = some (acc ++ [stateSym log counts (st[cnt % 2]!).val])) ∧
  (255 < cnt → target = none)

theorem track_step (log : Nat) (counts : List Int) (stream : List Nat) (target : Option (List Nat))
    (cnt p : Nat) (st st' : List Std.U32) (w w' : List Std.U8)
    (hnb : stateBits log counts (st[cnt % 2]!).val ≤ p)
    (hs1 : (st'[cnt % 2]!).val = stateBase log counts (st[cnt % 2]!).val +
      bitsBelow stream p (stateBits log counts (st[cnt % 2]!).val))
    (hs2 : st'[(cnt + 1) % 2]! = st[(cnt + 1) % 2]!)
    (hw1 : ∀ i, i ≠ cnt % 256 → w'[i]! = w[i]!)
    (hw2 : (w'[cnt % 256]!).val = stateSym log counts (st[cnt % 2]!).val)
    (h : Track log counts stream target cnt st p w) :
    Track log counts stream target (cnt + 1) st' (p - stateBits log counts (st[cnt % 2]!).val) w' := by
  obtain ⟨h1, h2⟩ := h
  have hpar : (cnt + 1 + 1) % 2 = cnt % 2 := by omega
  by_cases hc : cnt ≤ 254
  · obtain ⟨acc, hl, hw, ht⟩ := h1 (by omega)
    have ht' : target = weightsLoop log counts stream (255 - (cnt + 1))
        (p - stateBits log counts (st[cnt % 2]!).val) (st'[(cnt + 1) % 2]!).val
        (st'[(cnt + 1 + 1) % 2]!).val (acc ++ [stateSym log counts (st[cnt % 2]!).val]) := by
      rw [ht, show 255 - cnt = (255 - (cnt + 1)) + 1 by omega, weightsLoop,
        if_neg (by omega), hpar, hs1, hs2]
    refine ⟨fun _ => ⟨acc ++ [stateSym log counts (st[cnt % 2]!).val], by simp [hl], ?_, ht'⟩,
      fun h => ?_⟩
    · intro i hi
      rw [getD_append_one']
      by_cases hic : i = cnt
      · subst hic; rw [if_pos hl.symm, ← hw2, Nat.mod_eq_of_lt (by omega)]
      · rw [if_neg (by omega), hw1 i (by rw [Nat.mod_eq_of_lt (by omega)]; exact hic)]
        exact hw i (by omega)
    · rw [ht', show 255 - (cnt + 1) = 0 by omega]; rfl
  · by_cases hc5 : cnt = 255
    · subst hc5
      have ht : target = none := h2 (le_refl _)
      exact ⟨fun h => by omega, fun _ => ht⟩
    · exact ⟨fun h => by omega, fun _ => h2 (by omega)⟩

theorem track_past (log : Nat) (counts : List Int) (stream : List Nat) (target : Option (List Nat))
    (cnt p : Nat) (st st' : List Std.U32) (w w' : List Std.U8)
    (hnb : p < stateBits log counts (st[cnt % 2]!).val)
    (hs2 : st'[(cnt + 1) % 2]! = st[(cnt + 1) % 2]!) (hb : (st[(cnt + 1) % 2]!).val < 2 ^ log)
    (hw1 : ∀ i, i ≠ cnt % 256 → w'[i]! = w[i]!)
    (hw2 : (w'[cnt % 256]!).val = stateSym log counts (st[cnt % 2]!).val)
    (h : Track log counts stream target cnt st p w) :
    Ended log counts target (cnt + 1) st' w' := by
  obtain ⟨h1, h2⟩ := h
  by_cases hc : cnt ≤ 254
  · obtain ⟨acc, hl, hw, ht⟩ := h1 (by omega)
    refine ⟨fun _ => ⟨acc ++ [stateSym log counts (st[cnt % 2]!).val], by simp [hl], ?_, ?_, ?_⟩,
      fun h => by omega⟩
    · intro i hi
      rw [getD_append_one']
      by_cases hic : i = cnt
      · subst hic; rw [if_pos hl.symm, ← hw2, Nat.mod_eq_of_lt (by omega)]
      · rw [if_neg (by omega), hw1 i (by rw [Nat.mod_eq_of_lt (by omega)]; exact hic)]
        exact hw i (by omega)
    · rw [hs2]; exact hb
    · rw [ht, show 255 - cnt = (255 - (cnt + 1)) + 1 by omega, weightsLoop, if_pos hnb, hs2]
      simp
  · by_cases hc5 : cnt = 255
    · subst hc5
      exact ⟨fun h => by omega, fun _ => h2 (le_refl _)⟩
    · exact ⟨fun h => by omega, fun _ => h2 (by omega)⟩

/-- Each cell of a table that fills 2^log cells: a symbol below 256, at most log bits, and a
Baseline whose next states stay inside the table. -/
theorem cell_bounds (log : Nat) (h4 : 4 ≤ log) (counts : List Int) (hf : Fills log counts)
    (hv : ∀ c ∈ counts, -1 ≤ c) (hc : counts.length ≤ 256) (i : Nat) (hi : i < 2 ^ log) :
    stateSym log counts i < 256 ∧ stateBits log counts i ≤ log ∧
      stateBase log counts i + 2 ^ stateBits log counts i ≤ 2 ^ log := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := cell_facts log h4 counts hf hv i hi
  have hn1 : 1 ≤ stateNext log counts i := by unfold stateNext; omega
  have hn2 : stateNext log counts i < 2 ^ (log + 1) := by unfold stateNext; rw [Nat.pow_succ]; omega
  obtain ⟨hk, -, hhi⟩ := state_range log _ hn1 hn2
  exact ⟨by omega, by unfold stateBits; omega, by unfold stateBase stateBits; exact hhi⟩

/-- The table `states` builds, as the decode of the weights reads it. -/
def CellsOk (log : Nat) (counts : List Int) (table : Std.Array Std.U32 64#usize) : Prop :=
  2 ^ log ≤ 64 ∧ ∀ i < 2 ^ log, (table.val[i]!).val = stateEntry log counts i ∧
    stateSym log counts i < 256 ∧ stateBits log counts i ≤ log ∧
    stateBase log counts i + 2 ^ stateBits log counts i ≤ 2 ^ log

theorem bitsBelow_lt (l : List Nat) (p n : Nat) : bitsBelow l p n < 2 ^ n := by
  unfold bitsBelow; exact Nat.mod_lt _ (Nat.two_pow_pos n)

theorem weight_peek_loop_spec (log : Nat) (hlog : log ≤ 6) (counts : List Int) (stream : List Nat)
    (target : Option (List Nat)) (table : Std.Array Std.U32 64#usize) (htab : CellsOk log counts table)
    (F S8 : Nat) (hFs : le stream = F / 2 ^ S8) (Lu : Std.Usize) (hP64 : 64 ≤ S8 + Lu.val)
    (st : Std.Array Std.U32 2#usize) (pk : Peek) (w : Std.Array Std.U8 256#usize) (cnt k : Std.Usize)
    (hk : k.val ≤ 8) (hpar : cnt.val % 2 = k.val % 2) (hpk : PeekAt F (S8 + Lu.val) pk)
    (ht : pk.taken.val ≤ Lu.val) (ht6 : pk.taken.val ≤ 6 * k.val)
    (hst : ∀ j < 2, (st.val[j]!).val < 2 ^ log) (hcm : cnt.val + 8 ≤ 1000)
    (htr : Track log counts stream target cnt.val st.val (Lu.val - pk.taken.val) w.val) :
    weight_peek_loop table st pk (some Lu) w cnt k ⦃ r =>
      (r.1 = true → Ended log counts target r.2.2.2.2.val r.2.1.val r.2.2.2.1.val ∧
        r.2.2.2.2.val ≤ cnt.val + (8 - k.val)) ∧
      (r.1 = false → r.2.2.2.2.val = cnt.val + (8 - k.val) ∧ PeekAt F (S8 + Lu.val) r.2.2.1 ∧
        r.2.2.1.taken.val ≤ Lu.val ∧ (∀ j < 2, (r.2.1.val[j]!).val < 2 ^ log) ∧
        Track log counts stream target r.2.2.2.2.val r.2.1.val (Lu.val - r.2.2.1.taken.val)
          r.2.2.2.1.val) ⦄ := by
  obtain ⟨h64, hcell⟩ := htab
  unfold weight_peek_loop
  refine loop_run _ (fun x : Std.Array Std.U32 2#usize × Peek × Std.Array Std.U8 256#usize ×
      Std.Usize × Std.Usize => 8 - x.2.2.2.2.val)
    (fun x => x.2.2.2.2.val ≤ 8 ∧ x.2.2.2.1.val % 2 = x.2.2.2.2.val % 2 ∧
      x.2.2.2.1.val = cnt.val + (x.2.2.2.2.val - k.val) ∧ k.val ≤ x.2.2.2.2.val ∧
      PeekAt F (S8 + Lu.val) x.2.1 ∧ x.2.1.taken.val ≤ Lu.val ∧ x.2.1.taken.val ≤ 6 * x.2.2.2.2.val ∧
      (∀ j < 2, (x.1.val[j]!).val < 2 ^ log) ∧
      Track log counts stream target x.2.2.2.1.val x.1.val (Lu.val - x.2.1.taken.val) x.2.2.1.val)
    (fun _ (r : Bool × Std.Array Std.U32 2#usize × Peek × Std.Array Std.U8 256#usize × Std.Usize) =>
      (r.1 = true → Ended log counts target r.2.2.2.2.val r.2.1.val r.2.2.2.1.val ∧
        r.2.2.2.2.val ≤ cnt.val + (8 - k.val)) ∧
      (r.1 = false → r.2.2.2.2.val = cnt.val + (8 - k.val) ∧ PeekAt F (S8 + Lu.val) r.2.2.1 ∧
        r.2.2.1.taken.val ≤ Lu.val ∧ (∀ j < 2, (r.2.1.val[j]!).val < 2 ^ log) ∧
        Track log counts stream target r.2.2.2.2.val r.2.1.val (Lu.val - r.2.2.1.taken.val)
          r.2.2.2.1.val))
    ?_ (st, pk, w, cnt, k) ⟨hk, hpar, by simp, le_refl _, hpk, ht, ht6, hst, htr⟩
  rintro ⟨s, q, ws, c, j⟩ ⟨hj, hcj, hcv, hkj, hq, hqt, hq6, hs, htr⟩
  dsimp only at hj hcj hcv hkj hq hqt hq6 hs htr ⊢
  unfold weight_peek_loop.body
  simp only [WEIGHT_PEEK_STATES]
  step as ⟨n8, hn8⟩
  by_cases hj8 : j < n8
  · have hj8' : j.val < 8 := by scalar_tac
    rw [if_pos hj8]
    step as ⟨i1, hi1⟩
    have hi1v : i1.val = c.val % 2 := by rw [hi1, hcj]
    have hi12 : i1.val < 2 := by omega
    step as ⟨a, ha⟩
    have hav : a = s.val[c.val % 2]! := by
      have : s.val[i1.val]! = s.val[i1.val]'(by simp; omega) := getElem!_pos s.val _ _
      rw [ha, ← this, hi1v]
    subst hav
    have ha_lt : (s.val[c.val % 2]!).val < 2 ^ log := hs _ (by omega)
    simp only [lift, bind_ok]
    have hcast : (UScalar.cast .Usize (s.val[c.val % 2]!)).val = (s.val[c.val % 2]!).val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := usize_bits_ge32; scalar_tac)
    simp only [WEIGHT_STATES]
    have hnb : 32 ≤ System.Platform.numBits := by
      rcases System.Platform.numBits_eq with h | h <;> omega
    step as ⟨n64, hn64, _⟩
    have hn64v : n64.val = 64 := by
      rw [hn64, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by have := usize_ge32; simp; omega)]
      try rfl
    step as ⟨i5, hi5⟩
    have hi5v : i5.val = (s.val[c.val % 2]!).val := by rw [hi5, hcast, hn64v]; exact Nat.mod_eq_of_lt (by omega)
    step as ⟨e, he⟩
    obtain ⟨hev, hsym, hbits, hbase⟩ := hcell (s.val[c.val % 2]!).val ha_lt
    have hev' : e.val = stateEntry log counts (s.val[c.val % 2]!).val := by
      rw [he, ← getElem!_pos table.val _ (by simp; omega), hi5v, hev]
    have hb64 : stateBase log counts (s.val[c.val % 2]!).val < 65536 := by
      have := Nat.one_le_two_pow (n := stateBits log counts (s.val[c.val % 2]!).val); omega
    obtain ⟨hb0, hb1, hb16⟩ := entry_parts e (stateBits log counts (s.val[c.val % 2]!).val) (stateSym log counts (s.val[c.val % 2]!).val)
      (stateBase log counts (s.val[c.val % 2]!).val) hev' (by omega) hsym
    step as ⟨sy, hsy⟩
    have hsyv : sy.val = stateSym log counts (s.val[c.val % 2]!).val := by
      rw [hsy, ← getElem!_pos _ 1 (by simp), hb1]
    step as ⟨i7, hi7⟩
    step as ⟨old, back, hold, hback⟩
    have hcm1 : c.val + 1 ≤ Usize.max := by obtain ⟨h1, h2⟩ := usize_size_max; omega
    step as ⟨c1, hc1⟩
    step as ⟨i8, hi8, _⟩
    have hi8v : i8.val = stateBase log counts (s.val[c.val % 2]!).val := by
      rw [hi8, Nat.shiftRight_eq_div_pow]; simpa using hb16
    step as ⟨nb, hnb⟩
    have hnbv : nb.val = stateBits log counts (s.val[c.val % 2]!).val := by
      rw [hnb, ← getElem!_pos _ 0 (by simp), hb0]
    have hal : align (S8 + Lu.val) ≤ 7 := by simp only [align]; omega
    step with peek_take_spec F (S8 + Lu.val) q nb (by omega) hP64 hq (by omega) as ⟨v, q1, hv, hq1, hq1t⟩
    have hvb : v.val < 2 ^ stateBits log counts (s.val[c.val % 2]!).val := by
      rw [hv, ← hnbv]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have hsum : i8.val + v.val ≤ U32.max := by
      have := Nat.one_le_two_pow (n := stateBits log counts (s.val[c.val % 2]!).val)
      first | (simp only [U32.max, U32.numBits, UScalarTy.U32_numBits_eq]; omega) | scalar_tac
    step as ⟨ns, hns⟩
    step as ⟨old2, back1, hold2, hback1⟩
    try simp only [lift, bind_ok]
    have hqc : (UScalar.cast .Usize q1.taken).val = q1.taken.val := by
      rw [UScalar.cast_val_eq]
      have hb := q1.taken.hBounds
      obtain ⟨h1, h2⟩ := usize_size_max
      exact Nat.mod_eq_of_lt (by simp only [UScalar.size_def] at h2 hb ⊢; simp at hb; omega)
    -- The states and weights the step leaves.
    have hs1 : ∀ x : Std.U32, ((back1 x).val[c.val % 2]!) = x := by
      intro x; rw [hback1, Array.set_val_eq, hi1v]; exact getElem!_set_eq_at _ _ _ (by simp; omega)
    have hs2 : ∀ x : Std.U32, ((back1 x).val[(c.val + 1) % 2]!) = s.val[(c.val + 1) % 2]! := by
      intro x; rw [hback1, Array.set_val_eq, hi1v]; exact getElem!_set_ne_at _ _ _ _ (by omega)
    have hi7v : i7.val = c.val % 256 := by rw [hi7]
    have hw1 : ∀ i, i ≠ c.val % 256 → (back sy).val[i]! = ws.val[i]! := by
      intro i hi; rw [hback, Array.set_val_eq, hi7v]; exact getElem!_set_ne_at _ _ _ _ (Ne.symm hi)
    have hw2 : ((back sy).val[c.val % 256]!).val = stateSym log counts (s.val[c.val % 2]!).val := by
      rw [hback, Array.set_val_eq, hi7v, getElem!_set_eq_at _ _ _ (by simp; omega), hsyv]
    by_cases hpast : (UScalar.cast .Usize q1.taken) > Lu
    · have hpast' : Lu.val - q.taken.val < stateBits log counts (s.val[c.val % 2]!).val := by
        have : Lu.val < q1.taken.val := by
          have h' : Lu.val < (UScalar.cast .Usize q1.taken).val := hpast
          rwa [hqc] at h'
        omega
      simp only [hpast, decide_true, if_true, Steps, WP.spec_ok]
      refine ⟨fun _ => ⟨?_, by rw [hc1]; omega⟩, fun h => by cases h⟩
      rw [hc1]
      exact track_past log counts stream target c.val (Lu.val - q.taken.val) s.val (back1 ns).val
        ws.val (back sy).val hpast' (hs2 ns) (hs _ (by omega)) hw1
        hw2 htr
    · have hpast' : stateBits log counts (s.val[c.val % 2]!).val ≤ Lu.val - q.taken.val := by
        have : q1.taken.val ≤ Lu.val := by
          have h' : ¬ Lu.val < (UScalar.cast .Usize q1.taken).val := hpast
          rw [hqc] at h'; omega
        omega
      simp only [hpast, decide_false, Bool.false_eq_true, if_false]
      step as ⟨j1, hj1⟩
      simp only [Steps, WP.spec_ok]
      have hns' : ns.val = stateBase log counts (s.val[c.val % 2]!).val +
          bitsBelow stream (Lu.val - q.taken.val) (stateBits log counts (s.val[c.val % 2]!).val) := by
        rw [hns, hi8v, hv, ← hnbv]
        unfold bitsBelow
        rw [hFs, Nat.div_div_eq_div_mul, ← Nat.pow_add,
          show S8 + Lu.val - q.taken.val - nb.val = S8 + (Lu.val - q.taken.val - nb.val) by omega]
      refine ⟨⟨by omega, by omega, by omega, by omega, hq1, by omega, by omega, ?_, ?_⟩, by omega,
        fun _ h => h⟩
      · intro x hx
        by_cases hx2 : x = c.val % 2
        · subst hx2; rw [hs1, hns']; omega
        · have : x = (c.val + 1) % 2 := by omega
          subst this; rw [hs2]; exact hs _ (by omega)
      · rw [hc1, hq1t, show Lu.val - (q.taken.val + nb.val) = Lu.val - q.taken.val -
          stateBits log counts (s.val[c.val % 2]!).val by omega]
        exact track_step log counts stream target c.val (Lu.val - q.taken.val) s.val (back1 ns).val
          ws.val (back sy).val hpast' (by rw [hs1, hns']) (hs2 ns) hw1
          hw2 htr
  · have hj8' : j.val = 8 := by scalar_tac
    rw [if_neg hj8]
    simp only [Steps, WP.spec_ok]
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    exact ⟨by omega, hq, hqt, hs, htr⟩

theorem fse_weights_loop_spec (log : Nat) (hlog : log ≤ 6) (counts : List Int) (stream : List Nat)
    (target : Option (List Nat)) (table : Std.Array Std.U32 64#usize) (htab : CellsOk log counts table)
    (frame : Slice Std.U8) (start pos : Std.Usize) (hFs : le stream = le (nats frame.val) / 2 ^ start.val)
    (hst64 : 64 ≤ start.val) (hfm : 8 * frame.length + 7 ≤ Usize.max)
    (weights : Std.Array Std.U8 256#usize) (inner : Bytes)
    (state : Std.Array Std.U32 2#usize) (count : Std.Usize) (ended : Bool) (peeks : Std.U32)
    (hpk : peeks.val ≤ 32)
    (hf : ended = false → count.val = 8 * peeks.val ∧ start.val ≤ pos.val ∧
      pos.val ≤ 8 * frame.length ∧ (∀ j < 2, (state.val[j]!).val < 2 ^ log) ∧
      Track log counts stream target count.val state.val (pos.val - start.val) weights.val)
    (ht : ended = true → Ended log counts target count.val state.val weights.val ∧ count.val ≤ 256) :
    fse_weights_loop weights inner table frame start pos state count ended peeks ⦃ r =>
      (r.2.2.2 = true → Ended log counts target r.2.2.1.val r.2.1.val r.1.val ∧ r.2.2.1.val ≤ 256) ∧
      (r.2.2.2 = false → target = none) ⦄ := by
  unfold fse_weights_loop
  refine loop_run _ (fun x : Std.Array Std.U8 256#usize × Bytes × Slice Std.U8 × Std.Usize × Std.Usize ×
      Std.Array Std.U32 2#usize × Std.Usize × Bool × Std.U32 => 33 - x.2.2.2.2.2.2.2.2.val)
    (fun x => x.2.2.1 = frame ∧ x.2.2.2.1 = start ∧ x.2.2.2.2.2.2.2.2.val ≤ 32 ∧
      (x.2.2.2.2.2.2.2.1 = false → x.2.2.2.2.2.2.1.val = 8 * x.2.2.2.2.2.2.2.2.val ∧
        start.val ≤ x.2.2.2.2.1.val ∧ x.2.2.2.2.1.val ≤ 8 * frame.length ∧
        (∀ j < 2, (x.2.2.2.2.2.1.val[j]!).val < 2 ^ log) ∧
        Track log counts stream target x.2.2.2.2.2.2.1.val x.2.2.2.2.2.1.val
          (x.2.2.2.2.1.val - start.val) x.1.val) ∧
      (x.2.2.2.2.2.2.2.1 = true → Ended log counts target x.2.2.2.2.2.2.1.val x.2.2.2.2.2.1.val x.1.val ∧
        x.2.2.2.2.2.2.1.val ≤ 256))
    (fun _ (r : Std.Array Std.U8 256#usize × Std.Array Std.U32 2#usize × Std.Usize × Bool) =>
      (r.2.2.2 = true → Ended log counts target r.2.2.1.val r.2.1.val r.1.val ∧ r.2.2.1.val ≤ 256) ∧
      (r.2.2.2 = false → target = none))
    ?_ (weights, inner, frame, start, pos, state, count, ended, peeks) ⟨rfl, rfl, hpk, hf, ht⟩
  rintro ⟨w, inn, fr, sta, ps, st, c, e, pe⟩ ⟨hfr, hsta, hpe, hfa, hta⟩
  dsimp only at hfr hsta hpe hfa hta ⊢
  subst hfr hsta
  unfold fse_weights_loop.body
  simp only [WEIGHT_PEEKS]
  step as ⟨n32, hn32⟩
  have hn32v : n32.val = 32 := by rw [hn32]; try rfl
  by_cases hpe32 : pe < n32
  · rw [if_pos hpe32]
    cases e with
    | true =>
      simp only [if_true, Steps, WP.spec_ok]
      exact ⟨fun _ => hta rfl, fun h => by cases h⟩
    | false =>
      obtain ⟨hc8, hsp, hpf, hst, htr⟩ := hfa rfl
      simp only [Bool.false_eq_true, if_false]
      simp only [Bits.left, bind_ok]
      have hcs := Usize.checked_sub_bv_spec ps sta
      revert hcs
      rcases hcsr : Usize.checked_sub ps sta with _ | L
      · intro hcs; exfalso; simp at hcs; omega
      · intro hcs
        obtain ⟨-, hL, -⟩ := hcs
        have hreads : Reads { frame := fr, start := sta, «at» := ps } := ⟨by simp; omega, hpf, hfm⟩
        step with bits_peek_spec _ hreads as ⟨pk, hpk1, hpk0⟩
        simp only [weight_peek]
        have hP : sta.val + L.val = ps.val := by omega
        have hpk1' : PeekAt (le (nats fr.val)) (sta.val + L.val) pk := by rw [hP]; exact hpk1
        have hpe32' : pe.val < 32 := by scalar_tac
        apply WP.spec_bind (weight_peek_loop_spec log hlog counts stream target table htab
          (le (nats fr.val)) sta.val hFs L (by omega) st pk w c 0#usize (by simp) (by simp; omega)
          hpk1' (by rw [hpk0]; omega) (by rw [hpk0]; simp) hst (by omega)
          (by rw [hpk0]; simpa [hL] using htr))
        rintro ⟨e1, st1, pk1, w1, c1⟩ ⟨hend, hnot⟩
        dsimp only at hend hnot
        simp only [Bits.skip, lift, bind_ok]
        have hpm : pe.val + 1 ≤ U32.max := by
          first | (simp only [U32.max, U32.numBits, UScalarTy.U32_numBits_eq]; omega) | scalar_tac
        step as ⟨pe1, hpe1⟩
        simp only [Steps, WP.spec_ok]
        refine ⟨⟨by simp, by simp, by omega, fun he => ?_, fun he => ?_⟩, by omega, fun _ h => h⟩
        · obtain ⟨hc1, hpk1v, hpt, hst1, htr1⟩ := hnot he
          have hcast : (UScalar.cast .Usize pk1.taken).val = pk1.taken.val := by
            rw [UScalar.cast_val_eq]
            have hb := pk1.taken.hBounds
            obtain ⟨h1, h2⟩ := usize_size_max
            exact Nat.mod_eq_of_lt (by simp only [UScalar.size_def] at h2 hb ⊢; simp at hb; omega)
          have hsat : (core.num.Usize.saturating_sub ps (UScalar.cast .Usize pk1.taken)).val =
              ps.val - pk1.taken.val := by rw [sat_sub_val, hcast]
          refine ⟨by rw [hc1, hc8, hpe1]; simp; ring, by rw [hsat]; omega, by rw [hsat]; omega, hst1, ?_⟩
          rw [hsat, show ps.val - pk1.taken.val - sta.val = L.val - pk1.taken.val by omega]
          exact htr1
        · obtain ⟨h1, h2⟩ := hend he
          exact ⟨h1, by omega⟩
  · have hpe32' : pe.val = 32 := by scalar_tac
    rw [if_neg hpe32]
    simp only [Steps, WP.spec_ok]
    refine ⟨fun he => hta he, fun he => ?_⟩
    obtain ⟨hc8, -, -, -, htr⟩ := hfa he
    exact htr.2 (by omega)


theorem zeroFlags_ge (cap : Nat) (bytes : List Nat) (fuel p : Nat) (acc : List Int) (p' : Nat)
    (acc' : List Int) (h : zeroFlags cap bytes fuel p acc = some (p', acc')) : p ≤ p' := by
  induction fuel generalizing p acc with
  | zero => simp [zeroFlags] at h
  | succ f ih =>
    simp only [zeroFlags] at h
    split at h
    · cases h; omega
    · split at h
      · cases h
      · have := ih _ _ h; omega

/-- `countsLoop` only moves forward. -/
theorem countsLoop_pos (cap : Nat) (bytes : List Nat) (fuel p left : Nat) (acc cs : List Int) (q : Nat)
    (h : countsLoop cap bytes fuel p left acc = .ok cs q) (p0 : Nat) (hp : p0 ≤ p) : p0 ≤ q := by
  induction fuel generalizing p left acc with
  | zero => simp [countsLoop] at h
  | succ f ih =>
    simp only [countsLoop] at h
    split at h
    · split at h
      · cases h
      · cases h; exact hp
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · split at h
            · cases h
            · rename_i p' acc' hz
              have := zeroFlags_ge _ _ _ _ _ _ _ hz
              split at h
              · cases h
              · exact ih _ _ _ h (by omega)
          · split at h
            · cases h
            · exact ih _ _ _ h (by omega)

/-- `countsLoop` gives probabilities of at least -1. -/
theorem countsLoop_ge (cap : Nat) (bytes : List Nat) (fuel p left : Nat) (acc cs : List Int) (q : Nat)
    (h : countsLoop cap bytes fuel p left acc = .ok cs q) (ha : ∀ c ∈ acc, -1 ≤ c) :
    ∀ c ∈ cs, -1 ≤ c := by
  induction fuel generalizing p left acc with
  | zero => simp [countsLoop] at h
  | succ f ih =>
    simp only [countsLoop] at h
    split at h
    · split at h
      · cases h
      · cases h; exact ha
    · split at h
      · cases h
      · split at h
        · cases h
        · have hc : -1 ≤ ((countValue bytes p left).1 : Int) - 1 := by omega
          split at h
          · split at h
            · cases h
            · rename_i p' acc' hz
              obtain ⟨k, hk⟩ := zeroFlags_zeros _ _ _ _ _ _ _ hz
              split at h
              · cases h
              · refine ih _ _ _ h ?_
                intro c hc'
                rw [hk] at hc'
                simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hc'
                rcases hc' with (h1 | h1) | h1
                · exact ha c h1
                · rw [h1]; exact hc
                · rw [h1.2]; omega
          · split at h
            · cases h
            · refine ih _ _ _ h ?_
              intro c hc'
              simp only [List.mem_append, List.mem_singleton] at hc'
              rcases hc' with h1 | h1
              · exact ha c h1
              · rw [h1]; exact hc

theorem slice_to_spec {α : Type} (s : Slice α) (n : Std.Usize) (h : n.val ≤ s.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice α) s { «end» := n }
      ⦃ t => t.val = s.val.take n.val ⦄ := by
  simp only [Slice.index_SliceIndexRangeToUsizeSliceInst, core.slice.index.SliceIndexRangeToUsizeSlice.index]
  rw [if_pos (by scalar_tac)]
  simp [List.slice]

theorem slice_to_spec' {α : Type} (s : Slice α) (n : Std.Usize) (h : n.val ≤ s.length) :
    core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := n } s
      ⦃ t => t.val = s.val.take n.val ⦄ := slice_to_spec s n h

theorem array_to_spec {α : Type} {N : Std.Usize} (a : Std.Array α N) (n : Std.Usize) (h : n.val ≤ N.val) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice α))
      a { «end» := n } ⦃ t => t.val = a.val.take n.val ⦄ := by
  simp only [core.array.Array.index, core.ops.index.IndexSlice]
  have hl : a.to_slice.val = a.val := by simp [Array.to_slice]
  apply WP.spec_mono (slice_to_spec a.to_slice n (by
    have := a.property; simp only [Slice.length, hl]; omega))
  intro t ht; rw [ht, hl]

/-- Reading `n` bits below bit `8 * S + p` of a byte list is reading them below bit `p` of the
list without its first `S` bytes, when they all lie above it. -/
theorem bitsBelow_drop (l : List Std.U8) (S p n : Nat) (h : n ≤ p) :
    bitsBelow (nats l) (8 * S + p) n = bitsBelow (nats (l.drop S)) p n := by
  unfold bitsBelow
  have h1 : (256 : Nat) ^ S = 2 ^ (8 * S) := by rw [Nat.pow_mul]
  have h2 : 8 * S + (p - n) = 8 * S + p - n := by omega
  rw [le_drop, Nat.div_div_eq_div_mul, h1, ← Nat.pow_add, h2]

/-- What `readCounts` gives on an accepted description. -/
theorem readCounts_ok (cap maxLog : Nat) (bytes : List Nat) (log : Nat) (cs : List Int) (used : Nat)
    (h : readCounts cap maxLog bytes = .ok log cs used) :
    5 ≤ log ∧ log ≤ maxLog ∧ (∀ c ∈ cs, -1 ≤ c) ∧ 1 ≤ used ∧ used ≤ bytes.length := by
  simp only [readCounts] at h
  split at h
  · cases h
  · rename_i hml
    split at h
    · cases h
    · cases h
    · rename_i cs' p hl
      split at h
      · cases h
      · rename_i hlen
        cases h
        refine ⟨by omega, by omega, countsLoop_ge _ _ _ _ _ _ _ _ hl (by simp), ?_, by omega⟩
        -- The description reads its four Accuracy_Log bits first, so it takes a byte.
        have : 4 ≤ p := countsLoop_pos _ _ _ _ _ _ _ _ hl 4 (le_refl 4)
        omega

/-- The weights the decode wrote, as a list. -/
theorem firstWeights_of (w : Std.Array Std.U8 256#usize) (acc : List Nat) (n : Nat) (hn : n ≤ 256)
    (hl : acc.length = n) (hw : ∀ i < n, (w.val[i]!).val = acc.getD i 0) :
    firstWeights w n = acc := by
  unfold firstWeights
  have hwl : w.val.length = 256 := w.property
  apply List.ext_getElem
  · simp [hl]; omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_take]
    have := hw i (by simp at h1; omega)
    rw [getElem!_pos w.val i (by omega)] at this
    rw [this, List.getD_eq_getElem _ _ h2]

/-- What `fse_weights` returns for each outcome of RFC 8878 section 4.2.1.2. -/
def FseWeightsPost (bytes : Bytes) (header : Nat)
    (r : core.result.Result Std.Usize Error × Bytes × Std.Array Std.U8 256#usize) : Prop :=
  match fseWeights (nats bytes.val) header with
  | .ok ws => ∃ n, r.1 = .Ok n ∧ n.val = ws.length ∧ n.val ≤ 256 ∧ firstWeights r.2.2 n.val = ws ∧
      r.2.1.val = bytes.val.drop header
  | .cut => r.1 = .Err CUT
  | .counts => r.1 = .Err COUNTS
  | .noMark => r.1 = .Err (Error.Invalid (toStr "a zstd stream has no last bit"))
  | .corrupt => r.1 = .Err WEIGHTS

theorem frame_take (frame bytes : List Std.U8) (P h : Nat) (hP : P = frame.length - bytes.length)
    (hsuf : frame.drop P = bytes) (hh : h ≤ bytes.length) :
    frame.take (P + h) = frame.take P ++ bytes.take h ∧ (frame.take P).length = P := by
  have hfl : bytes.length ≤ frame.length := by rw [← hsuf]; simp
  have hsplit : frame = frame.take P ++ bytes := by rw [← hsuf, List.take_append_drop]
  have hl : (frame.take P).length = P := by simp; omega
  refine ⟨?_, hl⟩
  conv_lhs => rw [hsplit]
  rw [List.take_append, hl, show P + h - P = h by omega, List.take_of_length_le (by omega)]

theorem fse_weights_spec (bytes : Bytes) (frame : Slice Std.U8) (header : Std.U8)
    (weights : Std.Array Std.U8 256#usize)
    (hsuf : frame.val.drop (frame.length - bytes.length) = bytes.val)
    (h8 : 8 + bytes.length ≤ frame.length) (hm : 8 * frame.length + 7 ≤ Usize.max) :
    fse_weights bytes frame header weights ⦃ r => FseWeightsPost bytes header.val r ⦄ := by
  unfold fse_weights FseWeightsPost
  simp only [lift, bind_ok, core.option.Option.is_none]
  have hhv : (core.convert.num.FromUsizeU8.from header).val = header.val := by
    rw [core.convert.num.FromUsizeU8.from_val_eq]
  step as ⟨r, bytes1, hr1, hr2⟩
  rw [hhv] at hr1 hr2
  by_cases hcut : bytes.val.length < header.val
  · obtain ⟨rfl, -⟩ := hr2 hcut
    have hspec : fseWeights (nats bytes.val) header.val = .cut := by
      unfold fseWeights; rw [if_pos (by simp; omega)]
    rw [hspec]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  obtain ⟨val, rfl, hval, hb1⟩ := hr1 (by omega)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hfl := frame.property
  have hbl : bytes1.val.length = bytes.val.length - header.val := by rw [hb1, List.length_drop]
  have hvl : val.val.length = header.val := by rw [hval, List.length_take]; omega
  have hsl : bytes.val.length ≤ frame.val.length := by
    have := congrArg List.length hsuf; simp only [List.length_drop, Slice.length] at this; omega
  have h8' : 8 + bytes.val.length ≤ frame.val.length := h8
  have hm' : 8 * frame.val.length + 7 ≤ Usize.max := hm
  step as ⟨e, he⟩
  have hev : e.val = (frame.val.length - bytes.val.length) + header.val := by
    have h1 : (Slice.len frame).val = frame.val.length := Slice.len_val frame
    have h2 : (Slice.len bytes1).val = bytes1.val.length := Slice.len_val bytes1
    rw [he]; rw [h1, h2, hbl]; omega
  apply WP.spec_bind (slice_to_spec' frame e (by simp only [Slice.length]; omega))
  intro frame1 hf1
  simp only [Array.to_slice_mut]
  have hAv := Array.repeat_val 256#usize 0#i16
  generalize hA : Array.repeat 256#usize 0#i16 = A at hAv ⊢
  generalize hsc' : A.to_slice = sc
  have hsc : sc.val = A.val := by rw [← hsc']; simp [Array.to_slice]
  have hscl : sc.length = 256 := by
    have hp := A.property
    rw [Slice.length, hsc, hp]; rfl
  have hsc0 : ∀ c ∈ ints sc, c = 0 := by
    intro c hc; simp only [ints] at hc; rw [hsc, hAv] at hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    rw [List.eq_of_mem_replicate hx]; rfl
  apply WP.spec_bind (read_counts_spec val sc 6#u8 (by simp) (by omega) hsc0 (by
    simp only [Slice.length]; rw [hvl]; omega))
  rintro ⟨r1, inner, s1⟩ hrc
  dsimp only at hrc
  have hdat : nats val.val = (nats bytes.val).take header.val := by
    simp only [nats, hval, List.map_take]
  have h6 : (6#u8 : Std.U8).val = 6 := rfl
  rw [hscl, hdat, h6] at hrc
  unfold fseWeights
  rw [if_neg (by simp; omega)]
  simp only []
  rcases hR : readCounts 256 6 ((nats bytes.val).take header.val) with ⟨log, cs, used⟩ | _ | _
  · rw [hR] at hrc
    obtain ⟨⟨l, sy, rfl, hl, hsy⟩, hinner, hs1l, hs1, hcsl⟩ := hrc
    obtain ⟨h5, h6l, hcv, hu1, hul⟩ := readCounts_ok _ _ _ _ _ _ hR
    simp only [List.length_take, List.length_map] at hul
    dsimp only
    try simp only [bind_ok]
    have hs1v : s1.val.length = 256 := hs1l
    have hfs : ((A.from_slice s1).to_slice).val = s1.val := by
      have := Array.from_slice_val A s1 (by rw [hs1v]; rfl)
      simp only [Array.to_slice]; simpa using this
    step with slice_to_spec' (A.from_slice s1).to_slice sy (by
      simp only [Slice.length, hfs, hs1v]; omega) as ⟨s2, hs2⟩
    rw [hfs] at hs2
    have hints : ints s2 = cs := by
      apply List.ext_getElem
      · simp [ints, hs2, hs1v]; omega
      · intro i h1 h2
        have hi : i < cs.length := h2
        have := hs1 i (by omega)
        simp only [ints, hs2, List.getElem_map, List.getElem_take]
        rw [List.getD_eq_getElem _ _ hi] at this
        rw [← this, List.getD_eq_getElem _ _ (by simp [ints]; omega)]
        simp [ints]
    have hs2l : s2.length ≤ 256 := by simp only [Slice.length, hs2, List.length_take]; omega
    apply WP.spec_bind (states_spec l s2 (by omega) (by omega) hs2l (by rw [hints]; exact hcv))
    rintro r2 ⟨hF, hNF⟩
    rw [hints, hl] at hF hNF
    by_cases hfill : Fills log cs
    · obtain ⟨t, rfl, ht⟩ := hF hfill
      rw [if_neg (by unfold Fills at hfill; omega)]
      try simp only [bind_ok]
      subst hl
      -- Where the description's stream lies in the frame.
      have hsuf' : frame.val.drop (frame.val.length - bytes.val.length) = bytes.val := hsuf
      obtain ⟨hft, hpl⟩ := frame_take frame.val bytes.val _ header.val rfl hsuf' (by omega)
      have hf1v : frame1.val = frame.val.take (frame.val.length - bytes.val.length) ++ val.val := by
        rw [hf1, hev, hft, hval]
      have hf1l : frame1.val.length = frame.val.length - bytes.val.length + header.val := by
        rw [hf1v, List.length_append, hpl, hvl]
      have hinl : inner.val.length = header.val - used := by
        rw [hinner, List.length_drop, hvl]
      have hS : frame1.val.length - inner.val.length = frame.val.length - bytes.val.length + used := by
        rw [hf1l, hinl]; omega
      have hinner' : frame1.val.drop (frame1.val.length - inner.val.length) = inner.val := by
        rw [hS, hf1v, List.drop_append, List.drop_eq_nil_of_le (by rw [hpl]; omega),
          hpl, List.nil_append, show frame.val.length - bytes.val.length + used -
            (frame.val.length - bytes.val.length) = used by omega, hinner]
      have hstr : ((nats bytes.val).take header.val).drop used = nats inner.val := by
        rw [hinner, ← hdat]; simp [nats, List.map_drop]
      rw [hstr]
      apply WP.spec_bind (stream_spec inner (Slice.len inner) frame1 hinner' (by
        simp only [Slice.length]; omega) (by simp only [Slice.length]; omega))
      rintro ⟨r3, inner1⟩ hst
      have hlen : (Slice.len inner).val = inner.val.length := Slice.len_val inner
      dsimp only [WP.uncurry'] at hst
      rw [hlen, if_neg (by simp only [Slice.length]; omega),
        List.take_of_length_le (le_refl _)] at hst
      obtain ⟨-, hst⟩ := hst
      rcases hT : streamTop (nats inner.val) with _ | top
      · rw [hT] at hst
        simp [hst, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      · rw [hT] at hst
        obtain ⟨b, rfl, hbf, hbs, hba⟩ := hst
        dsimp only
        have htop := streamTop_lt _ _ hT
        obtain ⟨S, hSdef⟩ : ∃ S, S = frame.val.length - bytes.val.length + used := ⟨_, rfl⟩
        rw [← hSdef] at hS
        have hbs' : b.start.val = 8 * S := by rw [hbs]; simp only [Slice.length]; rw [hS]
        have hba' : b.at.val = 8 * S + top := by rw [hba]; simp only [Slice.length]; rw [hS]
        have hfm1 : 8 * frame1.length + 7 ≤ Usize.max := by simp only [Slice.length]; omega
        have hR1 : Reads b := ⟨by omega, by rw [hbf]; simp only [Slice.length]; omega, by rw [hbf]; exact hfm1⟩
        step with bits_take_spec b l (by omega) hR1 as ⟨first, bits, hfirst, hbf2, hbs2, hba2⟩
        have hR2 : Reads bits := ⟨by omega, by rw [hbf2, hbf]; simp only [Slice.length]; omega,
          by rw [hbf2, hbf]; exact hfm1⟩
        step with bits_take_spec bits l (by omega) hR2 as ⟨i4, bits1, hi4, hbf3, hbs3, hba3⟩
        simp only [Bits.left, bind_ok]
        have hb1s : bits1.start.val = 8 * S := by rw [hbs3, hbs2, hbs']
        have hb1a : bits1.at.val = 8 * S + top - l.val - l.val := by rw [hba3, hba2, hba']
        have hb1f : bits1.frame = frame1 := by rw [hbf3, hbf2, hbf]
        have hcs := Usize.checked_sub_bv_spec bits1.at bits1.start
        revert hcs
        rcases hcsr : Usize.checked_sub bits1.at bits1.start with _ | z
        · intro hcs
          simp only at hcs
          have hlt : top < 2 * l.val := by omega
          rw [if_pos hlt]
          simp
        · intro hcs
          obtain ⟨hle, hz, -⟩ := hcs
          have hge : ¬ top < 2 * l.val := by omega
          rw [if_neg hge]
          simp only [Option.isNone_some, Bool.false_eq_true, if_false]
          -- The two first states, read from the top of the stream.
          have hin_drop : inner.val = frame1.val.drop S := by rw [← hS, hinner']
          have hfirst' : first.val = bitsBelow (nats inner.val) top l.val := by
            rw [hfirst, hbf, hba', hin_drop]; exact bitsBelow_drop _ _ _ _ (by omega)
          have hi4' : i4.val = bitsBelow (nats inner.val) (top - l.val) l.val := by
            rw [hi4, hbf2, hbf, hba2, hba', show 8 * S + top - l.val = 8 * S + (top - l.val) by omega,
              hin_drop]
            exact bitsBelow_drop _ _ _ _ (by omega)
          have h64 : 2 ^ l.val ≤ 64 :=
            le_trans (Nat.pow_le_pow_right (by norm_num) h6l) (by norm_num)
          have htab : CellsOk l.val cs t := ⟨h64, fun i hi => ⟨ht i hi,
            cell_bounds l.val (by omega) cs hfill hcv hcsl i hi⟩⟩
          have hFs : le (nats inner.val) = le (nats frame1.val) / 2 ^ bits1.start.val := by
            rw [hin_drop, le_drop, hb1s, Nat.pow_mul]
            all_goals rfl
          rw [hb1f]
          generalize hst0 : Array.make 2#usize [first, i4] _ = st0
          have hst0v : st0.val = [first, i4] := by rw [← hst0]; rfl
          generalize hc0 : (0#usize : Std.Usize) = c0
          generalize hp0 : (0#u32 : Std.U32) = p0
          have hc0v : c0.val = 0 := by rw [← hc0]; rfl
          have hp0v : p0.val = 0 := by rw [← hp0]; rfl
          apply WP.spec_bind (fse_weights_loop_spec l.val h6l cs (nats inner.val)
            (weightsLoop l.val cs (nats inner.val) 255 (top - 2 * l.val)
              (bitsBelow (nats inner.val) top l.val) (bitsBelow (nats inner.val) (top - l.val) l.val) [])
            t htab frame1 bits1.start bits1.at hFs (by omega) hfm1 weights inner1 st0 c0 false p0
            (by omega) (fun _ => ⟨by omega, by omega, by simp only [Slice.length]; omega, ?_, ?_⟩)
            (fun h => by cases h))
          rotate_left
          · intro j hj
            rw [hst0v]
            have hb := bitsBelow_lt (nats inner.val) top l.val
            have hb' := bitsBelow_lt (nats inner.val) (top - l.val) l.val
            rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
            · have g0 : ([first, i4] : List Std.U32)[0]! = first := rfl
              rw [g0, hfirst']; exact hb
            · have g1 : ([first, i4] : List Std.U32)[1]! = i4 := rfl
              rw [g1, hi4']; exact hb'
          · refine ⟨fun _ => ⟨[], by rw [hc0v]; rfl, fun i hi => by omega, ?_⟩, fun h => by omega⟩
            have g0 : ([first, i4] : List Std.U32)[0]! = first := rfl
            have g1 : ([first, i4] : List Std.U32)[1]! = i4 := rfl
            rw [hst0v, hb1a, hb1s, hc0v, show 255 - 0 = 255 from rfl, show (0 : Nat) % 2 = 0 from rfl,
              show (0 + 1) % 2 = 1 from rfl, g0, g1]
            rw [hfirst', hi4', show 8 * S + top - l.val - l.val - 8 * S = top - 2 * l.val by omega]
          rintro ⟨w1, st1, c1, e1⟩ ⟨hE, hN⟩
          dsimp only at hE hN
          cases e1 with
          | false =>
            rw [hN rfl]
            simp
          | true =>
            obtain ⟨⟨hE1, hE2⟩, hc256⟩ := hE rfl
            simp
            by_cases hc : 255 < c1.val
            · rw [if_pos hc, hE2 hc]
              simp
            · have hc' : c1.val ≤ 255 := by omega
              rw [if_neg hc]
              obtain ⟨acc, hal, haw, hsb, htg⟩ := hE1 hc'
              rw [htg]
              dsimp only
              step as ⟨i5, hi5⟩
              have hi5v : i5.val = c1.val % 2 := by rw [hi5]; try rfl
              have hsel : (core.convert.num.FromUsizeBool.from (decide (i5 = 1#usize))).val = c1.val % 2 := by
                unfold core.convert.num.FromUsizeBool.from
                by_cases h1 : i5 = 1#usize
                · simp only [h1, decide_true, if_true]
                  have : i5.val = 1 := by rw [h1]; rfl
                  rw [← hi5v, this]; rfl
                · simp only [h1, decide_false, Bool.false_eq_true, if_false]
                  have : i5.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by rw [h]; rfl))
                  rw [← hi5v]; have : i5.val < 2 := by omega
                  show 0 = i5.val; omega
              step as ⟨last, hlast⟩
              have hlv : last = st1.val[c1.val % 2]! := by
                have hlen2 : st1.val.length = 2 := st1.property
                have : st1.val[(core.convert.num.FromUsizeBool.from (decide (i5 = 1#usize))).val]! =
                    st1.val[(core.convert.num.FromUsizeBool.from (decide (i5 = 1#usize))).val]'(by
                      rw [hsel, hlen2]; omega) := getElem!_pos _ _ _
                rw [hlast, ← this, hsel]
              subst hlv
              have hcast : (UScalar.cast .Usize (st1.val[c1.val % 2]!)).val = (st1.val[c1.val % 2]!).val := by
                rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := usize_bits_ge32; scalar_tac)
              simp only [WEIGHT_STATES]
              have hnb : 32 ≤ System.Platform.numBits := by
                rcases System.Platform.numBits_eq with h | h <;> omega
              step as ⟨n64, hn64, _⟩
              have hn64v : n64.val = 64 := by
                rw [hn64, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by have := usize_ge32; simp; omega)]
                try rfl
              step as ⟨i9, hi9⟩
              have hi9v : i9.val = (st1.val[c1.val % 2]!).val := by
                rw [hi9, hcast, hn64v]; exact Nat.mod_eq_of_lt (by omega)
              step as ⟨e10, he10⟩
              obtain ⟨hev, hsym, hbits, hbase⟩ := htab.2 _ hsb
              have hev' : e10.val = stateEntry l.val cs (st1.val[c1.val % 2]!).val := by
                rw [he10, ← getElem!_pos t.val _ (by simp; omega), hi9v, hev]
              have hb64 : stateBase l.val cs (st1.val[c1.val % 2]!).val < 65536 := by
                have := Nat.one_le_two_pow (n := stateBits l.val cs (st1.val[c1.val % 2]!).val); omega
              obtain ⟨-, hb1', -⟩ := entry_parts e10 _ _ _ hev' (by omega) hsym
              step as ⟨i11, hi11⟩
              have hi11v : i11.val = stateSym l.val cs (st1.val[c1.val % 2]!).val := by
                rw [hi11, ← getElem!_pos _ 1 (by simp), hb1']
              step with Array.update_spec w1 c1 i11 (by simp; omega) as ⟨w2, hw2⟩
              have hcm1 : c1.val + 1 ≤ Usize.max := by obtain ⟨h1, h2⟩ := usize_size_max; omega
              step as ⟨c2, hc2⟩
              refine ⟨c2, rfl, by rw [hc2]; simp [hal], by omega, ?_, hb1⟩
              rw [hc2]
              apply firstWeights_of w2 _ (c1.val + 1) (by omega) (by simp [hal])
              intro i hi
              rw [getD_append_one', hw2, Array.set_val_eq]
              by_cases hic : i = c1.val
              · subst hic
                rw [if_pos hal.symm, getElem!_set_eq_at _ _ _ (by simp; omega), hi11v]
              · rw [if_neg (by omega), getElem!_set_ne_at _ _ _ _ (Ne.symm hic)]
                exact haw i (by omega)
    · rw [hNF hfill, if_pos (by unfold Fills at hfill; omega)]
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · rw [hR] at hrc
    simp [hrc, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · rw [hR] at hrc
    simp [hrc, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- `Huffman::read` on a header byte below 128, against RFC 8878 section 4.2.1.2: the weights
come FSE-compressed in the next `header` bytes, and `of` builds the table from them. -/
theorem read_fse (self : Huffman) (bytes : Bytes) (frame : Slice Std.U8) (hd : Std.U8)
    (rest : List Std.U8) (hb : bytes.val = hd :: rest) (hh : hd.val < 128)
    (hsuf : frame.val.drop (frame.length - bytes.length) = bytes.val)
    (h7 : 7 + bytes.length ≤ frame.length) (hm : 8 * frame.length + 7 ≤ Usize.max) :
    Huffman.read self bytes frame ⦃ r =>
      match fseWeights (nats rest) hd.val with
      | .ok ws => r.2.1.val = rest.drop hd.val ∧ OfRfc ws self r.1 r.2.2
      | .cut => r.1 = .Err CUT
      | .counts => r.1 = .Err COUNTS
      | .noMark => r.1 = .Err (Error.Invalid (toStr "a zstd stream has no last bit"))
      | .corrupt => r.1 = .Err WEIGHTS ⦄ := by
  unfold Huffman.read
  rw [byte_cons bytes hd rest hb]
  have hlt : hd < 128#u8 := by
    show hd.val < (128#u8 : Std.U8).val; exact hh
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hbl : bytes.val.length = rest.length + 1 := by rw [hb]; simp
  generalize hR : Slice.from rest (by have := bytes.property; rw [hb] at this; simp at this; omega) = R
  have hRv : R.val = rest := by rw [← hR]; simp
  have hsuf' : frame.val.drop (frame.length - R.length) = R.val := by
    have hfl : bytes.val.length ≤ frame.val.length := by
      have := congrArg List.length hsuf; simp only [List.length_drop, Slice.length] at this; omega
    simp only [Slice.length] at hsuf ⊢
    rw [hRv, show frame.val.length - rest.length = frame.val.length - bytes.val.length + 1 by omega,
      ← List.drop_drop, hsuf, hb]
    rfl
  simp
  rw [if_pos hh]
  apply WP.spec_bind (fse_weights_spec R frame hd _ hsuf' (by
    simp only [Slice.length] at h7 ⊢; rw [hRv]; omega) hm)
  rintro ⟨r1, bytes2, w1⟩ hpost
  unfold FseWeightsPost at hpost
  rw [hRv] at hpost
  rcases hF : fseWeights (nats rest) hd.val with ws | _ | _ | _ | _ <;> rw [hF] at hpost <;>
    dsimp only at hpost
  · obtain ⟨n, rfl, hn, hn256, hfw, hrest⟩ := hpost
    step with of_rfc self w1 n hn256
    refine ⟨by rw [hrest], ?_⟩
    rw [hfw] at r_post
    exact r_post
  all_goals (subst hpost; simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])

/-- `read_fse`'s premises hold: a header byte of 5 and the description of `example_fse_weights`,
seven bytes into a frame. `read` takes all six bytes, and `of` gets the weights 2, 1, 1, 0. -/
theorem read_fse_example (self : Huffman) (bytes frame : Slice Std.U8)
    (hb : bytes.val = [5#u8, 0x00#u8, 0xdb#u8, 0x01#u8, 0x00#u8, 0x49#u8])
    (hf : frame.val = List.replicate 7 0#u8 ++ bytes.val) :
    Huffman.read self bytes frame ⦃ r => r.2.1.val = [] ∧ OfRfc [2, 1, 1, 0] self r.1 r.2.2 ⦄ := by
  have hbl : bytes.length = 6 := by simp [Slice.length, hb]
  have hfl : frame.length = 13 := by simp [Slice.length, hf, hb]
  have hsuf : frame.val.drop (frame.length - bytes.length) = bytes.val := by
    rw [hfl, hbl, hf]; simp
  apply WP.spec_mono (read_fse self bytes frame 5#u8 _ hb (by decide) hsuf (by omega)
    (by rw [hfl]; obtain ⟨_, h2⟩ := usize_size_max; omega))
  intro r hr
  have hn : nats [0x00#u8, 0xdb#u8, 0x01#u8, 0x00#u8, 0x49#u8] = [0x00, 0xdb, 0x01, 0x00, 0x49] := rfl
  have h5 : (5#u8 : Std.U8).val = 5 := rfl
  rw [hn, h5, spec.example_fse_weights] at hr
  exact hr

end zstd_decoder
