/-
`runs`, `long_runs` and `Huffman::spread_codes` (src/lib.rs), proved on the extracted code: the
decoding table is each weight's symbols, weight by weight, each repeated over its share of the
table.
-/
module
public import ZstdDecoder.Proofs.ByWeight
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace zstd_decoder

/-- A table entry: the code length in the low byte, the symbol in the high byte. -/
def entryVal (code s : Nat) : Nat := code + 256 * s

/-- Element `i` of the list that repeats each element `n` times. -/
theorem flatMap_replicate_getElem? {α β : Type _} (f : α → β) (n : Nat) (hn : 0 < n) (l : List α)
    (i : Nat) :
    (l.flatMap fun s => List.replicate n (f s))[i]? =
      if i < n * l.length then (l[i / n]?).map f else none := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.getElem?_append, List.length_replicate]
    by_cases hi : i < n
    · rw [if_pos hi, List.getElem?_replicate, if_pos hi,
        if_pos (show i < n * (a :: l).length by simp [Nat.mul_succ]; omega), Nat.div_eq_of_lt hi]
      simp
    · rw [if_neg hi, ih, Nat.div_eq_sub_div hn (show n ≤ i by omega)]
      simp only [List.getElem?_cons_succ, List.length_cons, Nat.mul_succ]
      by_cases h : i - n < n * l.length
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]

/-- A table entry, as `runs` and `long_runs` build it: `code | u16::from(symbol) << 8`. -/
theorem entry_or (code : Std.U16) (hc : code.val < 256) (s : Std.U8) (i3 : Std.U16)
    (i3_post : i3.val = (core.convert.num.FromU16U8.from s).val <<< 8 % U16.size) :
    (code ||| i3).val = entryVal code.val s.val := by
  have hs := s.hBounds
  have h16 : U16.size = 65536 := by simp [U16.size, U16.numBits]
  have hsv : (core.convert.num.FromU16U8.from s).val = s.val := fromU16U8_val s
  rw [hsv, h16] at i3_post
  have h8 : s.val <<< 8 = s.val * 256 := by rw [Nat.shiftLeft_eq]
  have hlt : s.val < 256 := by simpa [U8.size, U8.numBits] using hs
  rw [h8, Nat.mod_eq_of_lt (by omega)] at i3_post
  rw [UScalar.val_or, i3_post, Nat.lor_comm, ← h8, ← Nat.shiftLeft_add_eq_or_of_lt (by simpa using hc)]
  simp only [entryVal, h8]
  omega

/-- The runs loop writes run `k` and up, each `N` copies of its symbol's entry. -/
theorem runs_loop_spec {N : Std.Usize} (symbols : Slice Std.U8) (code : Std.U16) (hc : code.val < 256)
    (runs1 : Slice (Std.Array Std.U16 N)) (hl : runs1.length = symbols.length) (k : Std.Usize)
    (hk : k.val ≤ symbols.length)
    (hdone : ∀ i < k.val, (runs1.val[i]?).map (fun a => a.val.map (·.val)) =
      (symbols.val[i]?).map fun s => List.replicate N.val (entryVal code.val s.val)) :
    runs_loop symbols code runs1 k ⦃ r =>
      r.val.map (fun a => a.val.map (·.val)) =
        symbols.val.map fun s => List.replicate N.val (entryVal code.val s.val) ⦄ := by
  unfold runs_loop
  refine loop_run _ (fun x : Slice (Std.Array Std.U16 N) × Std.Usize => symbols.length - x.2.val)
    (fun x : Slice (Std.Array Std.U16 N) × Std.Usize => x.1.length = symbols.length ∧
      x.2.val ≤ symbols.length ∧
      ∀ i < x.2.val, (x.1.val[i]?).map (fun a => a.val.map (·.val)) =
        (symbols.val[i]?).map fun s => List.replicate N.val (entryVal code.val s.val))
    (fun _ (r : Slice (Std.Array Std.U16 N)) => r.val.map (fun a => a.val.map (·.val)) =
        symbols.val.map fun s => List.replicate N.val (entryVal code.val s.val))
    ?_ (runs1, k) ⟨hl, hk, hdone⟩
  rintro ⟨r, k⟩ ⟨hr, hk, hd⟩
  dsimp only at hr hk hd ⊢
  unfold runs_loop.body
  simp only [lift, bind_ok]
  split
  · rename_i hlt
    step*
    have he := entry_or code hc _ i3 i3_post
    simp only [Steps]
    refine ⟨⟨by simp_all, by scalar_tac, fun i hi => ?_⟩, by scalar_tac, fun _ h => h⟩
    rw [s_post, Slice.set_val_eq]
    by_cases hik : i = k.val
    · subst hik
      rw [List.getElem?_set_self (by scalar_tac), List.getElem?_eq_getElem (by scalar_tac)]
      simp only [Option.map_some, Array.repeat_val, List.map_replicate, he, i1_post]
    · rw [List.getElem?_set_ne (Ne.symm hik)]
      exact hd i (by scalar_tac)
  · rename_i hge
    simp only [Steps, WP.spec_ok]
    have hk' : k.val = symbols.length := by scalar_tac
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map, List.getElem?_map]
    by_cases hi : i < symbols.length
    · exact hd i (by omega)
    · have h1 : r.val.length = symbols.val.length := hr
      have h2 : ¬ i < symbols.val.length := hi
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      rfl

theorem flatMap_vals {N : Std.Usize} (l : List (Std.Array Std.U16 N)) :
    (l.flatMap (·.val)).map (·.val) = (l.map fun a => a.val.map (·.val)).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.map_append, ih, List.map_cons, List.flatten_cons]

/-- `runs::<N>` fills a region of `N` entries a symbol with each symbol's entry. -/
theorem runs_spec (N : Std.Usize) (hN : 0 < N.val) (region : Slice Std.U16) (symbols : Slice Std.U8)
    (code : Std.U16) (hc : code.val < 256) (hl : region.length = N.val * symbols.length) :
    runs N region symbols code ⦃ r =>
      r.val.map (·.val) = symbols.val.flatMap fun s => List.replicate N.val (entryVal code.val s.val) ⦄ := by
  unfold runs
  simp only [core.slice.Slice.as_chunks_mut, core.slice.Slice.as_chunks, dif_pos hN, bind_ok]
  have hlen : region.val.length = N.val * symbols.val.length := hl
  have hdiv : region.val.length / N.val = symbols.val.length := by
    rw [hlen, Nat.mul_div_cancel_left _ hN]
  have hrest : region.val.length / N.val * N.val = region.val.length := by
    rw [hdiv, hlen, Nat.mul_comm]
  have hlen' := hlen
  have e1 : ∀ h, (Slice.from (List.drop (region.val.length / N.val * N.val) region.val) h).val = [] := by
    intro h; rw [Slice.from_val, hrest, List.drop_length]
  have e2 : ∀ h, (Slice.from (chunksOf N hN region.val) h).val.length = symbols.val.length := by
    intro h; rw [Slice.from_val, chunksOf_length, hdiv]
  step
  have hr : r = true := by simpa only [Slice.length, e1, List.length_nil, eq_iff_iff, iff_true] using r_post
  step
  step
  have hloop := runs_loop_spec symbols code hc (Slice.from (chunksOf N hN region.val)
    (by rw [chunksOf_length]; exact le_trans (Nat.div_le_self _ _) region.property))
    (e2 _) 0#usize (by simp) (fun i hi => absurd hi (by simp))
  step
  have hfl : (runs2.val.flatMap (·.val)).map (·.val) =
      symbols.val.flatMap fun s => List.replicate N.val (entryVal code.val s.val) := by
    rw [flatMap_vals, runs2_post, List.flatMap_def]
  have hfl_len : (runs2.val.flatMap (·.val)).length = region.val.length := by
    rw [← List.length_map (f := (·.val)), hfl, List.length_flatMap]
    simp [hlen, List.sum_replicate, Nat.mul_comm]
  rw [dif_pos (by rw [List.length_append, e1, hfl_len]; simp)]
  simp only [Slice.from_val, e1, List.append_nil, hfl]

/-- The long-runs loop writes runs `k` and up, each `run` copies of its symbol's entry. -/
theorem long_runs_loop_spec (symbols : Slice Std.U8) (code : Std.U16) (hc : code.val < 256)
    (run : Std.Usize) (hrun : 0 < run.val) (runs1 : Std.Usize)
    (hr1 : runs1.val = symbols.length) (region : Slice Std.U16)
    (hl : region.length = run.val * symbols.length) (k : Std.Usize) (hk : k.val ≤ symbols.length)
    (hdone : ∀ i < k.val * run.val, (region.val[i]?).map (·.val) =
      (symbols.val.flatMap fun s => List.replicate run.val (entryVal code.val s.val))[i]?) :
    long_runs_loop region symbols code run runs1 k ⦃ r =>
      r.val.map (·.val) = symbols.val.flatMap fun s => List.replicate run.val (entryVal code.val s.val) ⦄ := by
  unfold long_runs_loop
  refine loop_run _ (fun x : Slice Std.U16 × Std.Usize => symbols.length - x.2.val)
    (fun x : Slice Std.U16 × Std.Usize => x.1.length = run.val * symbols.length ∧
      x.2.val ≤ symbols.length ∧
      ∀ i < x.2.val * run.val, (x.1.val[i]?).map (·.val) =
        (symbols.val.flatMap fun s => List.replicate run.val (entryVal code.val s.val))[i]?)
    (fun _ (r : Slice Std.U16) => r.val.map (·.val) =
        symbols.val.flatMap fun s => List.replicate run.val (entryVal code.val s.val))
    ?_ (region, k) ⟨hl, hk, hdone⟩
  rintro ⟨r, k⟩ ⟨hr, hk, hd⟩
  dsimp only at hr hk hd ⊢
  unfold long_runs_loop.body
  simp only [lift, bind_ok]
  split
  · rename_i hlt
    have hkl : k.val < symbols.length := by scalar_tac
    have hmul : (k.val + 1) * run.val ≤ run.val * symbols.length := by
      rw [Nat.mul_comm run.val]; exact Nat.mul_le_mul_right _ (by omega)
    step*
    have he := entry_or code hc _ i5 i5_post
    simp only [Steps]
    refine ⟨⟨by rw [s_post2, Slice.setSlice!_length]; exact hr, by scalar_tac, fun j hj => ?_⟩,
      by scalar_tac, fun _ h => h⟩
    rw [s_post2, Slice.setSlice!_val]
    have hsl : s.length = run.val := by
      rw [s_post1, i2_post, i_post, i1_post, Nat.add_mul, Nat.one_mul]; omega
    have hrlen : r.val.length = run.val * symbols.val.length := hr
    have hA : (k.val + 1) * run.val = k.val * run.val + run.val := Nat.succ_mul _ _
    have hB : run.val * symbols.val.length = symbols.val.length * run.val := Nat.mul_comm _ _
    have hmul' : k.val * run.val + run.val ≤ run.val * symbols.val.length := by
      rw [← hA]; exact hmul
    rw [i1_post] at hj
    by_cases hjk : j < k.val * run.val
    · rw [List.setSlice!_getElem?_prefix _ _ _ _ (by rw [i_post]; exact hjk)]
      exact hd j hjk
    · have hj2 : j < k.val * run.val + run.val := by rw [Nat.add_mul, Nat.one_mul] at hj; exact hj
      rw [List.setSlice!_getElem?_middle _ _ _ _ ⟨by rw [i_post]; omega,
          by rw [i_post, ← Slice.length, s1_post, hsl]; omega,
          by rw [hrlen]; omega⟩]
      rw [s1_post1, List.getElem?_replicate, if_pos (by rw [i_post, hsl]; omega),
        flatMap_replicate_getElem? _ _ hrun, if_pos (by omega)]
      have hdiv : j / run.val = k.val := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [hdiv, List.getElem?_eq_getElem (by simp only [Slice.length] at hkl; exact hkl)]
      simp only [Option.map_some, he, i3_post]
  · rename_i hge
    simp only [Steps, WP.spec_ok]
    have hk' : k.val = symbols.length := by scalar_tac
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map]
    by_cases hi : i < k.val * run.val
    · exact hd i hi
    · have h1 : r.val.length = run.val * symbols.val.length := hr
      have h2 : ¬ i < run.val * symbols.val.length := by
        rw [hk'] at hi; simp only [Slice.length] at hi; rw [Nat.mul_comm]; exact hi
      rw [List.getElem?_eq_none (by omega), flatMap_replicate_getElem? _ _ hrun, if_neg h2]
      rfl

/-- `long_runs` fills a region of `run` entries a symbol with each symbol's entry. -/
theorem long_runs_spec (region : Slice Std.U16) (symbols : Slice Std.U8) (code : Std.U16)
    (hc : code.val < 256) (run : Std.Usize) (hrun : 0 < run.val)
    (hl : region.length = run.val * symbols.length) :
    long_runs region symbols code run ⦃ r =>
      r.val.map (·.val) = symbols.val.flatMap fun s => List.replicate run.val (entryVal code.val s.val) ⦄ := by
  unfold long_runs
  have hcd := Usize.checked_div_bv_spec (Slice.len region) run
  split at hcd
  · rename_i z hz
    obtain ⟨_, hzv, _⟩ := hcd
    simp only [lift, bind_ok, hz, core.option.Option.unwrap_or_some]
    have hzl : z.val = symbols.length := by
      rw [hzv, Slice.len_val, hl, Nat.mul_div_cancel_left _ hrun]
    apply long_runs_loop_spec symbols code hc run hrun _ _ region hl 0#usize (by simp)
      (fun i hi => absurd hi (by simp))
    have := core.cmp.impls.OrdUsize.min_val z (Slice.len symbols)
    rw [Slice.len_val, hzl, Nat.min_self] at this
    exact this
  · omega

/-- Writing `s` over `l` at `i`, then reading as far as its end. -/
theorem take_setSlice! {α : Type _} (l s : List α) (i : Nat) (h : i + s.length ≤ l.length) :
    (l.setSlice! i s).take (i + s.length) = l.take i ++ s := by
  simp only [List.setSlice!]
  rw [Nat.min_eq_left (show s.length ≤ l.length - i by omega), List.take_of_length_le (le_refl _)]
  exact List.take_left' (by simp; omega)

/-- The table `spread_codes` writes for the first `n` weights: weight `i + 1`'s symbols, each over
`2^(i + 11 - bits)` entries, with code length `bits - i`. -/
def tbl (bits : Nat) (syms : Nat → List Nat) (n : Nat) : List Nat :=
  (List.range n).flatMap fun i =>
    (syms (i + 1)).flatMap fun s => List.replicate (2 ^ (i + (11 - bits))) (entryVal (bits - i) s)

theorem tbl_succ (bits : Nat) (syms : Nat → List Nat) (n : Nat) :
    tbl bits syms (n + 1) = tbl bits syms n ++
      (syms (n + 1)).flatMap fun s => List.replicate (2 ^ (n + (11 - bits))) (entryVal (bits - n) s) := by
  simp [tbl, List.range_succ, List.flatMap_append]

theorem tbl_piece_length (bits : Nat) (syms : Nat → List Nat) (n : Nat) :
    ((syms (n + 1)).flatMap fun s => List.replicate (2 ^ (n + (11 - bits))) (entryVal (bits - n) s)).length =
      (syms (n + 1)).length * 2 ^ (n + (11 - bits)) := by
  rw [List.length_flatMap]
  simp [List.sum_replicate, Nat.mul_comm]

theorem tbl_length_mono (bits : Nat) (syms : Nat → List Nat) (n m : Nat) (h : n ≤ m) :
    (tbl bits syms n).length ≤ (tbl bits syms m).length := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih => rw [← Nat.add_assoc, tbl_succ, List.length_append]; omega

/-- What `spread_codes` reads: the symbols of each weight `w` from 1 to `bits`, between
`starts[w]` and `starts[w + 1]` of `sorted`. -/
def Slices (sorted : Std.Array Std.U8 256#usize) (starts : Std.Array Std.Usize 13#usize)
    (bits : Nat) (syms : Nat → List Nat) : Prop :=
  ∀ w, 1 ≤ w → w ≤ bits → startOf starts w ≤ startOf starts (w + 1) ∧
    startOf starts (w + 1) ≤ 256 ∧
    ((sorted.val.map (·.val)).drop (startOf starts w)).take
      (startOf starts (w + 1) - startOf starts w) = syms w

/-- The lengths `spread_codes` has counted after `n` weights: `lengths[bits - i]` holds the count
of weight `i + 1`, for `i < n`. -/
def Counted' (bits : Nat) (syms : Nat → List Nat) (n : Nat) (l0 l : Std.Array Std.U16 12#usize) : Prop :=
  ∀ c < 12, (l.val[c]?).map (·.val) =
    if bits - n < c ∧ c ≤ bits then some (syms (bits + 1 - c)).length else (l0.val[c]?).map (·.val)

set_option maxHeartbeats 2000000 in
/-- The spreading loop. -/
theorem spread_loop_spec (sorted : Std.Array Std.U8 256#usize) (starts : Std.Array Std.Usize 13#usize)
    (bits scale : Std.U32) (hb : 1 ≤ bits.val ∧ bits.val ≤ 11) (hs : scale.val = 11 - bits.val)
    (syms : Nat → List Nat) (hsl : Slices sorted starts bits.val syms)
    (hfit : (tbl bits.val syms bits.val).length ≤ 2048)
    (self : Huffman) (at' : Std.Usize) (weight : Std.U32)
    (hw : 1 ≤ weight.val ∧ weight.val ≤ bits.val + 1)
    (hat : at'.val = (tbl bits.val syms (weight.val - 1)).length)
    (he : (self.entries.val.map (·.val)).take at'.val = tbl bits.val syms (weight.val - 1))
    (l0 : Std.Array Std.U16 12#usize) (hl : Counted' bits.val syms (weight.val - 1) l0 self.lengths) :
    Huffman.spread_codes_loop self sorted starts bits scale at' weight ⦃ r =>
      r.1.val = (tbl bits.val syms bits.val).length ∧
      (r.2.entries.val.map (·.val)).take r.1.val = tbl bits.val syms bits.val ∧
      Counted' bits.val syms bits.val l0 r.2.lengths ∧
      r.2.pairs = self.pairs ∧ r.2.paired = self.paired ∧ r.2.longest = self.longest ⦄ := by
  unfold Huffman.spread_codes_loop
  refine loop_run _ (fun x : Huffman × Std.Usize × Std.U32 => bits.val + 1 - x.2.2.val)
    (fun x : Huffman × Std.Usize × Std.U32 => 1 ≤ x.2.2.val ∧ x.2.2.val ≤ bits.val + 1 ∧
      x.2.1.val = (tbl bits.val syms (x.2.2.val - 1)).length ∧
      (x.1.entries.val.map (·.val)).take x.2.1.val = tbl bits.val syms (x.2.2.val - 1) ∧
      Counted' bits.val syms (x.2.2.val - 1) l0 x.1.lengths ∧
      x.1.pairs = self.pairs ∧ x.1.paired = self.paired ∧ x.1.longest = self.longest)
    (fun _ (r : Std.Usize × Huffman) => r.1.val = (tbl bits.val syms bits.val).length ∧
      (r.2.entries.val.map (·.val)).take r.1.val = tbl bits.val syms bits.val ∧
      Counted' bits.val syms bits.val l0 r.2.lengths ∧
      r.2.pairs = self.pairs ∧ r.2.paired = self.paired ∧ r.2.longest = self.longest)
    ?_ (self, at', weight) ⟨hw.1, hw.2, hat, he, hl, rfl, rfl, rfl⟩
  rintro ⟨h, pos, w⟩ ⟨hw1, hw2, ha, hent, hlen, hp1, hp2, hp3⟩
  dsimp only at hw1 hw2 ha hent hlen hp1 hp2 hp3 ⊢
  unfold Huffman.spread_codes_loop.body
  simp only [lift, bind_ok]
  split
  · rename_i hle
    have hwb : w.val ≤ bits.val := by scalar_tac
    obtain ⟨hs1, hs2, hs3⟩ := hsl w.val hw1 hwb
    have hcw : (UScalar.cast .Usize w).val = w.val := by
      rw [UScalar.cast_val_eq]; have := usize_bits_ge32; exact Nat.mod_eq_of_lt (by omega)
    have hnb : 32 ≤ System.Platform.numBits := by
      rcases System.Platform.numBits_eq with h | h <;> omega
    have hsv : ∀ x : Std.Usize, ∀ hx : x.val < 13,
        (starts.val[x.val]'(by simp; omega)).val = startOf starts x.val := by
      intro x hx; simp [startOf, List.getElem?_eq_getElem (show x.val < starts.val.length by simp; omega)]
    simp only [u16_try_from_u32, u16_try_from_usize]
    step
    step
    step
    have hi1 : i1.val = startOf starts w.val := by rw [i1_post, hsv _ (by omega), hcw]
    have hi4 : i4.val = startOf starts (w.val + 1) := by
      rw [i4_post, hsv _ (by scalar_tac), i3_post, hcw]
    step*
    have hsyms : symbols.val.map (·.val) = syms w.val := by
      rw [symbols_post, ← hs3, hi1, hi4, List.slice, Array.val_to_slice, List.map_take, List.map_drop]
    have hslen : symbols.length = (syms w.val).length := by
      rw [← hsyms, List.length_map]
    have hi8 : i8.val = bits.val + 1 - w.val := by rw [i8_post, i7_post]
    have hpow : 2 ^ (w.val - 1 + (11 - bits.val)) ≤ 2048 := by
      calc 2 ^ (w.val - 1 + (11 - bits.val)) ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2048 := by norm_num
    have hrun : run.val = 2 ^ (w.val - 1 + (11 - bits.val)) := by
      have hsz : (2 : Nat) ^ 32 ≤ Usize.size := usize_ge32
      have h1 : 2 ^ (w.val - 1) ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [run_post, i6_post, i5_post, hs, Nat.one_shiftLeft]
      rw [Nat.mod_eq_of_lt (show 2 ^ (w.val - 1) < Usize.size by omega)]
      rw [Nat.shiftLeft_eq, ← Nat.pow_add, Nat.mod_eq_of_lt (by omega)]
    simp only [show i8.val ≤ 65535 by omega, ite_true, core.result.Result.expect, bind_ok,
      show symbols.len.val ≤ 65535 by rw [Slice.len_val]; scalar_tac]
    have hcode : (UScalar.cast .U16 i8).val = bits.val + 1 - w.val := by
      rw [UScalar.cast_val_eq, hi8]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    have hcodeu : (core.convert.num.FromUsizeU16.from (UScalar.cast .U16 i8)).val = bits.val + 1 - w.val := by
      rw [fromUsizeU16_val, hcode]
    have hcnt : (UScalar.cast .U16 symbols.len).val = (syms w.val).length := by
      rw [UScalar.cast_val_eq, Slice.len_val, hslen]
      exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; rw [← hslen]; scalar_tac)
    have htw := tbl_succ bits.val syms (w.val - 1)
    rw [Nat.sub_add_cancel hw1] at htw
    have hpl := tbl_piece_length bits.val syms (w.val - 1)
    rw [Nat.sub_add_cancel hw1] at hpl
    have hmono := tbl_length_mono bits.val syms w.val bits.val hwb
    have hend : pos.val + (syms w.val).length * 2 ^ (w.val - 1 + (11 - bits.val)) =
        (tbl bits.val syms w.val).length := by
      rw [htw, List.length_append, hpl, ha]
    have hlr : symbols.len.val * run.val = (syms w.val).length * 2 ^ (w.val - 1 + (11 - bits.val)) := by
      rw [Slice.len_val, hslen, hrun]
    have hle2048 : pos.val + symbols.len.val * run.val ≤ 2048 := by omega
    step*
    have hreg : region.length = run.val * symbols.length := by
      rw [region_post1, end_post, i13_post, Slice.len_val]
      simp only [Slice.length]; rw [Nat.mul_comm]; omega
    have hc256 : (UScalar.cast .U16 i8).val < 256 := by rw [hcode]; omega
    have hpos : 0 < run.val := by rw [hrun]; exact Nat.pow_pos (by norm_num)
    split
    rename_i h1
    have hs := runs_spec 1#usize (by decide) region symbols _ hc256 (by rw [hreg, h1]; rfl)
    rw [show (1#usize : Std.Usize).val = run.val by rw [h1]; rfl, hcode] at hs
    apply WP.spec_bind hs
    rotate_left
    rename_i h1
    have hs := runs_spec 2#usize (by decide) region symbols _ hc256 (by rw [hreg, h1]; rfl)
    rw [show (2#usize : Std.Usize).val = run.val by rw [h1]; rfl, hcode] at hs
    apply WP.spec_bind hs
    rotate_left
    rename_i h1
    have hs := runs_spec 4#usize (by decide) region symbols _ hc256 (by rw [hreg, h1]; rfl)
    rw [show (4#usize : Std.Usize).val = run.val by rw [h1]; rfl, hcode] at hs
    apply WP.spec_bind hs
    rotate_left
    rename_i h1
    have hs := runs_spec 8#usize (by decide) region symbols _ hc256 (by rw [hreg, h1]; rfl)
    rw [show (8#usize : Std.Usize).val = run.val by rw [h1]; rfl, hcode] at hs
    apply WP.spec_bind hs
    rotate_left
    have hs := long_runs_spec region symbols _ hc256 run hpos hreg
    rw [hcode] at hs
    apply WP.spec_bind hs
    all_goals
      intro region1 hr1
      step*
      have hpiece : region1.val.map (·.val) =
          (syms w.val).flatMap fun s => List.replicate (2 ^ (w.val - 1 + (11 - bits.val)))
            (entryVal (bits.val - (w.val - 1)) s) := by
        have e : bits.val + 1 - w.val = bits.val - (w.val - 1) := by omega
        rw [hr1, ← hsyms, List.flatMap_map]
        simp only [hrun, e]
      have hr1len : region1.val.length = (syms w.val).length * 2 ^ (w.val - 1 + (11 - bits.val)) := by
        rw [← List.length_map (f := (·.val)), hpiece, ← hpl]
      have hendv : «end».val = (tbl bits.val syms w.val).length := by
        rw [end_post, i13_post, hlr, hend]
      have hw' : weight1.val - 1 = w.val := by rw [weight1_post, Nat.add_sub_cancel]
      simp only [Steps]
      refine ⟨⟨by scalar_tac, by scalar_tac, ?_, ?_, ?_, hp1, hp2, hp3⟩, by scalar_tac, fun _ h => h⟩
      · rw [hw', hendv]
      · rw [hw', region_post2, List.map_setSlice!]
        have hlen2 : (h.entries.val.map (·.val)).length = 2048 := by simp
        have hsl2 : pos.val + (region1.val.map (·.val)).length = «end».val := by
          rw [List.length_map, hr1len, hend, hendv]
        rw [← hsl2, take_setSlice! _ _ _ (by rw [hsl2, hlen2, hendv]; omega), hent, hpiece, htw]
      · intro c hc
        rw [hw', a_post, Array.set_val_eq, hcodeu]
        by_cases hcc : c = bits.val + 1 - w.val
        · subst hcc
          rw [List.getElem?_set_self (by simp; omega), if_pos (by omega)]
          simp only [Option.map_some, hcnt, Nat.sub_sub_self (show w.val ≤ bits.val + 1 by omega)]
        · rw [List.getElem?_set_ne (Ne.symm hcc), hlen c hc]
          by_cases hin : bits.val - (w.val - 1) < c ∧ c ≤ bits.val
          · rw [if_pos hin, if_pos (by omega)]
          · rw [if_neg hin, if_neg (by omega)]

  · rename_i hgt
    simp only [Steps, WP.spec_ok]
    have : w.val = bits.val + 1 := by scalar_tac
    rw [this, Nat.add_sub_cancel] at ha hent hlen
    exact ⟨ha, hent, hlen, hp1, hp2, hp3⟩

/-- `spread_codes` writes the table of weights 1 to `bits` and counts each weight's symbols in
`lengths[bits + 1 - weight]`; it returns where the table ends. -/
theorem spread_codes_spec (self : Huffman) (sorted : Std.Array Std.U8 256#usize)
    (starts : Std.Array Std.Usize 13#usize) (bits : Std.U32) (hb : 1 ≤ bits.val ∧ bits.val ≤ 11)
    (syms : Nat → List Nat) (hsl : Slices sorted starts bits.val syms)
    (hfit : (tbl bits.val syms bits.val).length ≤ 2048) :
    Huffman.spread_codes self sorted starts bits ⦃ r =>
      r.1.val = (tbl bits.val syms bits.val).length ∧
      (r.2.entries.val.map (·.val)).take r.1.val = tbl bits.val syms bits.val ∧
      Counted' bits.val syms bits.val self.lengths r.2.lengths ∧
      r.2.pairs = self.pairs ∧ r.2.paired = self.paired ∧ r.2.longest = self.longest ⦄ := by
  unfold Huffman.spread_codes
  have hbits : HUFFMAN_BITS.val = 11 := by unfold HUFFMAN_BITS; rfl
  step
  exact spread_loop_spec sorted starts bits scale hb (by rw [scale_post, hbits]) syms hsl hfit self
    0#usize 1#u32 (by simp) (by simp [tbl]) (by simp [tbl])
    self.lengths (fun c _ => by
      have h1 : (1#u32 : Std.U32).val = 1 := rfl
      rw [h1, Nat.sub_self, Nat.sub_zero, if_neg (by omega)])

end zstd_decoder
