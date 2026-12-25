/-
`build`, `Codes::{default, repeated, read}` and `table` (src/lib.rs) against RFC 8878: the FSE
decoding table of section 4.1.1 for each of the four modes of section 3.1.1.3.2.1 (Predefined_Mode,
RLE_Mode, FSE_Compressed_Mode, Repeat_Mode). A cell packs its code's value word (Baseline and
Number_of_Bits of section 3.1.1.3.2.1.1) with the state's Baseline plus the table's first state and
the state's Number_of_Bits.
-/
module
public import ZstdDecoder.Proofs.FseWeights
public import ZstdDecoder.Proofs.Quads
public import ZstdDecoder.Proofs.Header
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
open zstd_decoder.spec

namespace zstd_decoder

theorem u64_byte0 (x : Std.U64) : ((core.num.U64.to_le_bytes x).val[0]!).val = x.val % 256 := by
  have h : (core.num.U64.to_le_bytes x).val = x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8) := by
    have := core.num.U64.to_le_bytes.step_spec x
    simpa [lift, WP.spec_ok] using this
  rw [h, BitVec.toLEBytes, if_pos (by omega)]
  simp only [List.map_cons, List.getElem!_cons_zero]
  show BitVec.toNat _ = _
  simp

theorem clz_val (a : Std.U32) (h : 1 ≤ a.val) :
    (core.num.U32.leading_zeros a).val = 31 - Nat.log2 a.val := by
  have hlt := a.hBounds
  have hne : a.bv ≠ 0 := by
    intro h0; have : a.val = 0 := by simp [UScalar.val, h0]
    omega
  have hl : Nat.log2 a.val < 32 := by
    have : a.val < 2 ^ 32 := by scalar_tac
    rw [Nat.log2_lt (by omega)]; exact this
  simp only [core.num.U32.leading_zeros, BitVec.leadingZeros, if_neg hne]
  show (BitVec.ofNat 32 _).toNat = _
  rw [BitVec.toNat_ofNat, ← Nat.log2_eq_log_two]
  have : a.bv.toNat = a.val := rfl
  rw [this, Nat.mod_eq_of_lt (by omega)]
  omega

theorem or_disjoint (a b n : Nat) (ha : a < 2 ^ n) (hb : b % 2 ^ n = 0) : a ||| b = a + b := by
  obtain ⟨q, rfl⟩ : ∃ q, b = 2 ^ n * q := ⟨b / 2 ^ n, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hb)).symm⟩
  rw [Nat.lor_comm, show 2 ^ n * q = q <<< n by rw [Nat.shiftLeft_eq, Nat.mul_comm],
    ← Nat.shiftLeft_add_eq_or_of_lt ha]
  omega

/-- A cell's word: the code's value in the low half and top byte, then the state and bits. -/
theorem pack_or (lo s b ex : Nat) (hlo : lo < 2 ^ 32) (hs : s < 2 ^ 16) (hb : b < 2 ^ 8) :
    ((lo + 2 ^ 56 * ex) ||| s * 2 ^ 32) ||| b * 2 ^ 48 = lo + 2 ^ 32 * s + 2 ^ 48 * b + 2 ^ 56 * ex := by
  have e1 : lo + 2 ^ 56 * ex = lo ||| 2 ^ 56 * ex :=
    (or_disjoint _ _ 32 hlo (by rw [show 2 ^ 56 * ex = 2 ^ 32 * (2 ^ 24 * ex) by ring]; simp)).symm
  have e2 : s * 2 ^ 32 ||| 2 ^ 56 * ex = s * 2 ^ 32 + 2 ^ 56 * ex :=
    or_disjoint _ _ 56 (by omega) (by simp)
  have e3 : lo ||| (s * 2 ^ 32 + 2 ^ 56 * ex) = lo + (s * 2 ^ 32 + 2 ^ 56 * ex) :=
    or_disjoint _ _ 32 hlo (by
      rw [show s * 2 ^ 32 + 2 ^ 56 * ex = 2 ^ 32 * (s + 2 ^ 24 * ex) by ring]; simp)
  have e4 : lo + s * 2 ^ 32 + 2 ^ 56 * ex = (lo + s * 2 ^ 32) ||| 2 ^ 56 * ex :=
    (or_disjoint _ _ 48 (by omega) (by
      rw [show 2 ^ 56 * ex = 2 ^ 48 * (2 ^ 8 * ex) by ring]; simp)).symm
  have e5 : b * 2 ^ 48 ||| 2 ^ 56 * ex = b * 2 ^ 48 + 2 ^ 56 * ex :=
    or_disjoint _ _ 56 (by omega) (by simp)
  have e6 : (lo + s * 2 ^ 32) ||| (b * 2 ^ 48 + 2 ^ 56 * ex) = lo + s * 2 ^ 32 + (b * 2 ^ 48 + 2 ^ 56 * ex) :=
    or_disjoint _ _ 48 (by omega) (by
      rw [show b * 2 ^ 48 + 2 ^ 56 * ex = 2 ^ 48 * (b + 2 ^ 8 * ex) by ring]; simp)
  calc ((lo + 2 ^ 56 * ex) ||| s * 2 ^ 32) ||| b * 2 ^ 48
      = ((lo ||| 2 ^ 56 * ex) ||| s * 2 ^ 32) ||| b * 2 ^ 48 := by rw [e1]
    _ = (lo ||| (s * 2 ^ 32 ||| 2 ^ 56 * ex)) ||| b * 2 ^ 48 := by
        rw [Nat.lor_assoc lo, Nat.lor_comm (2 ^ 56 * ex)]
    _ = (lo + s * 2 ^ 32 + 2 ^ 56 * ex) ||| b * 2 ^ 48 := by rw [e2, e3, Nat.add_assoc]
    _ = ((lo + s * 2 ^ 32) ||| 2 ^ 56 * ex) ||| b * 2 ^ 48 := by rw [e4]
    _ = (lo + s * 2 ^ 32) ||| (b * 2 ^ 48 ||| 2 ^ 56 * ex) := by
        rw [Nat.lor_assoc, Nat.lor_comm (2 ^ 56 * ex)]
    _ = _ := by rw [e5, e6]; ring

theorem take_getElem! {α : Type _} [Inhabited α] (l : List α) (n i : Nat) (h : i < n) :
    (l.take n)[i]! = l[i]! := by
  by_cases hi : i < l.length
  · rw [getElem!_pos (l.take n) i (by simp; omega), getElem!_pos l i hi, List.getElem_take]
  · rw [getElem!_neg (l.take n) i (by simp; omega), getElem!_neg l i hi]

theorem array_index_mut_to_spec {α : Type} {N : Std.Usize} (a : Std.Array α N) (n : Std.Usize)
    (h : n.val ≤ N.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice α)) a { «end» := n } ⦃ s back =>
      s.val = a.val.take n.val ∧ ∀ o, (back o).val = a.val.setSlice! 0 o.val ⦄ := by
  have hts : a.to_slice.val = a.val := by simp [Array.to_slice]
  have hal : a.val.length = N.val := a.property
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice]
  step with index_mut_to_spec a.to_slice n (by simp only [Slice.length, hts]; omega) as ⟨t, ht, hbk⟩
  try simp only [WP.spec_ok]
  refine ⟨by rw [ht, hts], fun o => ?_⟩
  rw [Array.from_slice_val _ _ (by rw [hbk, List.length_setSlice!, hts, hal]), hbk, hts]

/-- Section 4.1.1's decoding table cell `i` as `build` packs it: the code's value word
(Baseline of the code in the low half, its extra bits in the top byte), the cell's state
Baseline plus the table's `first` at bit 32, and its Number_of_Bits at bit 48. -/
def cellWord (words : Std.Array Std.U64 64#usize) (first log : Nat) (counts : List Int) (i : Nat) :
    Nat :=
  (words.val[stateSym log counts i]!).val + 2 ^ 32 * (stateBase log counts i + first) +
    2 ^ 48 * stateBits log counts i

/-- A code value word leaves bits 32 to 55 clear. -/
def WordsOk (words : Std.Array Std.U64 64#usize) : Prop :=
  ∀ c < 64, ∃ lo ex, (words.val[c]!).val = lo + 2 ^ 56 * ex ∧ lo < 2 ^ 32

theorem build_loop_spec (words : Std.Array Std.U64 64#usize) (hw : WordsOk words)
    (next : Std.Array Std.U16 64#usize) (log first : Std.U32) (t : Slice Std.U64) (left : Std.Usize)
    (counts : List Int) (h4 : 4 ≤ log.val) (h9 : log.val ≤ 9) (hcl : counts.length ≤ 64)
    (hf : Fills log.val counts) (hv : ∀ c ∈ counts, -1 ≤ c) (hfirst : first.val + 512 ≤ 65536)
    (htl : t.length = 2 ^ log.val) (hleft : left.val ≤ t.length)
    (hnext : ∀ s < counts.length, (next.val[s]!).val =
      (counts.getD s 0).natAbs + ((spreadTable log.val counts).take (t.length - left.val)).count s)
    (hdone : ∀ i < t.length - left.val, (t.val[i]!).val = cellWord words first.val log.val counts i)
    (hrest : ∀ i, t.length - left.val ≤ i → i < t.length → (t.val[i]!).val = stateSym log.val counts i) :
    build_loop words next log first t left ⦃ r => r.length = t.length ∧
      ∀ i < 2 ^ log.val, (r.val[i]!).val = cellWord words first.val log.val counts i ⦄ := by
  have hL : 2 ^ log.val ≤ 512 := le_trans (Nat.pow_le_pow_right (by norm_num) h9) (by norm_num)
  have hnb : 32 ≤ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> omega
  unfold build_loop
  refine loop_run _ (fun x : Std.Array Std.U16 64#usize × Slice Std.U64 × Std.Usize => x.2.2.val)
    (fun x => x.2.1.length = t.length ∧ x.2.2.val ≤ t.length ∧
      (∀ s < counts.length, (x.1.val[s]!).val =
        (counts.getD s 0).natAbs + ((spreadTable log.val counts).take (t.length - x.2.2.val)).count s) ∧
      (∀ i < t.length - x.2.2.val, (x.2.1.val[i]!).val = cellWord words first.val log.val counts i) ∧
      (∀ i, t.length - x.2.2.val ≤ i → i < t.length → (x.2.1.val[i]!).val = stateSym log.val counts i))
    (fun _ (r : Slice Std.U64) => r.length = t.length ∧
      ∀ i < 2 ^ log.val, (r.val[i]!).val = cellWord words first.val log.val counts i)
    ?_ (next, t, left) ⟨rfl, hleft, hnext, hdone, hrest⟩
  rintro ⟨nx, tb, lf⟩ ⟨htb, hlf, hnx, hdn, hrs⟩
  dsimp only at htb hlf hnx hdn hrs ⊢
  unfold build_loop.body
  split
  · rename_i hpos
    have hpos' : 0 < lf.val := by scalar_tac
    have hlen : (Slice.len tb).val = t.length := by rw [Slice.len_val]; exact htb
    step as ⟨k, hk⟩
    rw [hlen] at hk
    have hkl : k.val < 2 ^ log.val := by omega
    obtain ⟨c1, c2, c3, c4, c5⟩ := cell_facts log.val h4 counts hf hv k.val hkl
    step as ⟨e, he⟩
    have htbl : tb.val.length = t.length := htb
    have hev : e.val = stateSym log.val counts k.val := by
      have := hrs k.val (by omega) (by omega)
      rw [he, ← getElem!_pos tb.val k.val (by omega), this]
    simp only [lift, bind_ok]
    step as ⟨b0, hb0⟩
    have hb0v : b0.val = stateSym log.val counts k.val := by
      rw [hb0, ← getElem!_pos _ 0 (by simp), u64_byte0, hev]; omega
    simp only [CODES]
    step as ⟨code, hcode⟩
    have hcv : code.val = stateSym log.val counts k.val := by
      rw [hcode, core.convert.num.FromUsizeU8.from_val_eq, hb0v]
      exact Nat.mod_eq_of_lt (by omega)
    have hc64 : code.val < 64 := by omega
    step as ⟨nv, hnv⟩
    have hnvv : nv.val = stateNext log.val counts k.val := by
      have := hnx code.val (by omega)
      rw [hnv, ← getElem!_pos nx.val _ (by simp; omega), this, hcv, c3,
        show t.length - lf.val = k.val by omega]; rfl
    have hn1 : 1 ≤ nv.val := by rw [hnvv]; unfold stateNext; omega
    have hn2 : nv.val < 2 ^ (log.val + 1) := by
      rw [hnvv]; unfold stateNext; rw [Nat.pow_succ]; omega
    obtain ⟨hlg, hlo, hhi⟩ := state_range log.val nv.val hn1 hn2
    have hn1024 : nv.val < 1024 := lt_of_lt_of_le hn2 (by
      calc 2 ^ (log.val + 1) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 1024 := by norm_num)
    have hafv : (core.convert.num.FromU32U16.from nv).val = nv.val :=
      core.convert.num.FromU32U16.from_val_eq nv
    step as ⟨n1, hn1v⟩
    step with Array.update_spec nx code n1 (by simp; omega) as ⟨nx1, hnx1⟩
    have hclz := clz_val (core.convert.num.FromU32U16.from nv) (by rw [hafv]; exact hn1)
    rw [hafv] at hclz
    step as ⟨i7, hi7⟩
    step as ⟨bits, hbits⟩
    have hbv : bits.val = stateBits log.val counts k.val := by
      rw [hbits, hclz, hi7]; unfold stateBits; rw [← hnvv]; omega
    have hb9 : bits.val ≤ 9 := by rw [hbits, hclz, hi7]; omega
    have hP : nv.val * 2 ^ bits.val < 2 ^ (log.val + 1) := by
      rw [hbv]; unfold stateBits; rw [← hnvv]
      have := hhi; have hB : 1 ≤ 2 ^ (log.val - Nat.log2 nv.val) := Nat.one_le_two_pow
      rw [Nat.pow_succ]
      generalize nv.val * 2 ^ (log.val - Nat.log2 nv.val) = P at this ⊢
      generalize 2 ^ (log.val - Nat.log2 nv.val) = B at this hB
      omega
    have hP1024 : 2 ^ (log.val + 1) ≤ 1024 :=
      le_trans (Nat.pow_le_pow_right (n := 2) (by norm_num) (show log.val + 1 ≤ 10 by omega))
        (by norm_num)
    step as ⟨i8, hi8, _⟩
    have hi8v : i8.val = nv.val * 2 ^ bits.val := by
      rw [hi8, hafv, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by
        simp [U32.size, U32.numBits]; omega)]
    step as ⟨i9, hi9, _⟩
    have hi9v : i9.val = 2 ^ log.val := by
      rw [hi9, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by
        simp [U32.size, U32.numBits]; omega)]
    have hbase : nv.val * 2 ^ bits.val - 2 ^ log.val = stateBase log.val counts k.val := by
      unfold stateBase; rw [← hnvv, ← hbv]
    have hbits' : bits.val = log.val - Nat.log2 nv.val := by rw [hbv]; unfold stateBits; rw [← hnvv]
    have hge : 2 ^ log.val ≤ nv.val * 2 ^ bits.val := by rw [hbits']; exact hlo
    step as ⟨i10, hi10⟩
    have hsb : i10.val = stateBase log.val counts k.val := by rw [hi10, hi8v, hi9v, hbase]
    have hs512 : i10.val < 512 := by rw [hi10, hi8v, hi9v]; omega
    step as ⟨st, hst⟩
    have hstv : st.val = stateBase log.val counts k.val + first.val := by rw [hst, hsb]
    step as ⟨w, hwv⟩
    have hwv' : w = words.val[stateSym log.val counts k.val]! := by
      rw [hwv, ← hcv]; exact (getElem!_pos words.val code.val (by simp; omega)).symm
    try simp only [lift, bind_ok]
    step as ⟨i13, hi13, _⟩
    step as ⟨i16, hi16, _⟩
    have hi13v : i13.val = st.val * 2 ^ 32 := by
      rw [hi13, core.convert.num.FromU64U32.from_val_eq, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by
        simp [U64.size, U64.numBits]; omega)]
      try norm_num
    have hi16v : i16.val = bits.val * 2 ^ 48 := by
      rw [hi16, core.convert.num.FromU64U32.from_val_eq, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by
        simp [U64.size, U64.numBits]; omega)]
      try norm_num
    obtain ⟨lo, ex, hwle, hlo32⟩ := hw code.val hc64
    rw [← hcv] at hwv'
    have hor : ((w ||| i13) ||| i16).val = cellWord words first.val log.val counts k.val := by
      rw [UScalar.val_or, UScalar.val_or, hi13v, hi16v, hwv', hwle,
        pack_or lo st.val bits.val ex hlo32 (by omega) (by omega)]
      unfold cellWord
      rw [← hcv, hwle, ← hstv, ← hbv]; ring
    step as ⟨tb1, htb1⟩
    step as ⟨lf1, hlf1⟩
    simp only [Steps, WP.spec_ok]
    have htb1l : tb1.val.length = t.length := by rw [htb1]; simp; omega
    refine ⟨⟨by simp only [Slice.length]; exact htb1l, by omega, ?_, ?_, ?_⟩, by omega, fun _ h => h⟩
    · intro s hs
      rw [hnx1, Array.set_val_eq, show t.length - lf1.val = k.val + 1 by omega,
        take_count_succ _ _ _ (by rw [table_length]; omega)]
      by_cases hss : s = code.val
      · subst hss
        rw [getElem!_set_eq_at _ _ _ (by simp; omega), hn1v, hnvv]
        have hT : (spreadTable log.val counts).getD k.val 0 = stateSym log.val counts k.val := rfl
        rw [if_pos (by rw [hT, hcv]), hcv]
        unfold stateNext; rw [c3]; omega
      · rw [getElem!_set_ne_at _ _ _ _ (Ne.symm hss), hnx s hs,
          show t.length - lf.val = k.val by omega,
          if_neg (by intro h; apply hss; rw [hcv]; exact h.symm)]
        rfl
    · intro i hi
      rw [htb1, Slice.set_val_eq]
      by_cases hik : i = k.val
      · subst hik; rw [getElem!_set_eq_at _ _ _ (by omega), hor]
      · rw [getElem!_set_ne_at _ _ _ _ (Ne.symm hik)]; exact hdn i (by omega)
    · intro i hi1 hi2
      rw [htb1, Slice.set_val_eq, getElem!_set_ne_at _ _ _ _ (by omega)]
      exact hrs i (by omega) hi2
  · rename_i hz
    have hz' : lf.val = 0 := by scalar_tac
    simp only [Steps, WP.spec_ok]
    refine ⟨htb, fun i hi => hdn i (by omega)⟩

/-- `build` against RFC 8878 section 4.1.1: `COUNTS` when the counts do not fill the table's
2^log cells; otherwise the first 2^log cells hold `cellWord` and the table's log is `log`. -/
theorem build_spec (words : Std.Array Std.U64 64#usize) (hw : WordsOk words) (codes : Std.Usize)
    (table : Std.Array Std.U64 512#usize) (table_bits : Option Std.U8) (first : Std.U16)
    (log : Std.U8) (counts : Slice Std.I16) (h4 : 4 ≤ log.val) (h9 : log.val ≤ 9)
    (hcc : counts.length ≤ codes.val) (hc64 : counts.length ≤ 64) (hv : ∀ c ∈ ints counts, -1 ≤ c)
    (hfirst : first.val + 512 ≤ 65536) :
    build (words, codes) table table_bits (first, log) counts ⦃ r =>
      (Fills log.val (ints counts) → r.1 = .Ok () ∧ r.2.2 = some log ∧
        ∀ i < 2 ^ log.val, (r.2.1.val[i]!).val = cellWord words first.val log.val (ints counts) i) ∧
      (¬ Fills log.val (ints counts) → r.1 = .Err COUNTS ∧ r.2.2 = table_bits) ⦄ := by
  have hL : 2 ^ log.val ≤ 512 := le_trans (Nat.pow_le_pow_right (by norm_num) h9) (by norm_num)
  have hnb : 32 ≤ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> omega
  have hcl : counts.length = (ints counts).length := by simp [ints, Slice.length]
  unfold build
  simp only [massert, CODES]
  have h1 : (Slice.len counts) ≤ codes := by
    show (Slice.len counts).val ≤ codes.val; rw [Slice.len_val]; exact hcc
  have h2 : (Slice.len counts) ≤ 64#usize := by
    show (Slice.len counts).val ≤ (64#usize : Std.Usize).val; rw [Slice.len_val]; exact hc64
  simp [h1, h2]
  rw [if_pos (by simp only [Slice.length] at hcc; exact hcc)]
  simp only [bind_ok]
  step as ⟨s, back, hs, hback⟩
  have hsl : s.val.length = 64 := by
    rw [hs]; have := (Array.repeat 64#usize 0#u16).property; exact this
  have hf : ∀ b : Std.U8, core.convert.FromU64U8.from b = ok (core.convert.num.FromU64U8.from b) :=
    fun _ => rfl
  apply WP.spec_bind (WP.spec_and
    (spread_spec core.marker.CopyU64 core.convert.FromU64U8 _ hf log counts table s h4 (by decide)
      (by simpa using hL) (by simp only [Slice.length] at hc64; omega)
      (by rw [hsl]; simp only [Slice.length] at hc64; omega))
    (spread_rfc core.marker.CopyU64 core.convert.FromU64U8 _ hf log counts table s h4 (by decide)
      (by simpa using hL) (by simp only [Slice.length] at hc64; omega)
      (by rw [hsl]; simp only [Slice.length] at hc64; omega) hv))
  rintro ⟨r, t2, s1⟩ ⟨hsp, hok, herr, hcell, hnext⟩
  obtain ⟨hnl, -, -, -⟩ := hsp
  dsimp only at hok herr hcell hnext hnl
  by_cases hF : Fills log.val (ints counts)
  · have hr : r = .Ok () := hok.mpr hF
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hlg : log.val < UScalarTy.Usize.numBits := by simp only [UScalarTy.numBits]; omega
    step as ⟨size, hsize, _⟩
    have hsv : size.val = 2 ^ log.val := by
      rw [hsize, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt]
      have := usize_ge32; omega
    simp only [lift, bind_ok]
    have ht2l : t2.val.length = 512 := t2.property
    step with array_index_mut_to_spec t2 size (by simp; omega) as ⟨t3, bk, ht3, hbk⟩
    have ht3l : t3.length = 2 ^ log.val := by
      simp only [Slice.length, ht3, List.length_take, ht2l, hsv]; omega
    have hs1 : s1.val.length = 64 := by rw [hnl, hsl]
    have hbs : (back s1).val = s1.val := by rw [hback]; exact Array.from_slice_val _ _ hs1
    have hlv : (core.convert.num.FromU32U8.from log).val = log.val :=
      core.convert.num.FromU32U8.from_val_eq log
    have hfv : (core.convert.num.FromU32U16.from first).val = first.val :=
      core.convert.num.FromU32U16.from_val_eq first
    have hleft : (Slice.len t3).val = t3.length := Slice.len_val t3
    apply WP.spec_bind (build_loop_spec words hw (back s1) (core.convert.num.FromU32U8.from log)
      (core.convert.num.FromU32U16.from first) t3 (Slice.len t3) (ints counts)
      (by rw [hlv]; exact h4) (by rw [hlv]; exact h9) (by rw [← hcl]; exact hc64)
      (by rw [hlv]; exact hF) hv (by rw [hfv]; exact hfirst) (by rw [hlv]; exact ht3l)
      (by rw [hleft]) ?_ ?_ ?_)
    · rintro t4 ⟨ht4l, ht4⟩
      simp only [WP.spec_ok]
      refine ⟨fun _ => ⟨trivial, trivial, fun i hi => ?_⟩, fun h => absurd hF h⟩
      rw [← List.getElem!_eq_getElem?_getD, hbk, List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by
        simp only [Slice.length] at ht4l ht3l; omega, by omega⟩, Nat.sub_zero]
      have := ht4 i (by rw [hlv]; exact hi)
      rw [hlv, hfv] at this; exact this
    · intro s hs
      have hs' : s < 64 := by have := hcl; simp only [Slice.length] at this hc64; omega
      rw [hleft, Nat.sub_self, List.take_zero, List.count_nil, Nat.add_zero, hbs,
        getElem!_pos s1.val s (by rw [hs1]; exact hs'),
        ← List.getD_eq_getElem s1.val 0#u16]
      exact hnext s (by have := hcl; simp only [Slice.length] at this ⊢; omega)
    · intro i hi; rw [hleft, Nat.sub_self] at hi; omega
    · intro i _ hi
      rw [hlv]
      have hi' : i < 2 ^ log.val := by rw [ht3l] at hi; exact hi
      obtain ⟨b, hb1, hb2⟩ := hcell rfl i hi'
      rw [ht3, take_getElem! _ _ _ (by omega), getElem!_def, hb1]
      show (core.convert.num.FromU64U8.from b).val = _
      rw [core.convert.num.FromU64U8.from_val_eq, hb2]; rfl
  · have hr : r ≠ .Ok () := fun h => hF (hok.mp h)
    have := herr hr
    subst this
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact fun h => absurd h hF


theorem pack_spec (base : Std.U32) (next : Std.U16) (extra : Std.U8) :
    Entry.pack { base, next, bits := 0#u8, extra } ⦃ w =>
      w.val = base.val + 2 ^ 32 * next.val + 2 ^ 56 * extra.val ⦄ := by
  unfold Entry.pack
  try simp only [lift, bind_ok]
  have hb : base.val < 2 ^ 32 := by scalar_tac
  have hn : next.val < 2 ^ 16 := by scalar_tac
  have he : extra.val < 2 ^ 8 := by scalar_tac
  step as ⟨i2, hi2, _⟩
  step as ⟨i5, hi5, _⟩
  step as ⟨i8, hi8, _⟩
  try simp only [WP.spec_ok]
  have hi2v : i2.val = next.val * 2 ^ 32 := by
    rw [hi2, core.convert.num.FromU64U16.from_val_eq, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)]
    try norm_num
  have hi5v : i5.val = 0 := by
    rw [hi5, core.convert.num.FromU64U8.from_val_eq]; simp
  have hi8v : i8.val = extra.val * 2 ^ 56 := by
    rw [hi8, core.convert.num.FromU64U8.from_val_eq, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)]
    try norm_num
  rw [UScalar.val_or, UScalar.val_or, UScalar.val_or, hi2v, hi5v, hi8v,
    core.convert.num.FromU64U32.from_val_eq,
    or_disjoint _ _ 32 hb (by simp), Nat.or_zero,
    or_disjoint _ _ 56 (by omega) (by simp)]
  ring

theorem repeated_spec (codes : Codes) (table : Std.Array Std.U64 512#usize) (tb : Option Std.U8)
    (first : Std.U16) (code : Std.U8) :
    Codes.repeated codes table tb first code ⦃ r =>
      (code.val < codes.values.length → r.1 = .Ok () ∧ r.2.2 = some 0#u8 ∧
        (r.2.1.val[0]!).val = (codes.values.val[code.val]!).1.val + 2 ^ 32 * first.val +
          2 ^ 56 * (codes.values.val[code.val]!).2.val ∧
        ∀ i, 0 < i → r.2.1.val[i]! = table.val[i]!) ∧
      (codes.values.length ≤ code.val → r.1 = .Err UNKNOWN ∧ r.2.2 = tb) ⦄ := by
  unfold Codes.repeated
  simp only [lift, bind_ok, core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice,
    core.slice.index.Usize.get, core.convert.num.FromUsizeU8.from_val_eq]
  have hcv : (core.convert.num.FromUsizeU8.from code).val = code.val :=
    core.convert.num.FromUsizeU8.from_val_eq code
  by_cases hc : code.val < codes.values.length
  · have hg : codes.values[core.convert.num.FromUsizeU8.from code]? =
        some (codes.values.val[code.val]!) := by
      rw [Slice.getElem?_Usize_eq, hcv, getElem!_pos codes.values.val code.val hc]
      exact List.getElem?_eq_getElem hc
    simp only [hg]
    generalize hp : codes.values.val[code.val]! = p
    obtain ⟨b, e⟩ := p
    step with pack_spec as ⟨w, hw⟩
    step with Array.update_spec table 0#usize w (by simp) as ⟨t2, ht2⟩
    try simp only [WP.spec_ok]
    have h0 : (0#usize : Std.Usize).val = 0 := rfl
    have htl : table.val.length = 512 := table.property
    refine ⟨fun _ => ⟨?_, fun i hi => ?_⟩, fun h => absurd h (by omega)⟩
    · rw [ht2, Array.set_val_eq, h0, getElem!_set_eq_at _ _ _ (by omega), hw]
    · rw [ht2, Array.set_val_eq, h0, getElem!_set_ne_at _ _ _ _ (by omega)]
  · have hg : codes.values[core.convert.num.FromUsizeU8.from code]? = none := by
      rw [Slice.getElem?_Usize_eq, hcv]
      exact List.getElem?_eq_none (by simp only [Slice.length] at hc; omega)
    simp only [hg, WP.spec_ok]
    exact ⟨fun h => by omega, fun _ => by simp⟩

theorem ints_take (c : Slice Std.I16) (t : Slice Std.I16) (cs : List Int) (sy : Nat)
    (ht : t.val = c.val.take sy) (hsy : sy = cs.length) (hcl : cs.length ≤ c.length)
    (hget : ∀ i < c.length, (ints c).getD i 0 = cs.getD i 0) : ints t = cs := by
  have hl : (ints t).length = cs.length := by
    simp only [ints, List.length_map, ht, List.length_take]; simp only [Slice.length] at hcl; omega
  apply List.ext_getElem hl
  intro i h1 h2
  have := hget i (by omega)
  have e1 : (ints c).getD i 0 = (ints t)[i] := by
    simp only [ints, ht, List.getElem_map, List.getElem_take]
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_map]; simp only [Slice.length] at hcl; omega)]
    simp
  rw [← e1, this, List.getD_eq_getElem _ _ h2]

/-- `Codes::read`, an FSE_Compressed table (RFC 8878 section 3.1.1.3.2.1, mode 2): the
distribution of section 4.1.1 read from the block, then the table built from it. -/
theorem codes_read_spec (self : Codes) (table : Std.Array Std.U64 512#usize) (tb : Option Std.U8)
    (first : Std.U16) (bytes : Bytes) (hvl : self.values.length ≤ 64) (hml : self.max_log.val ≤ 9)
    (hw : WordsOk self.words) (hfirst : first.val + 512 ≤ 65536)
    (hm : 8 * bytes.length + 16 ≤ Usize.max) :
    Codes.read self table tb first bytes ⦃ r =>
      match readCounts self.values.length self.max_log.val (nats bytes.val) with
      | .ok log cs used => r.2.2.2.val = bytes.val.drop used ∧
          (Fills log cs → r.1 = .Ok () ∧ r.2.2.1.map (·.val) = some log ∧
            ∀ i < 2 ^ log, (r.2.1.val[i]!).val = cellWord self.words first.val log cs i) ∧
          (¬ Fills log cs → r.1 = .Err COUNTS ∧ r.2.2.1 = tb)
      | .counts => r.1 = .Err COUNTS ∧ r.2.1 = table ∧ r.2.2.1 = tb
      | .cut => r.1 = .Err CUT ∧ r.2.1 = table ∧ r.2.2.1 = tb ⦄ := by
  unfold Codes.read
  generalize hA : Array.repeat 64#usize 0#i16 = A
  have hAv : A.val = List.replicate 64 0#i16 := by rw [← hA]; exact Array.repeat_val 64#usize 0#i16
  have hlen : (Slice.len self.values).val = self.values.length := Slice.len_val _
  step with array_index_mut_to_spec A (Slice.len self.values) (by rw [hlen]; exact hvl)
    as ⟨c1, bk, hc1, _⟩
  have hc1l : c1.length = self.values.length := by
    simp only [Slice.length, hc1, hAv, List.length_take, List.length_replicate, hlen] at *; omega
  have h0 : ∀ c ∈ ints c1, c = 0 := by
    intro c hc
    simp only [ints, hc1, hAv, List.mem_map] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    have := List.mem_of_mem_take hx
    rw [List.eq_of_mem_replicate this]; rfl
  apply WP.spec_bind (read_counts_spec bytes c1 self.max_log hml (by rw [hc1l]; omega) h0 hm)
  rintro ⟨r, b1, c2⟩ hrc
  rw [hc1l] at hrc
  dsimp only at hrc
  rcases hR : readCounts self.values.length self.max_log.val (nats bytes.val) with
    ⟨log, cs, used⟩ | _ | _
  · rw [hR] at hrc
    obtain ⟨⟨l, sy, hr1, hl, hsy⟩, hb1, hc2l, hget, hcsl⟩ := hrc
    obtain ⟨h5, hlm, hv, -, -⟩ := readCounts_ok _ _ _ _ _ _ hR
    subst hr1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Codes.impl.words]
    step with slice_to_spec' c2 sy (by rw [hsy, hc2l]; exact hcsl) as ⟨s, hs⟩
    have hints : ints s = cs := ints_take c2 s cs sy.val hs hsy (by rw [hc2l]; exact hcsl)
      (by rw [hc2l]; exact hget)
    have hsl : s.length = cs.length := by
      rw [← hints]; simp [ints, Slice.length]
    apply WP.spec_bind (build_spec self.words hw (Slice.len self.values) table tb first l s
      (by omega) (by omega) (by rw [hsl, hlen]; exact hcsl)
      (by rw [hsl]; omega) (by rw [hints]; exact hv) hfirst)
    rintro ⟨r1, t2, tb1⟩ ⟨hF, hN⟩
    rw [hints, hl] at hF hN
    refine (WP.spec_ok (r1, t2, tb1, b1)).mpr ?_
    refine ⟨hb1, fun hf => ?_, hN⟩
    obtain ⟨e1, e2, e3⟩ := hF hf
    refine ⟨e1, by simp only at e2 ⊢; rw [e2]; simp [hl], ?_⟩
    exact e3
  · rw [hR] at hrc
    simp only at hrc
    subst hrc
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · rw [hR] at hrc
    simp only at hrc
    subst hrc
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- A code set as `words` packs it: each code's Baseline (section 3.1.1.3.2.1.1) in the low 32 bits
and its Number_of_Bits in the top byte. -/
def CodesOk (c : Codes) : Prop :=
  c.values.length ≤ 64 ∧ c.max_log.val ≤ 9 ∧
    ∀ i < 64, (c.words.val[i]!).val = (c.values.val[i]!).1.val + 2 ^ 56 * (c.values.val[i]!).2.val

theorem words_ok (c : Codes) (h : CodesOk c) : WordsOk c.words := by
  intro i hi
  exact ⟨_, _, h.2.2 i hi, by scalar_tac⟩

/-- A code set's predefined distribution (section 3.1.1.3.2.2) fills its table. -/
def DefaultOk (c : Codes) : Prop :=
  4 ≤ c.log.val ∧ c.log.val ≤ 9 ∧ c.counts.length ≤ c.values.length ∧
    (∀ x ∈ ints c.counts, -1 ≤ x) ∧ Fills c.log.val (ints c.counts)

theorem default_spec (c : Codes) (hc : CodesOk c) (hd : DefaultOk c)
    (table : Std.Array Std.U64 512#usize) (tb : Option Std.U8) (first : Std.U16)
    (hfirst : first.val + 512 ≤ 65536) :
    Codes.default c table tb first ⦃ r => r.2 = some c.log ∧
      ∀ i < 2 ^ c.log.val, (r.1.val[i]!).val = cellWord c.words first.val c.log.val (ints c.counts) i ⦄ := by
  obtain ⟨h4, h9, hcl, hv, hF⟩ := hd
  unfold Codes.default
  simp only [Codes.impl.words, bind_ok]
  have hlen : (Slice.len c.values).val = c.values.length := Slice.len_val _
  apply WP.spec_bind (build_spec c.words (words_ok c hc) (Slice.len c.values) table tb first c.log
    c.counts h4 h9 (by rw [hlen]; exact hcl) (by have := hc.1; omega) hv hfirst)
  rintro ⟨r1, t2, tb1⟩ ⟨hA, -⟩
  obtain ⟨e1, e2, e3⟩ := hA hF
  simp only at e1 e2 e3
  subst e1
  simp [core.result.Result.is_ok, massert, e2]
  intro i hi; rw [← List.getElem!_eq_getElem?_getD]; exact e3 i hi

/-- `table` by the two-bit mode of RFC 8878 section 3.1.1.3.2.1: Predefined_Mode (0) builds the
code set's predefined distribution, RLE_Mode (1) reads one byte and makes a table of its code
alone, FSE_Compressed_Mode (2) reads a distribution (section 4.1.1) and builds its table, and
Repeat_Mode (3) keeps the previous table, an error when there is none. The table's log comes back. -/
theorem table_spec (codes : Codes) (hc : CodesOk codes) (hd : DefaultOk codes) (modes : Std.U8)
    (tb : Option Std.U8) (t : Std.Array Std.U64 512#usize) (first : Std.U16)
    (hfirst : first.val + 512 ≤ 65536) (block : Bytes) (hm : 8 * block.length + 16 ≤ Usize.max) :
    table codes modes tb (t, first) block ⦃ r =>
      match modes.val % 4 with
      | 0 => r.1 = .Ok codes.log ∧ r.2.1 = some codes.log ∧ r.2.2.2 = block ∧
          ∀ i < 2 ^ codes.log.val,
            (r.2.2.1.val[i]!).val = cellWord codes.words first.val codes.log.val (ints codes.counts) i
      | 1 => match block.val with
        | [] => r.1 = .Err CUT ∧ r.2.1 = tb ∧ r.2.2.1 = t
        | b :: rest => r.2.2.2.val = rest ∧
          (b.val < codes.values.length → r.1 = .Ok 0#u8 ∧ r.2.1 = some 0#u8 ∧
            (r.2.2.1.val[0]!).val = (codes.words.val[b.val]!).val + 2 ^ 32 * first.val) ∧
          (codes.values.length ≤ b.val → r.1 = .Err UNKNOWN ∧ r.2.1 = tb)
      | 2 => match readCounts codes.values.length codes.max_log.val (nats block.val) with
        | .ok log cs used => r.2.2.2.val = block.val.drop used ∧
          (Fills log cs → (∃ l : Std.U8, r.1 = .Ok l ∧ r.2.1 = some l ∧ l.val = log) ∧
            ∀ i < 2 ^ log, (r.2.2.1.val[i]!).val = cellWord codes.words first.val log cs i) ∧
          (¬ Fills log cs → r.1 = .Err COUNTS ∧ r.2.1 = tb)
        | .counts => r.1 = .Err COUNTS ∧ r.2.1 = tb
        | .cut => r.1 = .Err CUT ∧ r.2.1 = tb
      | _ => r.2.1 = tb ∧ r.2.2.1 = t ∧ r.2.2.2 = block ∧
          (∀ l, tb = some l → r.1 = .Ok l) ∧ (tb = none → ∃ e, r.1 = .Err e) ⦄ := by
  unfold table
  rcases and3_cases modes with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩
  · simp only [lift, h, e, bind_ok]
    apply WP.spec_bind (default_spec codes hc hd t tb first hfirst)
    rintro ⟨t2, tb1⟩ ⟨e2, e3⟩
    simp only at e2 e3
    subst e2
    simp [core.option.Option.ok_or]
    intro i hi; rw [← List.getElem!_eq_getElem?_getD]; exact e3 i hi
  · simp only [lift, h, e, bind_ok]
    split
    next hc => cases hc
    rotate_left
    next hc => cases hc
    next _ h1 _ => exact absurd rfl h1
    rcases hb : block.val with _ | ⟨b, rest⟩
    · rw [byte_nil block hb]
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · rw [byte_cons block b rest hb]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with repeated_spec codes t tb first b as ⟨r1, t2, tb1, hA, hB⟩
      have hvl : codes.values.length = codes.values.val.length := rfl
      have hc64 := hc.1
      by_cases hbl : b.val < codes.values.length
      · obtain ⟨e1, e2, e3, -⟩ := hA hbl
        subst e1; subst e2
        have hw := hc.2.2 b.val (by omega)
        simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          WP.spec_ok]
        refine ⟨by simp, fun _ => ⟨trivial, trivial, ?_⟩, fun h => absurd hbl (by omega)⟩
        rw [e3, hw]; ring
      · obtain ⟨e1, e2⟩ := hB (by omega)
        subst e1; subst e2
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame]
        omega
  · simp only [lift, h, e, bind_ok]
    apply WP.spec_bind (codes_read_spec codes t tb first block hc.1 hc.2.1 (words_ok codes hc) hfirst hm)
    rintro ⟨r1, t2, tb1, b1⟩ hR
    simp only at hR
    rcases hRC : readCounts codes.values.length codes.max_log.val (nats block.val) with
      ⟨log, cs, used⟩ | _ | _
    · rw [hRC] at hR
      obtain ⟨hb1, hF, hN⟩ := hR
      by_cases hf : Fills log cs
      · obtain ⟨e1, e2, e3⟩ := hF hf
        subst e1
        obtain ⟨l, rfl, hl⟩ : ∃ l, tb1 = some l ∧ l.val = log := by
          cases tb1 with
          | none => simp at e2
          | some l => exact ⟨l, rfl, by simpa using e2⟩
        simp [core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.ok_or, hb1, hl, hf]
        intro i hi; rw [← List.getElem!_eq_getElem?_getD]; exact e3 i hi
      · obtain ⟨e1, e2⟩ := hN hf
        subst e1; subst e2
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hb1, hf]
    · rw [hRC] at hR
      obtain ⟨e1, -, e2⟩ := hR
      subst e1; subst e2
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · rw [hRC] at hR
      obtain ⟨e1, -, e2⟩ := hR
      subst e1; subst e2
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · simp only [lift, h, e, bind_ok]
    split
    next hc => cases hc
    next hc => cases hc
    next hc => cases hc
    cases tb <;> simp [core.option.Option.ok_or]

/-- A one-code set whose predefined distribution gives its one symbol all 16 states. -/
def exampleCodes : Codes where
  values := Slice.from [(7#u32, 0#u8)] (by simp; scalar_tac)
  words := Array.make 64#usize (7#u64 :: List.replicate 63 0#u64)
  max_log := 9#u8
  log := 4#u8
  counts := Slice.from [16#i16] (by simp; scalar_tac)

theorem example_fse_codes : CodesOk exampleCodes ∧ DefaultOk exampleCodes := by
  have hv : exampleCodes.values.val = [(7#u32, 0#u8)] := Slice.from_val _ _
  have hc : exampleCodes.counts.val = [16#i16] := Slice.from_val _ _
  have hw : exampleCodes.words.val = 7#u64 :: List.replicate 63 0#u64 := Array.make_val _ _ (by simp)
  have hi : ints exampleCodes.counts = [16] := by simp [ints, hc]
  refine ⟨⟨by simp [Slice.length, hv], by simp [exampleCodes], fun i hi => ?_⟩,
    by simp [exampleCodes], by simp [exampleCodes], by simp [Slice.length, hv, hc],
    by rw [hi]; simp, ?_⟩
  · rw [hw, hv]
    rcases i with _ | i
    · rfl
    · rw [getElem!_pos _ _ (by simp; omega), getElem!_neg _ _ (by simp), List.getElem_cons_succ,
        List.getElem_replicate]
      rfl
  · rw [hi]; show Fills 4 [16]
    unfold Fills; decide +kernel

/-- `table_spec`'s premises hold together: Predefined_Mode on `exampleCodes` gives a table of
log 4. -/
theorem table_example (t : Std.Array Std.U64 512#usize) (block : Bytes) (hb : block.length ≤ 2 ^ 20) :
    table exampleCodes 0#u8 none (t, 0#u16) block ⦃ r => r.1 = .Ok 4#u8 ∧ r.2.2.2 = block ⦄ := by
  apply WP.spec_mono (table_spec exampleCodes example_fse_codes.1 example_fse_codes.2 0#u8 none t 0#u16
    (by simp) block (by have := usize_ge32; scalar_tac))
  intro r hr
  exact ⟨hr.1, hr.2.2.1⟩

end zstd_decoder
