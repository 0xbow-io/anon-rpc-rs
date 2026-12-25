/-
`Huffman::pair_windows` against RFC 8878 section 4.2.2: rounds of five paired lookups of every
part's register, each writing the symbols the RFC gives at the part's place.
-/
module
public import ZstdDecoder.Proofs.PairStep
public import ZstdDecoder.Proofs.DecodePos
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
open zstd_decoder.spec

namespace zstd_decoder

/-- Where a part's decoding stands between rounds: its reader at `q`, where the decoding from
`a0` stood after the `at - st` symbols `L` the part's output holds from `st`. -/
def PLane (full : List Nat) (B F lo a0 st : Nat) (rd : Reader) (atk : Nat) (out : List MU) : Prop :=
  ∃ q L, RdOk rd q ∧ Pos full B F lo a0 (atk - st) q L ∧ st ≤ atk ∧
    ∀ j < L.length, (out[st + j]!).map UScalar.val = some L[j]!

/-- Where a part's decoding stands within a round, after `d` lookups of its register `R`, loaded
at the reader's position `q` with shift `sh`: `w` symbols `l` more, written after `L`. -/
def LLane (full : List Nat) (B F lo a0 st atk q sh d R w : Nat) (out : List MU) : Prop :=
  ∃ L c l, Pos full B F lo a0 (atk - st) q L ∧ st ≤ atk ∧
    Run full B F lo q sh (63 - sh) l.length c R l ∧ w = l.length ∧ c ≤ 11 * d ∧ d ≤ l.length ∧
    l.length ≤ 2 * d ∧
    ∀ j < L.length + l.length, (out[st + j]!).map UScalar.val = some ((L ++ l)[j]!)

theorem setSlice2_get {α : Type _} [Inhabited α] (l : List α) (p : Nat) (a b : α) (hp : p + 2 ≤ l.length)
    (x : Nat) : (l.setSlice! p [a, b])[x]! = if x = p then a else if x = p + 1 then b else l[x]! := by
  by_cases h1 : x = p
  · subst h1; rw [if_pos rfl, List.getElem!_setSlice!_middle _ _ _ _ ⟨le_refl _, by simp, by omega⟩]; simp
  · rw [if_neg h1]
    by_cases h2 : x = p + 1
    · subst h2; rw [if_pos rfl, List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by simp, by omega⟩]; simp
    · rw [if_neg h2, List.getElem!_setSlice!_same _ _ _ _ (by simp; omega)]

/-- The pair entry's parts: its low byte the bits read, bytes 1 and 2 the symbols, and its top
two bits the count. -/
theorem pair_parts (bits n s1 s2 : Nat) (hb : bits ≤ 11) (hs1 : s1 < 256) (hs2 : s2 < 256)
    (hn : n = 1 ∨ n = 2) :
    let p := bits + 256 * s1 + 65536 * s2 + 2 ^ 30 * n
    p % 64 = bits ∧ p / 2 ^ 30 = n ∧ p / 256 % 256 = s1 ∧ p / 65536 % 256 = s2 ∧ p < 2 ^ 32 := by
  intro p
  rcases hn with rfl | rfl <;> refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- What the lookups of a round may assume of the parts: each lies in its own range of the
output, `st k ≤ at k` and 16 bytes of room after `at k`, below the next part's start. -/
def Geom {N : Std.Usize} (st ends : Nat → Nat) (ats : Std.Array Std.Usize N) (len : Nat) : Prop :=
  (∀ k < N.val, st k ≤ (ats.val[k]!).val ∧ (ats.val[k]!).val + 16 ≤ ends k ∧ ends k ≤ len) ∧
    ∀ j k, j < k → k < N.val → ends j ≤ st k

theorem first_chunk_mut_spec {T : Type _} (N : Std.Usize) (s : Slice T) (h : N.val ≤ s.length) :
    core.slice.Slice.first_chunk_mut N s ⦃ r => r.1 = some (Array.make N (s.val.take N.val) (by simp; omega)) ∧
      ∀ a : Std.Array T N, (r.2 (some a)).val = a.val ++ s.val.drop N.val ⦄ := by
  unfold core.slice.Slice.first_chunk_mut core.slice.Slice.first_chunk
  rw [dif_pos (show N.val ≤ s.val.length from h)]
  simp only [bind_ok, WP.spec_ok]
  refine ⟨by trivial, fun a => ?_⟩
  have ha : a.val.length = N.val := a.property
  have hs := s.property
  rw [dif_pos (by simp [ha]; simp [Slice.length] at h; omega)]
  simp [Slice.from_val]

theorem write_copy_spec (dst : Slice MU) (src : Slice Std.U8) (h : dst.length = src.length) :
    write dst src ⦃ r => r.val = src.val.map some ⦄ := by
  unfold write core.mem.maybe_uninit.SliceMaybeUninit.write_copy_of_slice
  rw [if_pos h]
  simp only [bind_ok]
  step*

/-- A part's state within a round does not depend on the output past what it has written. -/
theorem llane_out (full : List Nat) (B F lo a0 st atk q sh d R w : Nat) (out out' : List MU)
    (hl : LLane full B F lo a0 st atk q sh d R w out)
    (h : ∀ x, st ≤ x → x < atk + w → out'[x]! = out[x]!) :
    LLane full B F lo a0 st atk q sh d R w out' := by
  obtain ⟨L, c, l, hP, hst, hrun, hw, hc11, hdl, hl2, hpre⟩ := hl
  refine ⟨L, c, l, hP, hst, hrun, hw, hc11, hdl, hl2, fun j hj => ?_⟩
  have hL := hP.1
  rw [h (st + j) (by omega) (by omega)]
  exact hpre j hj

/-- One lookup of a part's register: the pair entry it reads, and the part's state after it
writes the entry's symbols at its place. -/
theorem llane_step (full : List Nat) (B F lo a0 st atk q sh d R w : Nat) (out : List MU)
    (hc : Complete full B) (hsym : ∀ x < 2 ^ B, ∀ s n, decodeWindow full B x = some (s, n) → s < 256)
    (hBlo : B ≤ lo) (hsh : sh ≤ 7) (hd : d < 5) (hR : R < 2 ^ 64)
    (hl : LLane full B F lo a0 st atk q sh d R w out) :
    ∃ (syms : List Nat) (bits : Nat), pairEntry full B (R / 2 ^ 53) =
        bits + 256 * syms[0]! + 65536 * syms[1]?.getD 0 + 2 ^ 30 * syms.length ∧
      1 ≤ bits ∧ bits ≤ 11 ∧ (syms.length = 1 ∨ syms.length = 2) ∧ (∀ s ∈ syms, s < 256) ∧
      w ≤ 2 * d ∧ st ≤ atk ∧
      ∀ out' : List MU, (∀ x, st ≤ x → x < atk + w → out'[x]! = out[x]!) →
        (out'[atk + w]!).map UScalar.val = some syms[0]! →
        (syms.length = 2 → (out'[atk + w + 1]!).map UScalar.val = some syms[1]!) →
        LLane full B F lo a0 st atk q sh (d + 1) (R * 2 ^ bits % 2 ^ 64) (w + syms.length) out' := by
  obtain ⟨L, c, l, hP, hst, hrun, hw, hc11, hdl, hl2, hpre⟩ := hl
  obtain ⟨syms, bits, hpe, hb1, hb11, hlen, hs, hrun'⟩ :=
    pair_lookup full B F lo q sh (63 - sh) l.length c R l hc hBlo hrun (by omega) (by omega) hR hsym
  refine ⟨syms, bits, hpe, hb1, hb11, hlen, hs, by omega, hst, fun out' hsame h0 h1 => ?_⟩
  have hL := hP.1
  refine ⟨L, c + bits, l ++ syms, hP, hst, by simpa using hrun', by simp [hw], by omega, by simp; omega,
    by simp; omega, fun j hj => ?_⟩
  simp only [List.length_append] at hj
  by_cases hj1 : j < L.length + l.length
  · rw [hsame (st + j) (by omega) (by omega), hpre j hj1, ← List.append_assoc,
      getElem!_append_left' (l1 := L ++ l) (l2 := syms) (by simp; omega)]
  · have hat : atk = st + L.length := by omega
    by_cases hj2 : j = L.length + l.length
    · subst hj2
      rw [show st + (L.length + l.length) = atk + w by omega, h0, ← List.append_assoc,
        getElem!_append_right' (l1 := L ++ l) (l2 := syms) (by simp), show L.length + l.length - (L ++ l).length = 0 by simp]
    · have hj3 : j = L.length + l.length + 1 := by omega
      have h2 : syms.length = 2 := by omega
      subst hj3
      rw [show st + (L.length + l.length + 1) = atk + w + 1 by omega, h1 h2, ← List.append_assoc,
        getElem!_append_right' (l1 := L ++ l) (l2 := syms) (by simp),
        show L.length + l.length + 1 - (L ++ l).length = 1 by simp]

theorem u32_low2 (x : Std.U32) :
    ((x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8)).take 2).map UScalar.val = [x.val % 256, x.val / 256 % 256] := by
  rw [BitVec.toLEBytes, if_pos (by omega), BitVec.toLEBytes, if_pos (by omega)]
  simp only [List.map_cons, List.take_succ_cons, List.take_zero, List.map_nil, List.cons.injEq, and_true]
  constructor
  · show (x.bv.setWidth 8).toNat = x.bv.toNat % 256
    simp [BitVec.toNat_setWidth]
  · show (((x.bv >>> 8).setWidth (32 - 8)).setWidth 8).toNat = x.bv.toNat / 256 % 256
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := x.bv.isLt
    omega

/-- Writing two entries at `e` into the 16 entries from `p`: the output changes only there. -/
theorem write2_get (o sl : List MU) (p e : Nat) (b0 b1 : MU) (hp : p + 16 ≤ o.length) (he : e + 2 ≤ 16)
    (hs : sl = List.slice p (p + 16) o) (x : Nat) :
    (o.setSlice! p ((sl.take 16).setSlice! e [b0, b1] ++ sl.drop 16))[x]! =
      if x = p + e then b0 else if x = p + e + 1 then b1 else o[x]! := by
  subst hs
  have hsl : (List.slice p (p + 16) o).length = 16 := by simp [List.slice]; omega
  rw [List.drop_of_length_le (by omega), List.append_nil, List.take_of_length_le (by omega)]
  have hil : ((List.slice p (p + 16) o).setSlice! e [b0, b1]).length = 16 := by simp [hsl]
  by_cases hx : p ≤ x ∧ x < p + 16
  · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨hx.1, by rw [hil]; omega, by omega⟩,
      setSlice2_get _ _ _ _ (by omega)]
    by_cases h1 : x = p + e
    · rw [if_pos (by omega), if_pos h1]
    · rw [if_neg (by omega), if_neg h1]
      by_cases h2 : x = p + e + 1
      · rw [if_pos (by omega), if_pos h2]
      · rw [if_neg (by omega), if_neg h2, slice_get! _ _ _ _ (by omega) hp]
        congr 1; omega
  · rw [List.getElem!_setSlice!_same _ _ _ _ (by rw [hil]; omega), if_neg (by omega), if_neg (by omega)]

theorem lookup_parts_spec {N : Std.Usize} (full : List Nat) (B F : Nat) (hc : Complete full B)
    (hsym : ∀ x < 2 ^ B, ∀ s n, decodeWindow full B x = some (s, n) → s < 256)
    (ats : Std.Array Std.Usize N) (pairs : Std.Array Std.U32 2048#usize) (hpt : PairTable pairs full B)
    (last : Std.Usize) (out : Slice MU) (hlast : last.val + 16 = out.length)
    (lo a0 st ends q sh : Nat → Nat) (hg : Geom st ends ats out.length)
    (hlo : ∀ k < N.val, B ≤ lo k) (hsh : ∀ k < N.val, sh k ≤ 7)
    (d : Nat) (hd : d < 5) (marked : Std.Array Std.U64 N) (wr : Std.Array Std.Usize N)
    (k : Std.Usize) (hk : k.val ≤ N.val)
    (hl : ∀ j < N.val, LLane full B F (lo j) (a0 j) (st j) (ats.val[j]!).val (q j) (sh j)
      (if j < k.val then d + 1 else d) (marked.val[j]!).val (wr.val[j]!).val out.val) :
    Huffman.pair_windows_loop0_loop0_loop0 out ats pairs last marked wr k ⦃ r =>
      r.1.length = out.length ∧ ∀ j < N.val, LLane full B F (lo j) (a0 j) (st j) (ats.val[j]!).val (q j) (sh j)
        (d + 1) (r.2.1.val[j]!).val (r.2.2.val[j]!).val r.1.val ⦄ := by
  unfold Huffman.pair_windows_loop0_loop0_loop0
  let T := Slice MU × Std.Array Std.U64 N × Std.Array Std.Usize N × Std.Usize
  refine loop_run _ (fun x : T => N.val - x.2.2.2.val)
    (fun x => x.2.2.2.val ≤ N.val ∧ x.1.length = out.length ∧ ∀ j < N.val,
      LLane full B F (lo j) (a0 j) (st j) (ats.val[j]!).val (q j) (sh j)
        (if j < x.2.2.2.val then d + 1 else d) (x.2.1.val[j]!).val (x.2.2.1.val[j]!).val x.1.val)
    (fun _ (r : Slice MU × Std.Array Std.U64 N × Std.Array Std.Usize N) =>
      r.1.length = out.length ∧ ∀ j < N.val, LLane full B F (lo j) (a0 j) (st j) (ats.val[j]!).val (q j) (sh j)
        (d + 1) (r.2.1.val[j]!).val (r.2.2.val[j]!).val r.1.val)
    ?_ (out, marked, wr, k) ⟨hk, rfl, hl⟩
  rintro ⟨o, mk, w, kk⟩ ⟨hi, hol, hln⟩
  dsimp only at hi hol hln ⊢
  unfold Huffman.pair_windows_loop0_loop0_loop0.body
  split
  · rename_i hlt
    have hiN : kk.val < N.val := by scalar_tac
    have hNmax : N.val ≤ Usize.max := by scalar_tac
    have hmkl : kk.val < mk.val.length := by rw [mk.property]; exact hiN
    have hwl : kk.val < w.val.length := by rw [w.property]; exact hiN
    have h11 := huffman_bits_11
    step as ⟨R, hR⟩
    step as ⟨i1, hi1, _⟩
    have hi1' : i1.val = 53 := by rw [hi1, h11]
    step as ⟨i2, hi2, _⟩
    have hi2' : i2.val = R.val / 2 ^ 53 := by rw [hi2, hi1', Nat.shiftRight_eq_div_pow]
    have hRb := R.hBounds
    have hy : i2.val < 2048 := by
      rw [hi2']; simp only [UScalar.size_def, UScalarTy.U64_numBits_eq] at hRb; omega
    have hmax : i2.val ≤ UScalar.max .Usize := by
      have := usize_size_max; simp only [UScalar.max_def]; simp only [UScalar.size_def] at this; omega
    simp only [Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from, core.num.tryFromUScalar,
      if_pos hmax, bind_ok, core.result.Result.unwrap_or_default]
    have hcv : (UScalar.cast .Usize i2).val = i2.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := usize_bits_ge32; omega)
    step as ⟨i3, hi3, _⟩
    case hy => rw [h11]; rcases System.Platform.numBits_eq with h | h <;> omega
    have hi3' : i3.val = 2048 := by
      rw [hi3, h11]; have := usize_ge32; rw [Nat.mod_eq_of_lt (by simp; omega)]; rfl
    step as ⟨i4, hi4⟩
    have hi4' : i4.val = R.val / 2 ^ 53 := by rw [hi4, hcv, hi3', Nat.mod_eq_of_lt hy, hi2']
    have hgk := hg.1 kk.val hiN
    have hgN := hg.2
    have hat16 : (ats.val[kk.val]!).val + 16 ≤ o.length := by omega
    have hkb : kk.val < ats.val.length := by simpa using hiN
    have hatl : (ats.val[kk.val]'hkb).val ≤ last.val := by rw [← getElem!_pos ats.val kk.val hkb]; omega
    have hroom : PAIR_ROOM.val = 16 := by unfold PAIR_ROOM; rfl
    have homax : o.val.length ≤ Usize.max := o.property
    have hol' : o.val.length = out.length := hol
    step*
    have hsl : 16 ≤ s.length := by rw [s_post1, i9_post, hroom]; omega
    step with first_chunk_mut_spec 16#usize s hsl as ⟨oc, fb, hoc, hfb⟩
    subst hoc
    simp only []
    step*
    all_goals first | (simp [Slice.length]; done) | skip
    have hkl := hln kk.val hiN
    rw [if_neg (lt_irrefl _)] at hkl
    have hRv : R.val = (mk.val[kk.val]!).val := by rw [hR, getElem!_pos mk.val kk.val (by simpa using hiN)]
    have hRlt : R.val < 2 ^ 64 := by simpa [UScalar.size_def] using hRb
    obtain ⟨syms, bits, hpe, hb1, hb11, hlen, hs, hw2d, hstk, hnext⟩ :=
      llane_step full B F (lo kk.val) (a0 kk.val) (st kk.val) (ats.val[kk.val]!).val (q kk.val) (sh kk.val) d
        (mk.val[kk.val]!).val (w.val[kk.val]!).val o.val hc hsym (hlo kk.val hiN) (hsh kk.val hiN) hd
        (by rw [← hRv]; exact hRlt) hkl
    rw [← hRv] at hpe hnext
    have hs0 : syms[0]! < 256 := by
      have h0 : 0 < syms.length := by omega
      rw [getElem!_pos syms 0 h0]; exact hs _ (List.getElem_mem _)
    have hs1' : syms[1]?.getD 0 < 256 := by
      rcases hlen with h | h
      · rw [List.getElem?_eq_none (by omega)]; simp
      · rw [List.getElem?_eq_getElem (by omega)]; exact hs _ (List.getElem_mem _)
    have hn12 : syms.length = 1 ∨ syms.length = 2 := hlen
    obtain ⟨hp64, hp30, hp8, hp16, hp32⟩ := pair_parts bits syms.length syms[0]! (syms[1]?.getD 0) hb11 hs0 hs1' hn12
    have hprv : pair.val = pairEntry full B (R.val / 2 ^ 53) := by
      have := hpt i4.val (by omega)
      rw [pair_post, ← getElem!_pos pairs.val i4.val (by simp; omega), this, hi4']
    rw [hpe] at hprv
    -- the values the body computes
    have hi5v : i5.val = R.val * 2 ^ bits % 2 ^ 64 := by
      rw [i5_post]
      show (core.num.U64.wrapping_shl R pair).bv.toNat = _
      rw [core.num.U64.wrapping_shl_bv_eq, BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, hprv, hp64,
        Nat.shiftLeft_eq]
      rfl
    have hwv : i6.val = (w.val[kk.val]!).val := by rw [i6_post, getElem!_pos w.val kk.val hwl]
    have hi8v : i8.val = (ats.val[kk.val]!).val := by rw [i8_post, getElem!_pos ats.val kk.val hkb]
    have hendv : «end».val = (w.val[kk.val]!).val := by
      rw [end_post, core.cmp.impls.OrdUsize.min_val, i7_post, hroom, hwv]; omega
    have hs1l : s1.length = 2 := by rw [s1_post1, i10_post]; omega
    step with write_copy_spec s1 s2 (by rw [hs1l, s2_post1]) as ⟨s3, hs3⟩
    have hkk1 : kk.val + 1 ≤ Usize.max := by omega
    step*
    have hi13v : i13.val = syms.length := by
      rw [i13_post, UScalar.cast_val_eq, i12_post, Nat.shiftRight_eq_div_pow, hprv, hp30]
      exact Nat.mod_eq_of_lt (by have := usize_bits_ge32; rcases hn12 with h | h <;> rw [h] <;> omega)
    -- the two bytes written
    have hs2v : s2.val.map UScalar.val = [syms[0]!, syms[1]?.getD 0] := by
      rw [s2_post, Array.val_to_slice, show List.slice 0 2 a.val = a.val.take 2 by simp [List.slice], a_post,
        u32_low2, i11_post, Nat.shiftRight_eq_div_pow, hprv, Nat.div_div_eq_div_mul]
      simp only [List.cons.injEq, and_true]
      exact ⟨by rw [show (2 : Nat) ^ 8 = 256 from rfl]; exact hp8,
        by rw [show (2 : Nat) ^ 8 * 256 = 65536 from rfl]; exact hp16⟩
    obtain ⟨c0, c1, hc01⟩ : ∃ c0 c1, s2.val = [c0, c1] := List.length_eq_two.mp s2_post1
    rw [hc01] at hs2v
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hs2v
    obtain ⟨hc0, hc1⟩ := hs2v
    -- the output after the write
    have hw10 : (w.val[kk.val]!).val ≤ 8 := by omega
    have hpo : i8.val + 16 ≤ o.val.length := by rw [hi8v]; omega
    have hout : ∀ x, ((index_mut_back1 (fb (some (index_mut_back2 s3)))).val[x]!) =
        if x = (ats.val[kk.val]!).val + (w.val[kk.val]!).val then some c0
        else if x = (ats.val[kk.val]!).val + (w.val[kk.val]!).val + 1 then some c1 else o.val[x]! := by
      intro x
      rw [s_post2, Slice.setSlice!_val, hfb, s1_post2, hs3, hc01]
      simp only [Array.make, Array.from_val, List.map_cons, List.map_nil]
      rw [hendv, ← hi8v]
      exact write2_get o.val s.val i8.val (w.val[kk.val]!).val (some c0) (some c1) hpo (by omega)
        (by rw [s_post, i9_post, hroom]) x
    have houtl : (index_mut_back1 (fb (some (index_mut_back2 s3)))).length = o.length := by
      rw [s_post2, Slice.setSlice!_length]
    have hmk : ∀ j, (index_mut_back i5).val[j]! = if j = kk.val then i5 else mk.val[j]! := by
      intro j
      rw [index_mut_back_post, Array.set_val_eq]
      by_cases hj : j = kk.val
      · subst hj; rw [if_pos rfl, getElem!_pos _ _ (by simp only [List.length_set]; first | exact hmkl | exact hwl), List.getElem_set_self]
      · rw [if_neg hj, getElem!_set_ne' (Ne.symm hj)]
    have hwr : ∀ j, a1.val[j]! = if j = kk.val then i14 else w.val[j]! := by
      intro j
      rw [a1_post, Array.set_val_eq]
      by_cases hj : j = kk.val
      · subst hj; rw [if_pos rfl, getElem!_pos _ _ (by simp only [List.length_set]; first | exact hmkl | exact hwl), List.getElem_set_self]
      · rw [if_neg hj, getElem!_set_ne' (Ne.symm hj)]
    refine ⟨⟨by dsimp only; omega, by dsimp only; rw [houtl, hol], fun j hj => ?_⟩, by dsimp only; omega,
      fun _ h => h⟩
    dsimp only
    rw [hmk j, hwr j]
    by_cases hjk : j = kk.val
    · subst hjk
      rw [if_pos rfl, if_pos rfl, if_pos (by omega), hi5v, i14_post, hendv, hi13v]
      apply hnext
      · intro x hx1 hx2
        rw [hout x, if_neg (by omega), if_neg (by omega)]
      · rw [hout, if_pos rfl]; simp [hc0]
      · intro h2
        rw [hout, if_neg (by omega), if_pos rfl]
        simp [hc1, List.getElem?_eq_getElem (show 1 < syms.length by omega), getElem!_pos syms 1 (by omega)]
    · rw [if_neg hjk, if_neg hjk]
      have hjl := hln j hj
      rw [show (if j < k1.val then d + 1 else d) = (if j < kk.val then d + 1 else d) by
        split_ifs <;> omega]
      apply llane_out _ _ _ _ _ _ _ _ _ _ _ _ _ _ hjl
      intro x hx1 hx2
      obtain ⟨Lj, cj, lj, hPj, hstj, -, hwj, -, -, hlj2, -⟩ := hjl
      have hgj := hg.1 j hj
      have hwj10 : (w.val[j]!).val ≤ 10 := by
        rw [hwj]; split at hlj2 <;> omega
      rw [hout x]
      rcases Nat.lt_or_gt_of_ne hjk with hlt' | hgt'
      · have := hg.2 j kk.val hlt' hiN
        rw [if_neg (by omega), if_neg (by omega)]
      · have := hg.2 kk.val j hgt' hj
        rw [if_neg (by omega), if_neg (by omega)]
  · rename_i hge
    simp only [Steps, WP.spec_ok]
    have : kk.val = N.val := by scalar_tac
    refine ⟨hol, fun j hj => ?_⟩
    have := hln j hj
    rwa [if_pos (by omega)] at this

/-- What a load of every reader gives: each register's marker at its reader's shift and its
top `63 - shift` bits the frame's below the reader's position. -/
def Loaded {N : Std.Usize} (F : Nat) (readers : Std.Array Reader N) (q : Nat → Nat) (len : Nat)
    (m : Std.Array Std.U64 N) : Prop :=
  ∀ k < N.val, (m.val[k]!).val % 2 ^ ((readers.val[k]!).shift.val + 1) = 2 ^ (readers.val[k]!).shift.val ∧
    Reg F (q k) (63 - (readers.val[k]!).shift.val) (m.val[k]!).val ∧ (readers.val[k]!).pos.val + 8 ≤ len

theorem lane_windows_spec {N : Std.Usize} (frame : Slice Std.U8) (readers : Std.Array Reader N) (q : Nat → Nat)
    (hrd : ∀ k < N.val, RdOk (readers.val[k]!) (q k)) :
    windows frame readers ⦃ o => match o with
      | none => True
      | some m => Loaded (spec.le (nats frame.val)) readers q frame.length m ⦄ := by
  unfold windows windows_loop
  refine loop_run _ (fun x : Std.Array Std.U64 N × Std.Usize => N.val - x.2.val)
    (fun x => x.2.val ≤ N.val ∧ ∀ k < x.2.val,
      (x.1.val[k]!).val % 2 ^ ((readers.val[k]!).shift.val + 1) = 2 ^ (readers.val[k]!).shift.val ∧
      Reg (spec.le (nats frame.val)) (q k) (63 - (readers.val[k]!).shift.val) (x.1.val[k]!).val ∧
      (readers.val[k]!).pos.val + 8 ≤ frame.length)
    (fun _ (o : Option (Std.Array Std.U64 N)) => match o with
      | none => True
      | some m => Loaded (spec.le (nats frame.val)) readers q frame.length m)
    ?_ (Array.repeat N 0#u64, 0#usize) ⟨by simp, fun k hk => absurd hk (by simp)⟩
  rintro ⟨m, k⟩ ⟨hk, hd⟩
  dsimp only at hk hd ⊢
  unfold windows_loop.body
  split
  · rename_i hlt
    have hkN : k.val < N.val := by scalar_tac
    step as ⟨r, hr⟩
    have hrr : r = readers.val[k.val]! := by rw [hr, getElem!_pos _ _ (by simpa using hkN)]
    apply WP.spec_bind (reader_load_spec r frame (q k.val) (hrr ▸ hrd k.val hkN))
    rintro o ho
    cases o with
    | none =>
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, Steps, WP.spec_ok]
    | some R =>
      obtain ⟨h1, h2, h3⟩ := ho
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
      step*
      simp only [Steps]
      refine ⟨⟨by scalar_tac, fun k' hk' => ?_⟩, by scalar_tac, fun _ h => h⟩
      rw [a_post, Array.set_val_eq]
      by_cases hkk : k' = k.val
      · subst hkk
        rw [getElem!_pos _ _ (by simpa using hkN), List.getElem_set_self]
        rw [← hrr]
        exact ⟨h1, h2, h3⟩
      · rw [getElem!_set_ne' (Ne.symm hkk)]; exact hd k' (by scalar_tac)
  · simp only [Steps, WP.spec_ok]
    have : k.val = N.val := by scalar_tac
    exact fun k' hk' => hd k' (by omega)

theorem rounds_spec {N : Std.Usize} (ends ats : Std.Array Std.Usize N)
    (h : ∀ k < N.val, (ats.val[k]!).val ≤ (ends.val[k]!).val) :
    rounds ends ats ⦃ r => ∀ k < N.val, r.val ≤ ((ends.val[k]!).val - (ats.val[k]!).val - 6) / 10 ⦄ := by
  unfold rounds rounds_loop
  refine loop_run _ (fun x : Std.Usize × Std.Usize => N.val - x.2.val)
    (fun x => x.2.val ≤ N.val ∧ ∀ k < x.2.val, x.1.val ≤ ((ends.val[k]!).val - (ats.val[k]!).val - 6) / 10)
    (fun _ (r : Std.Usize) => ∀ k < N.val, r.val ≤ ((ends.val[k]!).val - (ats.val[k]!).val - 6) / 10)
    ?_ (core.num.Usize.MAX, 0#usize) ⟨by simp, fun k hk => absurd hk (by simp)⟩
  rintro ⟨r, k⟩ ⟨hk, hd⟩
  dsimp only at hk hd ⊢
  unfold rounds_loop.body
  split
  · rename_i hlt
    have hkN : k.val < N.val := by scalar_tac
    have hle := h k.val hkN
    step as ⟨e, he⟩
    step as ⟨a, ha⟩
    have hae : a.val ≤ e.val := by
      rw [ha, he, ← getElem!_pos _ _ (by simpa using hkN), ← getElem!_pos ends.val _ (by simpa using hkN)]
      exact hle
    have hroom : PAIR_ROOM.val = 16 := by unfold PAIR_ROOM; rfl
    have hadv : PAIR_ADVANCE.val = 10 := by unfold PAIR_ADVANCE; rfl
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    simp only [lift, bind_ok]
    step as ⟨room, hrm⟩
    step as ⟨k1, hk1⟩
    have hrv : (core.cmp.impls.OrdUsize.min r room).val = min r.val room.val :=
      core.cmp.impls.OrdUsize.min_val r room
    rw [sat_sub_val, hi2, hi3, hroom, hadv] at hrm
    refine ⟨⟨by dsimp only; omega, fun k' hk' => ?_⟩, by dsimp only; omega, fun _ h => h⟩
    dsimp only at hk' ⊢
    rw [hrv]
    by_cases hkk : k' = k.val
    · subst hkk
      have hev : e.val = (ends.val[k.val]!).val := by rw [he, getElem!_pos _ _ (by simpa using hkN)]
      have hav : a.val = (ats.val[k.val]!).val := by rw [ha, getElem!_pos _ _ (by simpa using hkN)]
      have h1 := min_le_right r.val room.val
      omega
    · exact le_trans (min_le_left _ _) (hd k' (by omega))
  · simp only [Steps, WP.spec_ok]
    have : k.val = N.val := by scalar_tac
    exact fun k' hk' => hd k' (by omega)

theorem moved_spec {N : Std.Usize} (before ats : Std.Array Std.Usize N) (r : Std.Usize)
    (h : ∀ k < N.val, (before.val[k]!).val + r.val ≤ (ats.val[k]!).val) :
    moved before ats r ⦃ b => b = true ⦄ := by
  unfold moved moved_loop
  refine loop_run _ (fun k : Std.Usize => N.val - k.val) (fun _ => True)
    (fun _ (b : Bool) => b = true) ?_ 0#usize trivial
  intro k _
  unfold moved_loop.body
  split
  · rename_i hlt
    have hkN : k.val < N.val := by scalar_tac
    have hk := h k.val hkN
    rw [getElem!_pos _ _ (by simpa using hkN), getElem!_pos ats.val _ (by simpa using hkN)] at hk
    have hmax : (before.val[k.val]'(by simpa using hkN)).val + r.val ≤ Usize.max := by
      have := (ats.val[k.val]'(by simpa using hkN)).hBounds; scalar_tac
    step*
    all_goals (try (exact ⟨trivial, by scalar_tac, fun _ h => h⟩))
    all_goals (simp only [Steps, WP.spec_ok]; exfalso; scalar_tac)
  · simp [Steps]

/-- After a round's five lookups, each reader moves down the bits its register read and each
part's place moves on by the symbols it wrote. -/
theorem advance_parts_spec {N : Std.Usize} (full : List Nat) (B F : Nat) (hc : Complete full B)
    (readers : Std.Array Reader N) (ats : Std.Array Std.Usize N) (marked : Std.Array Std.U64 N)
    (wr : Std.Array Std.Usize N) (lo a0 st q : Nat → Nat) (len : Nat) (hlen : len ≤ Usize.max)
    (hlo : ∀ k < N.val, 0 < lo k)
    (hrd : ∀ k < N.val, RdOk (readers.val[k]!) (q k) ∧ (readers.val[k]!).pos.val + 8 ≤ len)
    (hat : ∀ k < N.val, (ats.val[k]!).val + 10 ≤ Usize.max)
    (out : List MU)
    (hl : ∀ k < N.val, LLane full B F (lo k) (a0 k) (st k) (ats.val[k]!).val (q k) (readers.val[k]!).shift.val
      5 (marked.val[k]!).val (wr.val[k]!).val out) :
    Huffman.pair_windows_loop0_loop1 readers ats marked wr 0#usize ⦃ r => ∀ k < N.val,
      PLane full B F (lo k) (a0 k) (st k) (r.1.val[k]!) (r.2.val[k]!).val out ∧
      (ats.val[k]!).val + 5 ≤ (r.2.val[k]!).val ∧ (r.2.val[k]!).val ≤ (ats.val[k]!).val + 10 ⦄ := by
  unfold Huffman.pair_windows_loop0_loop1
  let T := Std.Array Reader N × Std.Array Std.Usize N × Std.Usize
  refine loop_run _ (fun x : T => N.val - x.2.2.val)
    (fun x => x.2.2.val ≤ N.val ∧ (∀ k < N.val, x.2.2.val ≤ k → x.1.val[k]! = readers.val[k]! ∧
        x.2.1.val[k]! = ats.val[k]!) ∧
      ∀ k < x.2.2.val, PLane full B F (lo k) (a0 k) (st k) (x.1.val[k]!) (x.2.1.val[k]!).val out ∧
        (ats.val[k]!).val + 5 ≤ (x.2.1.val[k]!).val ∧ (x.2.1.val[k]!).val ≤ (ats.val[k]!).val + 10)
    (fun _ (r : Std.Array Reader N × Std.Array Std.Usize N) => ∀ k < N.val,
      PLane full B F (lo k) (a0 k) (st k) (r.1.val[k]!) (r.2.val[k]!).val out ∧
      (ats.val[k]!).val + 5 ≤ (r.2.val[k]!).val ∧ (r.2.val[k]!).val ≤ (ats.val[k]!).val + 10)
    ?_ (readers, ats, 0#usize) ⟨by simp, fun _ _ _ => ⟨rfl, rfl⟩, fun k hk => absurd hk (by simp)⟩
  rintro ⟨rs, ps, i⟩ ⟨hi, hsame, hd⟩
  dsimp only at hi hsame hd ⊢
  unfold Huffman.pair_windows_loop0_loop1.body
  split
  · rename_i hlt
    have hiN : i.val < N.val := by scalar_tac
    obtain ⟨hrs, has⟩ := hsame i.val hiN (le_refl _)
    obtain ⟨L, c, l, hP, hst, hrun, hw, hc5, hd5, hl10, hpre⟩ := hl i.val hiN
    obtain ⟨hrdk, hposk⟩ := hrd i.val hiN
    have hq57 : 57 ≤ q i.val := by
      have h2 := hrdk.2.1
      have hW := w_eq_max
      rw [Nat.mod_eq_of_lt (by omega)] at h2
      have := hrdk.1; omega
    have hrsl : i.val < rs.val.length := by rw [rs.property]; exact hiN
    have hpsl : i.val < ps.val.length := by rw [ps.property]; exact hiN
    have hmkl : i.val < marked.val.length := by rw [marked.property]; exact hiN
    have hwrl : i.val < wr.val.length := by rw [wr.property]; exact hiN
    step as ⟨r, rback, hr, hrback⟩
    step as ⟨R, hR⟩
    have hrr : r = readers.val[i.val]! := by rw [hr, ← hrs, getElem!_pos rs.val i.val hrsl]
    have hRR : R.val = (marked.val[i.val]!).val := by rw [hR, getElem!_pos marked.val i.val hmkl]
    obtain ⟨hlen, hcB, hRm, hA⟩ := hrun
    have hc55 : c ≤ 55 := by omega
    have hsh7 := hrdk.1
    step with reader_advance_spec r (q i.val) c (by rw [hrr]; exact hrdk) R
      (by rw [hRR, hrr]; exact hRm) (by rw [hrr]; omega) (by omega) as ⟨r1, hr1⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have hi1v : i1.val = l.length := by rw [hi1, ← getElem!_pos wr.val i.val hwrl, ← hw]
    have hi2v : i2.val = (ats.val[i.val]!).val := by rw [hi2, ← getElem!_pos ps.val i.val hpsl, has]
    have hmx : i2.val + i1.val ≤ Usize.max := by have := hat i.val hiN; omega
    step as ⟨i3, hi3⟩
    step as ⟨a, ha⟩
    have hki : i.val + 1 ≤ Usize.max := by scalar_tac
    step as ⟨k1, hk1⟩
    have hrb : ∀ j, (rback r1).val[j]! = if j = i.val then r1 else rs.val[j]! := by
      intro j
      rw [hrback, Array.set_val_eq]
      by_cases hj : j = i.val
      · subst hj; rw [if_pos rfl, getElem!_pos _ _ (by simp only [List.length_set]; exact hrsl),
          List.getElem_set_self]
      · rw [if_neg hj, getElem!_set_ne' (Ne.symm hj)]
    have hab : ∀ j, a.val[j]! = if j = i.val then i3 else ps.val[j]! := by
      intro j
      rw [ha, Array.set_val_eq]
      by_cases hj : j = i.val
      · subst hj; rw [if_pos rfl, getElem!_pos _ _ (by simp only [List.length_set]; exact hpsl),
          List.getElem_set_self]
      · rw [if_neg hj, getElem!_set_ne' (Ne.symm hj)]
    refine ⟨⟨by dsimp only; omega, fun k hk hik => ?_, fun k hk => ?_⟩, by dsimp only; omega, fun _ h => h⟩
    · dsimp only at hik ⊢
      rw [hrb k, hab k, if_neg (by omega), if_neg (by omega)]
      exact hsame k hk (by omega)
    · dsimp only at hk ⊢
      rw [hrb k, hab k]
      by_cases hki' : k = i.val
      · subst hki'
        rw [if_pos rfl, if_pos rfl, hi3, hi2v, hi1v]
        refine ⟨⟨q i.val - c, L ++ l, hr1, ?_, by omega, ?_⟩, by omega, by omega⟩
        · rw [show (ats.val[i.val]!).val + l.length - st i.val = ((ats.val[i.val]!).val - st i.val) + l.length
            by omega]
          exact pos_run full B F (lo i.val) (a0 i.val) _ (q i.val) _ _ l.length c _ L l hc (hlo i.val hiN) hP
            ⟨hlen, hcB, hRm, hA⟩
        · simpa using hpre
      · rw [if_neg hki', if_neg hki']
        exact hd k (by omega)
  · simp only [Steps, WP.spec_ok]
    have : i.val = N.val := by scalar_tac
    exact fun k hk => hd k (by omega)

/-- A round's five lookups of every part. -/
theorem lookups_spec {N : Std.Usize} (full : List Nat) (B F : Nat) (hc : Complete full B)
    (hsym : ∀ x < 2 ^ B, ∀ s n, decodeWindow full B x = some (s, n) → s < 256)
    (ats : Std.Array Std.Usize N) (pairs : Std.Array Std.U32 2048#usize) (hpt : PairTable pairs full B)
    (last : Std.Usize) (out : Slice MU) (hlast : last.val + 16 = out.length)
    (lo a0 st ends q sh : Nat → Nat) (hg : Geom st ends ats out.length)
    (hlo : ∀ k < N.val, B ≤ lo k) (hsh : ∀ k < N.val, sh k ≤ 7)
    (marked : Std.Array Std.U64 N) (wr : Std.Array Std.Usize N)
    (hl : ∀ j < N.val, LLane full B F (lo j) (a0 j) (st j) (ats.val[j]!).val (q j) (sh j)
      0 (marked.val[j]!).val (wr.val[j]!).val out.val) :
    Huffman.pair_windows_loop0_loop0 out ats pairs last marked wr 0#usize ⦃ r =>
      r.1.length = out.length ∧ ∀ j < N.val, LLane full B F (lo j) (a0 j) (st j) (ats.val[j]!).val (q j) (sh j)
        5 (r.2.1.val[j]!).val (r.2.2.val[j]!).val r.1.val ⦄ := by
  unfold Huffman.pair_windows_loop0_loop0
  let T := Slice MU × Std.Array Std.U64 N × Std.Array Std.Usize N × Std.Usize
  refine loop_run _ (fun x : T => 5 - x.2.2.2.val)
    (fun x => x.2.2.2.val ≤ 5 ∧ x.1.length = out.length ∧ ∀ j < N.val,
      LLane full B F (lo j) (a0 j) (st j) (ats.val[j]!).val (q j) (sh j)
        x.2.2.2.val (x.2.1.val[j]!).val (x.2.2.1.val[j]!).val x.1.val)
    (fun _ (r : Slice MU × Std.Array Std.U64 N × Std.Array Std.Usize N) =>
      r.1.length = out.length ∧ ∀ j < N.val, LLane full B F (lo j) (a0 j) (st j) (ats.val[j]!).val (q j) (sh j)
        5 (r.2.1.val[j]!).val (r.2.2.val[j]!).val r.1.val)
    ?_ (out, marked, wr, 0#usize) ⟨by simp, rfl, hl⟩
  rintro ⟨o, mk, w, d⟩ ⟨hd, hol, hln⟩
  dsimp only at hd hol hln ⊢
  unfold Huffman.pair_windows_loop0_loop0.body
  split
  · rename_i hlt
    have hd5 : d.val < 5 := by simp [PAIR_LOOKUPS] at hlt; scalar_tac
    apply WP.spec_bind (lookup_parts_spec full B F hc hsym ats pairs hpt last o (by omega) lo a0 st ends q sh
      (by rw [hol]; exact hg) hlo hsh d.val hd5 mk w 0#usize (by simp)
      (fun j hj => by simpa using hln j hj))
    rintro ⟨o', mk', w'⟩ ⟨hol', hln'⟩
    dsimp only at hol' hln' ⊢
    step*
    simp only [Steps]
    refine ⟨⟨by scalar_tac, by omega, fun j hj => ?_⟩, by scalar_tac, fun _ h => h⟩
    rw [lookup1_post]; exact hln' j hj
  · simp only [Steps, WP.spec_ok]
    have : d.val = 5 := by simp [PAIR_LOOKUPS] at *; scalar_tac
    exact ⟨hol, fun j hj => this ▸ hln j hj⟩

/-- The parts lie in disjoint ranges of the output, in order. -/
def Apart (N : Nat) (st ends : Nat → Nat) (len : Nat) : Prop :=
  (∀ k < N, st k ≤ ends k ∧ ends k ≤ len) ∧ ∀ j k, j < k → k < N → ends j ≤ st k

theorem rdOk_eq (rd : Reader) (q q' : Nat) (h : RdOk rd q) (h' : RdOk rd q') : q = q' := by
  obtain ⟨-, h1, -⟩ := h
  obtain ⟨-, h2, -⟩ := h'
  omega

theorem plane_llane (full : List Nat) (B F lo a0 st atk : Nat) (rd : Reader) (out : List MU) (R : Nat)
    (q : Nat) (hq : RdOk rd q) (hl : PLane full B F lo a0 st rd atk out)
    (hR : R % 2 ^ (rd.shift.val + 1) = 2 ^ rd.shift.val) (hreg : Reg F q (63 - rd.shift.val) R) :
    LLane full B F lo a0 st atk q rd.shift.val 0 R 0 out := by
  obtain ⟨q', L, hq', hP, hst, hpre⟩ := hl
  have : q' = q := rdOk_eq rd q' q hq' hq
  subst this
  exact ⟨L, 0, [], hP, hst, run_zero full B F lo q' _ _ R hR (fun _ => hreg), rfl, le_refl _, le_refl _,
    le_refl _, by simpa using hpre⟩

theorem round_loop_spec {N : Std.Usize} (full : List Nat) (B : Nat) (hc : Complete full B)
    (hsym : ∀ x < 2 ^ B, ∀ s n, decodeWindow full B x = some (s, n) → s < 256)
    (frame : Slice Std.U8) (out : Slice MU) (readers : Std.Array Reader N) (ats : Std.Array Std.Usize N)
    (rn : Std.Usize) (pairs : Std.Array Std.U32 2048#usize) (hpt : PairTable pairs full B)
    (last : Std.Usize) (hlast : last.val + 16 = out.length)
    (lo a0 st ends : Nat → Nat) (hap : Apart N.val st ends out.length)
    (hroom : ∀ k < N.val, (ats.val[k]!).val + 10 * rn.val + 6 ≤ ends k)
    (hlo : ∀ k < N.val, 64 ≤ lo k)
    (hl : ∀ k < N.val, PLane full B (spec.le (nats frame.val)) (lo k) (a0 k) (st k) (readers.val[k]!)
      (ats.val[k]!).val out.val) :
    Huffman.pair_windows_loop0 frame out readers ats rn pairs last 0#usize ⦃ r =>
      r.2.1.length = out.length ∧ ∀ k < N.val,
        PLane full B (spec.le (nats frame.val)) (lo k) (a0 k) (st k) (r.2.2.1.val[k]!) (r.2.2.2.val[k]!).val r.2.1.val ∧
        (ats.val[k]!).val ≤ (r.2.2.2.val[k]!).val ∧ (r.2.2.2.val[k]!).val + 6 ≤ ends k ∧
        (r.1 = true → (ats.val[k]!).val + rn.val ≤ (r.2.2.2.val[k]!).val) ⦄ := by
  set F := spec.le (nats frame.val)
  have hB := hc.2.1
  unfold Huffman.pair_windows_loop0
  let T := Slice MU × Std.Array Reader N × Std.Array Std.Usize N × Std.Usize
  refine loop_run _ (fun x : T => rn.val - x.2.2.2.val)
    (fun x => x.2.2.2.val ≤ rn.val ∧ x.1.length = out.length ∧ ∀ k < N.val,
      PLane full B F (lo k) (a0 k) (st k) (x.2.1.val[k]!) (x.2.2.1.val[k]!).val x.1.val ∧
      (ats.val[k]!).val + 5 * x.2.2.2.val ≤ (x.2.2.1.val[k]!).val ∧
      (x.2.2.1.val[k]!).val + 10 * (rn.val - x.2.2.2.val) + 6 ≤ ends k)
    (fun _ (r : Bool × Slice MU × Std.Array Reader N × Std.Array Std.Usize N) =>
      r.2.1.length = out.length ∧ ∀ k < N.val,
        PLane full B F (lo k) (a0 k) (st k) (r.2.2.1.val[k]!) (r.2.2.2.val[k]!).val r.2.1.val ∧
        (ats.val[k]!).val ≤ (r.2.2.2.val[k]!).val ∧ (r.2.2.2.val[k]!).val + 6 ≤ ends k ∧
        (r.1 = true → (ats.val[k]!).val + rn.val ≤ (r.2.2.2.val[k]!).val))
    ?_ (out, readers, ats, 0#usize) ⟨by simp, rfl, fun k hk => ⟨hl k hk, by simp, by simpa using hroom k hk⟩⟩
  rintro ⟨o, rs, ps, rd⟩ ⟨hrd, hol, hln⟩
  dsimp only at hrd hol hln ⊢
  unfold Huffman.pair_windows_loop0.body
  split
  · rename_i hlt
    have hrn : rd.val < rn.val := by scalar_tac
    have hq : ∀ k < N.val, ∃ q, RdOk (rs.val[k]!) q := fun k hk => by
      obtain ⟨q, L, h, -⟩ := (hln k hk).1; exact ⟨q, h⟩
    choose qf hqf using hq
    let q : Nat → Nat := fun k => if h : k < N.val then qf k h else 0
    have hqk : ∀ k < N.val, RdOk (rs.val[k]!) (q k) := fun k hk => by simp only [q, dif_pos hk]; exact hqf k hk
    apply WP.spec_bind (lane_windows_spec frame rs q hqk)
    rintro om hom
    cases om with
    | none =>
      simp only [Steps, WP.spec_ok]
      refine ⟨hol, fun k hk => ⟨(hln k hk).1, by have := (hln k hk).2.1; omega, by have := (hln k hk).2.2; omega,
        fun h => by cases h⟩⟩
    | some m =>
      dsimp only
      simp only at hom
      have hB11 := hc.2.2.1
      have hg : Geom st ends ps o.length := by
        rw [hol]
        refine ⟨fun k hk => ⟨?_, ?_, (hap.1 k hk).2⟩, hap.2⟩
        · obtain ⟨_, _, _, _, hst, _⟩ := (hln k hk).1; exact hst
        · have := (hln k hk).2.2; have : 1 ≤ rn.val - rd.val := by omega
          omega
      have hll : ∀ j < N.val, LLane full B F (lo j) (a0 j) (st j) (ps.val[j]!).val (q j) (rs.val[j]!).shift.val
          0 (m.val[j]!).val ((Array.repeat N 0#usize).val[j]!).val o.val := by
        intro j hj
        have h0 : ((Array.repeat N 0#usize).val[j]!).val = 0 := by
          simp [Array.repeat, List.getElem!_replicate, hj]
        rw [h0]
        obtain ⟨h1, h2, -⟩ := hom j hj
        exact plane_llane full B F (lo j) (a0 j) (st j) _ (rs.val[j]!) o.val _ (q j) (hqk j hj) (hln j hj).1 h1 h2
      apply WP.spec_bind (lookups_spec full B F hc hsym ps pairs hpt last o (by omega) lo a0 st ends q
        (fun j => (rs.val[j]!).shift.val) hg (fun k hk => by have := hlo k hk; omega)
        (fun k hk => (hqk k hk).1) m _ hll)
      rintro ⟨o', mk', w'⟩ ⟨hol', hln'⟩
      dsimp only at hol' hln' ⊢
      have hlen : frame.length ≤ Usize.max := frame.property
      apply WP.spec_bind (advance_parts_spec full B F hc rs ps mk' w' lo a0 st q frame.length hlen
        (fun k hk => by have := hlo k hk; omega) (fun k hk => ⟨hqk k hk, (hom k hk).2.2⟩)
        (fun k hk => by
          have := (hln k hk).2.2; have := (hap.1 k hk).2; have : out.length ≤ Usize.max := out.property
          omega)
        o'.val hln')
      rintro ⟨rs', ps'⟩ hadv
      dsimp only at hadv ⊢
      have hrd1 : rd.val + 1 ≤ Usize.max := by scalar_tac
      step*
      refine ⟨⟨by dsimp only; omega, by dsimp only; rw [hol', hol], fun k hk => ⟨(hadv k hk).1, ?_, ?_⟩⟩,
        by dsimp only; omega, fun _ h => h⟩
      · dsimp only
        have := (hadv k hk).2.1; have := (hln k hk).2.1; rw [round1_post, Nat.mul_add]; omega
      · dsimp only
        have := (hadv k hk).2.2; have := (hln k hk).2.2; rw [round1_post]; omega
  · simp only [Steps, WP.spec_ok]
    have hrr : rd.val = rn.val := by scalar_tac
    refine ⟨hol, fun k hk => ⟨(hln k hk).1, by have := (hln k hk).2.1; omega, by have := (hln k hk).2.2; omega,
      fun _ => by have := (hln k hk).2.1; rw [hrr] at this; omega⟩⟩

theorem init_parts_spec {N : Std.Usize} (spans : Std.Array Span N) (out : Slice MU) (part : Std.Usize)
    (hNp : N.val * part.val ≤ Usize.max) (hsp : ∀ k < N.val, (spans.val[k]!).at.val + 7 ≤ Usize.max)
    (ends ats : Std.Array Std.Usize N) (readers : Std.Array Reader N) :
    Huffman.decode_paired_loop0 spans out part ends ats readers 0#usize ⦃ r => ∀ k < N.val,
      (r.1.val[k]!).val = min ((k + 1) * part.val) out.length ∧ (r.2.1.val[k]!).val = k * part.val ∧
      RdOk (r.2.2.val[k]!) (spans.val[k]!).at.val ⦄ := by
  unfold Huffman.decode_paired_loop0
  let T := Std.Array Std.Usize N × Std.Array Std.Usize N × Std.Array Reader N × Std.Usize
  refine loop_run _ (fun x : T => N.val - x.2.2.2.val)
    (fun x => x.2.2.2.val ≤ N.val ∧ ∀ k < x.2.2.2.val,
      (x.1.val[k]!).val = min ((k + 1) * part.val) out.length ∧ (x.2.1.val[k]!).val = k * part.val ∧
      RdOk (x.2.2.1.val[k]!) (spans.val[k]!).at.val)
    (fun _ (r : Std.Array Std.Usize N × Std.Array Std.Usize N × Std.Array Reader N) => ∀ k < N.val,
      (r.1.val[k]!).val = min ((k + 1) * part.val) out.length ∧ (r.2.1.val[k]!).val = k * part.val ∧
      RdOk (r.2.2.val[k]!) (spans.val[k]!).at.val)
    ?_ (ends, ats, readers, 0#usize) ⟨by simp, fun k hk => absurd hk (by simp)⟩
  rintro ⟨e, a0, rs, k⟩ ⟨hk, hd⟩
  dsimp only at hk hd ⊢
  unfold Huffman.decode_paired_loop0.body
  split
  · rename_i hlt
    have hkN : k.val < N.val := by scalar_tac
    have h1 : (k.val + 1) * part.val ≤ Usize.max := le_trans (Nat.mul_le_mul_right _ (by omega)) hNp
    have h2 : k.val * part.val ≤ Usize.max := le_trans (Nat.mul_le_mul_right _ (by omega)) h1
    have hsl : k.val < spans.val.length := by rw [spans.property]; exact hkN
    step*
    have hsk : s = spans.val[k.val]! := by rw [s_post, getElem!_pos spans.val k.val hsl]
    step with reader_new_spec s.at (by rw [hsk]; exact hsp k.val hkN) as ⟨r, hr⟩
    step as ⟨a2, ha2⟩
    have set_get : ∀ {α : Type} [Inhabited α] (l : List α) (v : α) (j : Nat), k.val < l.length →
        (l.set k.val v)[j]! = if j = k.val then v else l[j]! := by
      intro α _ l v j hl
      by_cases hj : j = k.val
      · subst hj; rw [if_pos rfl, getElem!_pos _ _ (by simp only [List.length_set]; exact hl),
          List.getElem_set_self]
      · rw [if_neg hj, getElem!_set_ne' (Ne.symm hj)]
    refine ⟨⟨by dsimp only; omega, fun j hj => ?_⟩, by dsimp only; omega, fun _ h => h⟩
    dsimp only at hj ⊢
    rw [a_post, a1_post, ha2, Array.set_val_eq, Array.set_val_eq, Array.set_val_eq,
      set_get _ _ _ (by rw [e.property]; exact hkN), set_get _ _ _ (by rw [a0.property]; exact hkN),
      set_get _ _ _ (by rw [rs.property]; exact hkN)]
    by_cases hjk : j = k.val
    · subst hjk
      rw [if_pos rfl, if_pos rfl, if_pos rfl, i3_post, core.cmp.impls.OrdUsize.min_val, i1_post, i_post,
        i4_post, Slice.len_val, ← hsk]
      exact ⟨rfl, rfl, hr⟩
    · rw [if_neg hjk, if_neg hjk, if_neg hjk]
      exact hd j (by omega)
  · simp only [Steps, WP.spec_ok]
    have : k.val = N.val := by scalar_tac
    exact fun k' hk' => hd k' (by omega)

theorem pair_windows_spec {N : Std.Usize} (self : Huffman) (full : List Nat) (B : Nat) (hc : Complete full B)
    (hsym : ∀ x < 2 ^ B, ∀ s n, decodeWindow full B x = some (s, n) → s < 256)
    (pairs : Std.Array Std.U32 2048#usize) (hpaired : self.paired = true) (hps : self.pairs = some pairs)
    (hpt : PairTable pairs full B)
    (frame : Slice Std.U8) (out : Slice MU) (readers : Std.Array Reader N) (ats : Std.Array Std.Usize N)
    (rn : Std.Usize) (lo a0 st ends : Nat → Nat) (hap : Apart N.val st ends out.length)
    (hroom : ∀ k < N.val, (ats.val[k]!).val + 10 * rn.val + 6 ≤ ends k)
    (hlo : ∀ k < N.val, 64 ≤ lo k)
    (hl : ∀ k < N.val, PLane full B (spec.le (nats frame.val)) (lo k) (a0 k) (st k) (readers.val[k]!)
      (ats.val[k]!).val out.val) :
    Huffman.pair_windows self frame out readers ats rn ⦃ r =>
      r.2.1.length = out.length ∧ ∀ k < N.val,
        PLane full B (spec.le (nats frame.val)) (lo k) (a0 k) (st k) (r.2.2.1.val[k]!) (r.2.2.2.val[k]!).val r.2.1.val ∧
        (ats.val[k]!).val ≤ (r.2.2.2.val[k]!).val ∧ (r.2.2.2.val[k]!).val + 6 ≤ ends k ∧
        (r.1 = true → (ats.val[k]!).val + rn.val ≤ (r.2.2.2.val[k]!).val) ⦄ := by
  unfold Huffman.pair_windows
  simp only [massert, hpaired, if_true, bind_ok, hps, Slice.len, lift]
  have hcs := Usize.checked_sub_bv_spec (Slice.len out) PAIR_ROOM
  revert hcs
  cases Usize.checked_sub (Slice.len out) PAIR_ROOM with
  | none =>
    intro _
    simp only [bind_ok, WP.spec_ok]
    exact ⟨by trivial, fun k hk => ⟨hl k hk, le_refl _, by have := hroom k hk; omega, fun h => by cases h⟩⟩
  | some last =>
    intro hcs
    obtain ⟨_, hlv, _⟩ := hcs
    simp only [bind_ok]
    have h16 : PAIR_ROOM.val = 16 := by unfold PAIR_ROOM; rfl
    have hlast : last.val + 16 = out.length := by
      rw [Slice.len_val] at hlv; scalar_tac
    exact round_loop_spec full B hc hsym frame out readers ats rn pairs hpt last hlast lo a0 st ends hap hroom hlo hl

end zstd_decoder
