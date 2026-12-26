/-
`read_counts` (src/lib.rs) against RFC 8878 section 4.1.1: the probabilities of an FSE table
description, each read in the fewest bits that still cover the points left, the description's
Accuracy_Log, and the bytes it takes.
-/
module
public import ZstdDecoder.Proofs.FseBits
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
open zstd_decoder.spec

namespace zstd_decoder

/-- The widths section 4.1.1 reads a value in, while `left` points are still to share. -/
theorem count_width (left : Nat) (h1 : 1 ≤ left) (h2 : left ≤ 512) :
    2 ^ Nat.log2 (left + 1) ≤ left + 1 ∧ left + 1 < 2 * 2 ^ Nat.log2 (left + 1) ∧
      Nat.log2 (left + 1) ≤ 9 := by
  refine ⟨Nat.log2_self_le (by omega), ?_, ?_⟩
  · have := @Nat.lt_log2_self (left + 1); rw [Nat.pow_succ] at this; omega
  · exact Nat.lt_succ_iff.mp ((Nat.log2_lt (by omega)).mpr (by omega))

/-- `countValue` stays within the points left plus one, in at most 10 bits. -/
theorem countValue_le (bytes : List Nat) (p left : Nat) (h1 : 1 ≤ left) (h2 : left ≤ 512) :
    (countValue bytes p left).1 ≤ left + 1 ∧ (countValue bytes p left).2 ≤ 10 := by
  obtain ⟨a, b, c⟩ := count_width left h1 h2
  have hv : bitsAt bytes p (Nat.log2 (left + 1) + 1) < 2 ^ (Nat.log2 (left + 1) + 1) := by
    unfold bitsAt; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [Nat.pow_succ] at hv
  unfold countValue
  simp only [Nat.add_sub_cancel, Nat.pow_succ]
  split
  · simp only; omega
  · split <;> simp only <;> omega


/-- `zeroFlags` only adds probabilities of 0. -/
theorem zeroFlags_zeros (cap : Nat) (bytes : List Nat) (fuel p : Nat) (acc : List Int) (p' : Nat)
    (acc' : List Int) (h : zeroFlags cap bytes fuel p acc = some (p', acc')) :
    ∃ k, acc' = acc ++ List.replicate k 0 := by
  induction fuel generalizing p acc with
  | zero => simp [zeroFlags] at h
  | succ f ih =>
    simp only [zeroFlags] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨_, h.2.symm⟩
    · split at h
      · simp at h
      · obtain ⟨k, hk⟩ := ih _ _ h
        exact ⟨3 + k, by rw [hk, List.append_assoc, List.replicate_add]⟩

theorem getD_append_one (a : List Int) (c : Int) (i : Nat) :
    (a ++ [c]).getD i 0 = if i = a.length then c else a.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD]
  rcases Nat.lt_trichotomy i a.length with h | h | h
  · rw [if_neg (by omega), List.getElem?_append_left h]
  · subst h; simp
  · rw [if_neg (by omega), List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_append_zeros (a : List Int) (k i : Nat) :
    (a ++ List.replicate k 0).getD i 0 = a.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge i a.length with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (l := a) h, List.getElem?_append_right h]
    simp only [List.getElem?_replicate]; split <;> rfl

theorem ints_set (cs : Slice Std.I16) (k : Std.Usize) (x : Std.I16) (i : Nat) :
    (ints (cs.set k x)).getD i 0 = if i = k.val ∧ k.val < cs.length then x.val else (ints cs).getD i 0 := by
  simp only [ints, Slice.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_set]
  by_cases h1 : i = k.val <;> by_cases h2 : k.val < cs.length <;> simp_all [Slice.length, eq_comm] <;> split <;> rfl

theorem i16_try_spec (x : Std.U32) (h : x.val ≤ 32767) :
    I16.Insts.CoreConvertTryFromU32TryFromIntError.try_from x ⦃ r =>
      ∃ y : Std.I16, r = .Ok y ∧ y.val = x.val ⦄ := by
  simp only [I16.Insts.CoreConvertTryFromU32TryFromIntError.try_from, tryFromI16, h, if_true,
    WP.spec_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [IScalar.val]
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  have : x.val % 2 ^ IScalarTy.I16.numBits = x.val := Nat.mod_eq_of_lt (by simp; omega)
  rw [this, if_pos (by simp; omega)]

/-- What `counts_of` gives for what `countsLoop` gives. -/
def CountsPost (cap len : Nat) (c : Counts)
    (r : core.result.Result (Std.Usize × Std.Usize) Error × Slice Std.I16) : Prop :=
  match c with
  | .ok cs p => (∃ sy q : Std.Usize, r.1 = .Ok (sy, q) ∧ sy.val = cs.length ∧ q.val = p) ∧
      r.2.length = cap ∧ (∀ i < cap, (ints r.2).getD i 0 = cs.getD i 0) ∧ cs.length ≤ cap ∧
      p ≤ 8 * len + 4
  | .malformed => r.1 = .Err COUNTS
  | .cut => r.1 = .Err CUT

theorem counts_of_loop_spec (data : Slice Std.U8) (counts : Slice Std.I16) (p : Std.Usize)
    (left : Std.U32) (syms : Std.Usize) (fuel : Nat) (acc : List Int)
    (hcap : counts.length ≤ 256) (hs : syms.val = acc.length) (hal : acc.length ≤ counts.length)
    (hc : ∀ i < counts.length, (ints counts).getD i 0 = acc.getD i 0)
    (hf : counts.length + 1 ≤ acc.length + fuel + 1)
    (hp : p.val ≤ 8 * data.length + 4) (hleft : left.val ≤ 512)
    (hm : 8 * data.length + 16 ≤ Usize.max) :
    counts_of_loop data counts p left syms ⦃ r =>
      CountsPost counts.length data.length
        (countsLoop counts.length (nats data.val) (fuel + 1) p.val left.val acc) r ⦄ := by
  unfold counts_of_loop
  generalize hT : countsLoop counts.length (nats data.val) (fuel + 1) p.val left.val acc = T
  have hlenc : ∀ c : Slice Std.I16, c.length = (ints c).length := fun c => by simp [ints, Slice.length]
  refine loop_run _ (fun x : Slice Std.I16 × Std.Usize × Std.U32 × Std.Usize => 1000 - x.2.2.2.val)
    (fun x => ∃ f a, x.2.2.2.val = a.length ∧ a.length ≤ counts.length + 2 ∧
      x.1.length = counts.length ∧
      (∀ i < counts.length, (ints x.1).getD i 0 = a.getD i 0) ∧
      counts.length + 1 ≤ a.length + f + 1 ∧ x.2.1.val ≤ 8 * data.length + 4 ∧ x.2.2.1.val ≤ 512 ∧
      T = countsLoop counts.length (nats data.val) (f + 1) x.2.1.val x.2.2.1.val a)
    (fun _ r => CountsPost counts.length data.length T r)
    ?_ (counts, p, left, syms) ⟨fuel, acc, hs, by omega, rfl, hc, hf, hp, hleft, hT.symm⟩
  rintro ⟨cs, q, l, sy⟩ ⟨f, a, hsy, hal, hcl, hcs, hfa, hq, hl, heq⟩
  dsimp only at hsy hal hcl hcs hfa hq hl heq ⊢
  unfold counts_of_loop.body
  have hlen : (Slice.len cs).val = counts.length := by simp [Slice.len, Slice.length] at hcl ⊢; exact hcl
  by_cases hl0 : l.val = 0
  · have hn : ¬ l > 0#u32 := by scalar_tac
    simp only [hn, if_false]
    simp only [countsLoop, hl0, if_true] at heq
    by_cases hgt : counts.length < a.length
    · have : sy > Slice.len cs := by scalar_tac
      simp only [hgt, if_true] at heq; subst heq
      simp only [this, if_true, malformed_counts, bind_ok, Steps, WP.spec_ok, CountsPost]
    · have : ¬ sy > Slice.len cs := by scalar_tac
      simp only [hgt, if_false] at heq; subst heq
      simp only [this, if_false, Steps, WP.spec_ok, CountsPost]
      exact ⟨⟨sy, q, rfl, hsy, rfl⟩, hcl, hcs, by omega, hq⟩
  · have hpos : l > 0#u32 := by scalar_tac
    simp only [hpos, if_true]
    obtain ⟨w1, w2, w3⟩ := count_width l.val (by omega) hl
    obtain ⟨cv1, cv2⟩ := countValue_le (nats data.val) q.val l.val (by omega) hl
    step as ⟨i, hi⟩
    have hi0 : i.val ≠ 0 := by omega
    simp only [core.num.U32.ilog2, hi0, if_false, bind_ok]
    have hlog : (⟨BitVec.ofNat _ (Nat.log2 i.val)⟩ : Std.U32).val = Nat.log2 (l.val + 1) := by
      simp only [UScalar.val, BitVec.toNat_ofNat, UScalarTy.numBits]
      rw [show i.bv.toNat = l.val + 1 from hi]; exact Nat.mod_eq_of_lt (by omega)
    step as ⟨bits, hbits⟩
    rw [hlog] at hbits
    step with peek_bits_spec data q bits (by omega) as ⟨v, hv⟩
    have hbl : bits.val = Nat.log2 (l.val + 1) + 1 := by rw [hbits]
    generalize hXg : 2 ^ Nat.log2 (l.val + 1) = X at w1 w2
    have hX32 : X < 2 ^ 32 := by
      rw [← hXg]; exact lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) w3) (by norm_num)
    have hX1 : 1 ≤ X := by rw [← hXg]; exact Nat.one_le_two_pow
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3, _⟩
    have hi3v : i3.val = X := by
      rw [hi3, Nat.shiftLeft_eq, Nat.one_mul, hi2, show bits.val - 1 = Nat.log2 (l.val + 1) by omega,
        hXg, Nat.mod_eq_of_lt]
      simpa [U32.size, U32.numBits, UScalarTy.U32_numBits_eq] using hX32
    have h1 : (1#u32 : Std.U32).val ≤ i3.val := by rw [hi3v]; simpa using hX1
    step as ⟨i4, hi4⟩
    simp only [lift, bind_ok]
    step as ⟨i5, hi5, _⟩
    have hi5v : i5.val = 2 * X := by
      rw [hi5, Nat.shiftLeft_eq, Nat.one_mul, hbl, Nat.pow_succ, hXg, Nat.mod_eq_of_lt]
      · ring
      · simp [U32.size, U32.numBits, UScalarTy.U32_numBits_eq]; omega
    have h2 : (2#u32 : Std.U32).val ≤ i5.val := by rw [hi5v]; simp; omega
    step as ⟨i6, hi6⟩
    have h3 : l.val ≤ i6.val := by rw [hi6, hi5v]; first | omega | (simp; omega)
    step as ⟨short, hshort⟩
    have hsv : short.val = 2 * X - 2 - l.val := by rw [hshort, hi6, hi5v]; try simp
    have hlowv : (v &&& i4).val = v.val % X := by
      rw [UScalar.val_and, hi4, hi3v, ← hXg, Nat.and_two_pow_sub_one_eq_mod]
    have hvlt : v.val < 2 * X := by
      rw [hv, bitsAt, hbl, Nat.pow_succ, hXg]
      have := Nat.mod_lt (le (nats data.val) / 2 ^ q.val) (show 0 < X * 2 by omega)
      omega
    have hcv : countValue (nats data.val) q.val l.val =
        if v.val % X < short.val then (v.val % X, bits.val - 1)
        else (if v.val < X then v.val else v.val - short.val, bits.val) := by
      unfold countValue
      simp only [Nat.add_sub_cancel]
      rw [← hbl, ← hv, hsv, show bits.val - 1 = Nat.log2 (l.val + 1) by omega, hXg, hbl,
        Nat.pow_succ, hXg, Nat.mul_comm X 2]
    have hcb : (UScalar.cast .Usize bits).val = bits.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := usize_bits_ge32; scalar_tac)
    refine WP.spec_bind (Pₘ := fun r : Std.Usize × Std.U32 =>
      r.1.val = q.val + (countValue (nats data.val) q.val l.val).2 ∧
        r.2.val = (countValue (nats data.val) q.val l.val).1) ?_ ?_
    · rw [hcv]
      by_cases hlt : v.val % X < short.val
      · have hlt' : (v &&& i4) < short := by scalar_tac
        simp only [hlt', if_true, hlt, lift, bind_ok]
        have hb1 : 1 ≤ (UScalar.cast .Usize bits).val := by omega
        step as ⟨i8, hi8⟩
        have hqm : q.val + i8.val ≤ Usize.max := by omega
        step as ⟨at2, hat2⟩
        exact ⟨by rw [hat2, hi8, hcb], hlowv⟩
      · have hlt' : ¬ (v &&& i4) < short := by scalar_tac
        simp only [hlt', if_false, hlt, lift, bind_ok]
        have hqm : q.val + (UScalar.cast .Usize bits).val ≤ Usize.max := by omega
        step as ⟨at2, hat2⟩
        by_cases heqv : v = v &&& i4
        · have hvx : v.val < X := by
            have := congrArg UScalar.val heqv; rw [hlowv] at this
            have := Nat.mod_lt v.val (show 0 < X by omega); omega
          simp only [heqv.symm, if_true, hvx, bind_ok, WP.spec_ok]
          exact ⟨by rw [hat2, hcb], trivial⟩
        · have hvx : ¬ v.val < X := by
            intro hvx; apply heqv; apply UScalar.eq_of_val_eq; rw [hlowv, Nat.mod_eq_of_lt hvx]
          have hsle : short.val ≤ v.val := by omega
          simp only [heqv, if_false, hvx]
          step as ⟨i8, hi8⟩
          exact ⟨by rw [hat2, hcb], hi8⟩
    · rintro ⟨at1, value1⟩ ⟨ha1, hv1⟩
      dsimp only at ha1 hv1
      have hv513 : value1.val ≤ 32767 := by omega
      step with i16_try_spec value1 hv513 as ⟨r, y, hr, hy⟩
      subst hr
      simp only [core.result.Result.expect, bind_ok]
      step as ⟨count, hcount⟩
      have hcnt : count.val = ((countValue (nats data.val) q.val l.val).1 : Int) - 1 := by
        rw [hcount, hy, hv1]; try simp
      simp only [countsLoop, hl0, if_false] at heq
      by_cases hsyl : counts.length ≤ a.length
      · have : sy ≥ Slice.len cs := by scalar_tac
        simp only [hsyl, if_true] at heq; subst heq
        simp only [this, if_true, malformed_counts, bind_ok, Steps, WP.spec_ok, CountsPost]
      · have hsyn : ¬ sy ≥ Slice.len cs := by scalar_tac
        simp only [hsyn, if_false]
        simp only [hsyl, if_false] at heq
        step as ⟨old, back, hold, hback⟩
        have hsy1 : sy.val + 1 ≤ Usize.max := by scalar_tac
        step as ⟨sy1, hsy1v⟩
        step as ⟨i9, hi9⟩
        try simp only [lift, bind_ok]
        have hi10 : (core.convert.num.FromU32U16.from i9).val = count.val.natAbs := by
          rw [core.convert.num.FromU32U16.from_val_eq, hi9]
        have hcs := U32.checked_sub_bv_spec l (core.convert.num.FromU32U16.from i9)
        revert hcs
        cases U32.checked_sub l (core.convert.num.FromU32U16.from i9) with
        | none =>
          intro hcs
          rw [hi10] at hcs
          have hgt : l.val < (((countValue (nats data.val) q.val l.val).1 : Int) - 1).natAbs := by
            rw [← hcnt]; exact hcs
          simp only [hgt, if_true] at heq; subst heq
          simp only [malformed_counts, bind_ok, Steps, WP.spec_ok, CountsPost]
        | some l1 =>
          intro hcs
          obtain ⟨hle, hl1, -⟩ := hcs
          dsimp only
          rw [hi10] at hle hl1
          have hgt : ¬ l.val < (((countValue (nats data.val) q.val l.val).1 : Int) - 1).natAbs := by
            rw [← hcnt]; omega
          simp only [hgt, if_false] at heq
          have hset_len : (back count).length = counts.length := by
            rw [hback]; simp [Slice.length] at hcl ⊢; exact hcl
          have hset : ∀ i < counts.length, (ints (back count)).getD i 0 =
              (a ++ [((countValue (nats data.val) q.val l.val).1 : Int) - 1]).getD i 0 := by
            intro i hi
            rw [hback, ints_set, getD_append_one, ← hsy, ← hcnt]
            by_cases hia : i = sy.val
            · rw [if_pos ⟨hia, by rw [hcl]; omega⟩, if_pos hia]
            · rw [if_neg (fun h => hia h.1), if_neg hia, hcs i hi]
          have hdl : (Slice.len data).val = data.length := by simp [Slice.len, Slice.length]
          have h8m : (Slice.len data).val * (8#usize : Std.Usize).val ≤ Usize.max := by
            have : (8#usize : Std.Usize).val = 8 := rfl
            rw [hdl, this]; omega
          have hnl : (nats data.val).length = data.length := by simp [nats, Slice.length]
          by_cases hc0 : count = 0#i16
          · have hc0' : ((countValue (nats data.val) q.val l.val).1 : Int) - 1 = 0 := by
              rw [← hcnt, hc0]; rfl
            rw [if_pos hc0]
            simp only [hc0', if_true, Int.natAbs_zero, Nat.sub_zero] at heq hset
            simp only [zeroes]
            have hbl : (Slice.len (back count)).val = counts.length := by
              simp [Slice.len, Slice.length] at hset_len ⊢; exact hset_len
            have hz := zeroes_loop_spec data (Slice.len (back count)) at1 sy1 (counts.length + 1)
              (a ++ [0]) (by rw [hsy1v, hsy]; simp) (by rw [hbl]; simp only [List.length_append, List.length_singleton, List.length_nil]; omega) (by rw [hbl]; omega)
              (by rw [hbl]; simp only [List.length_append, List.length_singleton, List.length_nil]; omega) (by rw [ha1]; omega) hm
            rw [hbl, ha1] at hz
            step with hz as ⟨r1, at2, sy2, hzr⟩
            revert hzr heq
            rcases hzf : zeroFlags counts.length (nats data.val) (counts.length + 1)
                (q.val + (countValue (nats data.val) q.val l.val).2) (a ++ [0]) with _ | ⟨p', acc'⟩
            · intro heq hzr
              subst heq
              try dsimp only at hzr
              subst hzr
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from, Steps, WP.spec_ok, CountsPost]
            · intro heq hzr
              obtain ⟨hr1, hat2, hsy2, hp', hacl, hacc⟩ := hzr
              subst hr1
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
              step as ⟨i13, hi13⟩
              obtain ⟨k0, hk0⟩ := zeroFlags_zeros _ _ _ _ _ _ _ hzf
              rw [hnl] at heq
              by_cases hcut : 8 * data.length < p'
              · have : at2 > i13 := by scalar_tac
                simp only [hcut, if_true] at heq; subst heq
                simp only [this, if_true, cut, bind_ok, Steps, WP.spec_ok, CountsPost]
              · have : ¬ at2 > i13 := by scalar_tac
                simp only [hcut, if_false] at heq
                simp only [this, if_false, Steps, WP.spec_ok]
                obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
                simp only [List.length_append, List.length_singleton, List.length_nil] at hacc
                refine ⟨⟨f', acc', by rw [hsy2], by omega, hset_len, ?_, by omega,
                  by omega, by rw [hl1]; omega, by rw [hat2, hl1, hc0]; simpa using heq⟩, by omega, fun _ h => h⟩
                intro i hi
                rw [hset i hi, hk0, getD_append_zeros]
          · have hc0' : ¬ ((countValue (nats data.val) q.val l.val).1 : Int) - 1 = 0 := by
              rw [← hcnt]; intro h; apply hc0; apply IScalar.eq_of_val_eq; rw [h]; rfl
            rw [if_neg hc0]
            simp only [hc0', if_false] at heq
            step as ⟨i12, hi12⟩
            rw [hnl] at heq
            by_cases hcut : 8 * data.length < q.val + (countValue (nats data.val) q.val l.val).2
            · have : at1 > i12 := by scalar_tac
              simp only [hcut, if_true] at heq; subst heq
              rw [if_pos this]
              simp only [cut, bind_ok, Steps, WP.spec_ok, CountsPost]
            · have : ¬ at1 > i12 := by
                intro h
                have h' : i12.val < at1.val := h
                have h8 : (8#usize : Std.Usize).val = 8 := rfl
                rw [hi12, hdl] at h'
                omega
              simp only [hcut, if_false] at heq
              rw [if_neg this]
              simp only [Steps, WP.spec_ok]
              obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
              refine ⟨⟨f', a ++ [((countValue (nats data.val) q.val l.val).1 : Int) - 1],
                by rw [hsy1v, hsy]; simp, by simp only [List.length_append, List.length_singleton, List.length_nil]; omega, hset_len, hset, by simp only [List.length_append, List.length_singleton, List.length_nil]; omega,
                by omega, by rw [hl1]; omega, by rw [hl1, ha1, hcnt]; exact heq⟩, by omega,
                fun _ h => h⟩


/-- `read_counts` reads a table description of at most `counts.length` symbols and Accuracy_Log
at most `max_log` as `readCounts` does (RFC 8878 section 4.1.1), into counts that start at 0, and
takes its bytes. -/
theorem read_counts_spec (bytes : Bytes) (counts : Slice Std.I16) (max_log : Std.U8)
    (hml : max_log.val ≤ 9) (hcap : counts.length ≤ 256) (h0 : ∀ c ∈ ints counts, c = 0)
    (hm : 8 * bytes.length + 16 ≤ Usize.max) :
    read_counts bytes counts max_log ⦃ r =>
      match readCounts counts.length max_log.val (nats bytes.val) with
      | .ok log cs used => (∃ l sy : _, r.1 = .Ok (l, sy) ∧ l.val = log ∧ sy.val = cs.length) ∧
          r.2.1.val = bytes.val.drop used ∧ r.2.2.length = counts.length ∧
          (∀ i < counts.length, (ints r.2.2).getD i 0 = cs.getD i 0) ∧ cs.length ≤ counts.length
      | .counts => r.1 = .Err COUNTS
      | .cut => r.1 = .Err CUT ⦄ := by
  unfold read_counts
  step with peek_bits_spec bytes 0#usize 4#u32 (by simp) as ⟨i, hi⟩
  have hi' : i.val = bitsAt (nats bytes.val) 0 4 := by simpa using hi
  have hi16 : i.val < 16 := by rw [hi']; unfold bitsAt; exact Nat.mod_lt _ (by norm_num)
  rw [u8_try_from_u32, if_pos (by omega)]
  simp only [core.result.Result.expect, bind_ok]
  have hcv : (UScalar.cast .U8 i).val = i.val := by rw [UScalar.cast_val_eq]; simp; omega
  step as ⟨log, hlog⟩
  rw [hcv] at hlog
  unfold readCounts
  simp only []
  rw [← hi', ← hlog]
  by_cases hgt : max_log.val < log.val
  · have : log > max_log := by scalar_tac
    simp only [this, if_true, hgt, WP.spec_ok]
  · have : ¬ log > max_log := by scalar_tac
    simp only [this, if_false, hgt]
    unfold counts_of
    have hl9 : log.val ≤ 9 := by omega
    step as ⟨left, hleft, _⟩
    have hlv : left.val = 2 ^ log.val := by
      rw [hleft, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt]
      exact lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hl9) (by simp [U32.size, U32.numBits])
    have h512 : left.val ≤ 512 := by
      rw [hlv]; exact le_trans (Nat.pow_le_pow_right (by norm_num) hl9) (by norm_num)
    have hc : ∀ i < counts.length, (ints counts).getD i 0 = ([] : List Int).getD i 0 := by
      intro i hi
      simp only [List.getD_nil]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [ints, Slice.length] at hi ⊢; omega)]
      exact h0 _ (List.getElem_mem _)
    apply WP.spec_bind (counts_of_loop_spec bytes counts 4#usize left 0#usize counts.length []
      hcap rfl (by simp) hc (by simp) (by simp) h512 hm)
    rintro ⟨r1, c1⟩ hpost
    have h4 : (4#usize : Std.Usize).val = 4 := rfl
    rw [hlv, h4] at hpost
    simp only [CountsPost] at hpost
    revert hpost
    rcases hcl : countsLoop counts.length (nats bytes.val) (counts.length + 1) 4 (2 ^ log.val) []
      with ⟨cs, p⟩ | _ | _
    · rintro ⟨⟨sy, q, hr1, hsy, hq⟩, hlen, hcs, hcsl, hp⟩
      try dsimp only at hr1 hlen hcs
      subst hr1
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with core.num.Usize.div_ceil.spec_bounds as ⟨d, hd⟩
      have hdv : d.val = (p + 7) / 8 := by
        omega
      step as ⟨r2, b1, hb1, hb2⟩
      have hnl : (nats bytes.val).length = bytes.val.length := by simp [nats]
      by_cases hcut : bytes.val.length < (p + 7) / 8
      · obtain ⟨rfl, rfl⟩ := hb2 (by omega)
        rw [hnl, if_pos hcut]
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      · obtain ⟨t, rfl, -, hrest⟩ := hb1 (by omega)
        rw [hnl, if_neg hcut]
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok]
        exact ⟨⟨log, sy, rfl, rfl, hsy⟩, by rw [hrest, hdv], hlen, hcs, hcsl⟩
    · intro h
      dsimp only at h
      subst h
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · intro h
      dsimp only at h
      subst h
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

end zstd_decoder
