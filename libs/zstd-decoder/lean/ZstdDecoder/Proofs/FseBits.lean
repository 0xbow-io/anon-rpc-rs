/-
The bit reads under `read_counts` and `fse_weights` (src/lib.rs) against RFC 8878 section 4.1.1:
`peek_bits` reads the description's bits from the bottom up, and `zeroes` the 2-bit repeat flags
that follow a probability of 0.
-/
module
public import ZstdDecoder.Proofs.Stream
public import ZstdDecoder.Proofs.Spread
public import ZstdDecoder.Spec.FseWeights
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
open zstd_decoder.spec

namespace zstd_decoder

theorem tail_loop_spec (data : Slice Std.U8) (first : Std.Usize) (w : Std.Array Std.U8 4#usize)
    (k : Std.Usize) (hk : k.val ≤ 4)
    (hw : w.val = (data.val.drop first.val).take k.val ++ List.replicate (4 - k.val) 0#u8)
    (hkl : k.val ≤ data.val.length - first.val) :
    tail_loop data first w k ⦃ a =>
      a.val = (data.val.drop first.val).take 4 ++ List.replicate (4 - min 4 (data.val.length - first.val)) 0#u8 ⦄ := by
  unfold tail_loop
  refine loop_run _ (fun x : Std.Array Std.U8 4#usize × Std.Usize => 4 - x.2.val)
    (fun x => x.2.val ≤ 4 ∧ x.2.val ≤ data.val.length - first.val ∧
      x.1.val = (data.val.drop first.val).take x.2.val ++ List.replicate (4 - x.2.val) 0#u8)
    (fun _ (a : Std.Array Std.U8 4#usize) => a.val = (data.val.drop first.val).take 4 ++
      List.replicate (4 - min 4 (data.val.length - first.val)) 0#u8)
    ?_ (w, k) ⟨hk, hkl, hw⟩
  rintro ⟨w, k⟩ ⟨hk, hkl, hw⟩
  dsimp only at hk hkl hw ⊢
  unfold tail_loop.body
  have hfin : ∀ k : Nat, k ≤ 4 → (k = 4 ∨ k = data.val.length - first.val) →
      k ≤ data.val.length - first.val →
      (data.val.drop first.val).take k ++ List.replicate (4 - k) 0#u8 =
        (data.val.drop first.val).take 4 ++ List.replicate (4 - min 4 (data.val.length - first.val)) 0#u8 := by
    intro k h4 hk hkl
    rcases hk with rfl | rfl
    · rw [min_eq_left hkl]
    · rw [min_eq_right (by omega), List.take_of_length_le (by simp),
        List.take_of_length_le (l := data.val.drop first.val) (by simp; omega)]
  split
  · rename_i hk4
    simp only [Slice.len_val]
    split
    · rename_i hf
      step as ⟨i2, hi2⟩
      split
      · rename_i hki
        have hkx : k.val < data.val.length - first.val := by simp [Slice.length] at hi2; scalar_tac
        step as ⟨i3, hi3⟩
        step as ⟨b, hb⟩
        step as ⟨a, ha⟩
        have hk4' : k.val < 4 := by scalar_tac
        have hkm : k.val + 1 ≤ Usize.max := by scalar_tac
        step as ⟨k1, hk1⟩
        have hbv : (List.drop first.val data.val)[k.val]? = some b := by
          rw [List.getElem?_drop, ← hi3, hb]; exact List.getElem?_eq_getElem _
        refine ⟨⟨by dsimp only; omega, by dsimp only; omega, ?_⟩, by dsimp only; omega, fun _ h => h⟩
        dsimp only
        rw [ha, Array.set_val_eq, hw, hk1]
        have hlt : (List.take k.val (List.drop first.val data.val)).length = k.val := by simp; omega
        rw [List.set_append_right _ _ (by omega), hlt, Nat.sub_self,
          show 4 - k.val = (3 - k.val) + 1 by omega, List.replicate_succ, List.set_cons_zero,
          List.take_succ, hbv, show 4 - (k.val + 1) = 3 - k.val by omega]
        simp
      · rename_i hki
        simp only [Steps, WP.spec_ok]
        rw [hw]; exact hfin k.val hk (Or.inr (by simp [Slice.length] at hi2; scalar_tac)) hkl
    · rename_i hf
      simp only [Steps, WP.spec_ok]
      rw [hw]; exact hfin k.val hk (Or.inr (by simp [Slice.length] at hf; omega)) hkl
  · simp only [Steps, WP.spec_ok]
    rw [hw]; exact hfin k.val hk (Or.inl (by scalar_tac)) hkl

/-- `window` gives the four bytes from `first`, 0 past the end. -/
theorem peek_window_spec (data : Slice Std.U8) (first : Std.Usize) :
    window data first ⦃ a => spec.le (nats a.val) = spec.le (nats data.val) / 256 ^ first.val % 256 ^ 4 ⦄ := by
  have hres : ∀ a : Std.Array Std.U8 4#usize, a.val = (data.val.drop first.val).take 4 ++
      List.replicate (4 - min 4 (data.val.length - first.val)) 0#u8 →
      spec.le (nats a.val) = spec.le (nats data.val) / 256 ^ first.val % 256 ^ 4 := by
    intro a ha
    rw [ha, show nats ((data.val.drop first.val).take 4 ++ List.replicate (4 - min 4 (data.val.length - first.val)) 0#u8)
      = nats ((data.val.drop first.val).take 4) ++ List.replicate (4 - min 4 (data.val.length - first.val)) 0 by
        simp [nats], le_zeros, le_take, le_drop]
  have htail : tail data first ⦃ a => spec.le (nats a.val) = spec.le (nats data.val) / 256 ^ first.val % 256 ^ 4 ⦄ := by
    unfold tail
    exact WP.spec_mono (tail_loop_spec data first _ 0#usize (by simp) (by simp [Array.repeat]) (by simp))
      (fun a ha => hres a ha)
  unfold window
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  by_cases hf : first.val ≤ data.length
  · simp only [hf, if_true, bind_ok, core.slice.Slice.first_chunk]
    by_cases h2 : (4#usize : Std.Usize).val ≤ (data.drop first).val.length
    · rw [dif_pos h2]
      simp only [bind_ok, WP.spec_ok]
      apply hres
      simp only [Array.make, Slice.drop]
      have : data.val.length - first.val ≥ 4 := by simp [Slice.drop] at h2; omega
      rw [min_eq_left this]; simp
    · rw [dif_neg h2]; simp only [bind_ok]; exact htail
  · simp only [hf, if_false, bind_ok]; exact htail

/-- `peek_bits` reads the `n` bits from bit `at` up, the forward read of section 4.1.1. -/
theorem peek_bits_spec (data : Slice Std.U8) (p : Std.Usize) (n : Std.U32) (hn : n.val ≤ 24) :
    peek_bits data p n ⦃ v => v.val = bitsAt (nats data.val) p.val n.val ⦄ := by
  unfold peek_bits
  step as ⟨i, hi⟩
  apply WP.spec_bind (peek_window_spec data i)
  intro a ha
  simp only [lift, bind_ok]
  step as ⟨i2, hi2⟩
  have hv : (core.num.U32.from_le_bytes a).val = spec.le (nats a.val) := by
    simp only [core.num.U32.from_le_bytes, UScalar.val, BitVec.toNat_cast]
    rw [fromLEBytes_toNat, leBits_map]
  step as ⟨i3, i3_post, _⟩
  step as ⟨i4, i4_post, _⟩
  have hi4v : i4.val = 2 ^ n.val := by
    rw [i4_post, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt]
    simp only [U32.size, U32.numBits, UScalarTy.U32_numBits_eq]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h1 : (1#u32 : Std.U32).val ≤ i4.val := by rw [hi4v]; simp
  step as ⟨i5, i5_post⟩
  have hi5v : i5.val = 2 ^ n.val - 1 := by rw [i5_post, hi4v]
  rw [UScalar.val_and, hi5v, Nat.and_two_pow_sub_one_eq_mod, i3_post, hv, ha, hi2, Nat.shiftRight_eq_div_pow, hi]
  unfold bitsAt
  have hr : p.val % 8 + n.val ≤ 32 := by omega
  rw [show (256 : Nat) ^ 4 = 2 ^ (p.val % 8) * 2 ^ (32 - p.val % 8) by
      rw [← Nat.pow_add, show p.val % 8 + (32 - p.val % 8) = 32 by omega]; norm_num,
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)),
    show (256 : Nat) ^ (p.val / 8) = 2 ^ (8 * (p.val / 8)) by rw [Nat.pow_mul],
    Nat.div_div_eq_div_mul, ← Nat.pow_add, show 8 * (p.val / 8) + p.val % 8 = p.val by omega]

/-- Bits at or past the end read as 0. -/
theorem bitsAt_past (l : List Std.U8) (p n : Nat) (h : 8 * l.length ≤ p) : bitsAt (nats l) p n = 0 := by
  unfold bitsAt
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le (le_lt l) (Nat.pow_le_pow_right (by norm_num) h))]
  rfl

/-- `zeroes` reads section 4.1.1's repeat flags as `zeroFlags` does, for a slice of `len` counts. -/
theorem zeroes_loop_spec (data : Slice Std.U8) (len : Std.Usize) (p syms : Std.Usize)
    (fuel : Nat) (acc : List Int) (hs : syms.val = acc.length) (hL : acc.length ≤ len.val)
    (hlen : len.val ≤ 256)
    (hf : len.val + 3 ≤ acc.length + 3 * fuel) (hp : p.val ≤ 8 * data.length + 14)
    (hm : 8 * data.length + 16 ≤ Usize.max) :
    zeroes_loop data p syms len ⦃ r =>
      match zeroFlags len.val (nats data.val) fuel p.val acc with
      | none => r.1 = .Err COUNTS
      | some (p', acc') => r.1 = .Ok () ∧ r.2.1.val = p' ∧ r.2.2.val = acc'.length ∧
          p' ≤ 8 * data.length + 16 ∧ acc'.length ≤ len.val + 2 ∧ acc.length ≤ acc'.length ⦄ := by
  unfold zeroes_loop
  refine loop_run _ (fun x : Std.Usize × Std.Usize => Usize.max - x.2.val)
    (fun x => ∃ f a, x.2.val = a.length ∧ a.length ≤ len.val ∧ len.val + 3 ≤ a.length + 3 * f ∧
      x.1.val ≤ 8 * data.length + 14 ∧ acc.length ≤ a.length ∧
      zeroFlags len.val (nats data.val) fuel p.val acc = zeroFlags len.val (nats data.val) f x.1.val a)
    (fun _ (r : core.result.Result Unit Error × Std.Usize × Std.Usize) =>
      match zeroFlags len.val (nats data.val) fuel p.val acc with
      | none => r.1 = .Err COUNTS
      | some (p', acc') => r.1 = .Ok () ∧ r.2.1.val = p' ∧ r.2.2.val = acc'.length ∧
          p' ≤ 8 * data.length + 16 ∧ acc'.length ≤ len.val + 2 ∧ acc.length ≤ acc'.length)
    ?_ (p, syms) ⟨fuel, acc, hs, hL, hf, hp, le_refl _, rfl⟩
  rintro ⟨q, sy⟩ ⟨f, a, hsy, hal, hfa, hq, hacc, heq⟩
  dsimp only at hsy hal hfa hq hacc heq ⊢
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  rw [heq]
  unfold zeroes_loop.body
  step with peek_bits_spec data q 2#u32 (by simp) as ⟨z, hz⟩
  have hz' : z.val = bitsAt (nats data.val) q.val 2 := by simpa using hz
  have hz4 : z.val < 4 := by rw [hz']; unfold bitsAt; exact Nat.mod_lt _ (by norm_num)
  have hqm : q.val + 2 ≤ Usize.max := by omega
  step as ⟨q1, hq1⟩
  simp only [lift, bind_ok]
  have hcz : (UScalar.cast .Usize z).val = z.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := usize_bits_ge32; omega)
  have hsym : sy.val + z.val ≤ Usize.max := by have := usize_bits_ge32; scalar_tac
  step as ⟨sy1, hsy1⟩
  have hsyv : sy1.val = a.length + z.val := by rw [hsy1, hcz, hsy]
  by_cases hz3 : z.val < 3
  · have hzlt : z < 3#u32 := by scalar_tac
    have hspec : zeroFlags len.val (nats data.val) (f' + 1) q.val a =
        some (q.val + 2, a ++ List.replicate z.val 0) := by
      simp only [zeroFlags]; rw [← hz', if_pos hz3]
    simp only [hzlt, if_true, hspec, Steps, WP.spec_ok]
    refine ⟨trivial, by rw [hq1], by rw [hsyv]; simp, by omega, by simp; omega, by simp; omega⟩
  · have hzlt : ¬ z < 3#u32 := by scalar_tac
    have hz3' : z.val = 3 := by omega
    have hqd : q.val < 8 * data.length := by
      by_contra hc
      have := bitsAt_past data.val q.val 2 (by simp [Slice.length] at hc ⊢; omega)
      omega
    simp only [hzlt, if_false]
    by_cases hgt : len.val < a.length + 3
    · have hspec : zeroFlags len.val (nats data.val) (f' + 1) q.val a = none := by
        simp only [zeroFlags]; rw [← hz', if_neg hz3, if_pos hgt]
      have hg : sy1 > len := by scalar_tac
      simp only [hg, if_true, hspec, malformed_counts, bind_ok, Steps, WP.spec_ok]
    · have hspec : zeroFlags len.val (nats data.val) (f' + 1) q.val a =
          zeroFlags len.val (nats data.val) f' (q.val + 2) (a ++ List.replicate 3 0) := by
        simp only [zeroFlags]; rw [← hz', if_neg hz3, if_neg hgt]
      have hg : ¬ sy1 > len := by scalar_tac
      simp only [hg, if_false, Steps, WP.spec_ok]
      refine ⟨⟨f', a ++ List.replicate 3 0, by rw [hsyv, hz3']; simp, by simp; omega,
        by simp; omega, by rw [hq1]; omega, by simp; omega, by rw [hq1, hspec]⟩,
        by have := usize_bits_ge32; scalar_tac, fun _ h => h⟩

end zstd_decoder
