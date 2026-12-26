/-
The constant-time decode `ct_decode_pairs`, proven on the extracted code to return exactly what
the public `decode_pairs` returns: the same refusal word and the same bytes. Its word loop reads
eight digits at a time with `load_word` and takes each back out with `byte_of`; the barrier word
`zero` is `0`, so or-ing `flags & zero` into each word changes no digit.
-/
import CtHex.Proofs.Word

open Aeneas Aeneas.Std Result

namespace ct_hex

theorem digit_bound (ds : List Std.U8) (k : Nat) : (ds[k]! : Std.U8).val < 256 := by
  have := (ds[k]! : Std.U8).hBounds; scalar_tac

theorem ct_decode_inner_spec (digits : Slice Std.U8) (i : Std.Usize) (upper zero flags : Std.U32)
    (word : Std.U64) (bytes : Slice Std.U8) (pair : Std.Usize) (m : Nat)
    (hi : i.val = 4) (hz : zero.val = 0) (hb : bytes.length = 4) (hp : pair.val ≤ 4)
    (hw : word.val = le8 (fun j => digits.val[2 * m + j]!.val))
    (hf : flags.val = orAll (dw digits.val upper.val) (2 * m + 2 * pair.val))
    (ho : ∀ k < pair.val, bytes.val[k]!.val = pairByte digits.val upper.val (m + k)) :
    kernel.ct_decode_pairs_loop0_loop0 i upper zero flags word bytes pair ⦃ r =>
      r.2.length = 4 ∧
      r.1.val = orAll (dw digits.val upper.val) (2 * m + 8) ∧
      ∀ k < 4, r.2.val[k]!.val = pairByte digits.val upper.val (m + k) ⦄ := by
  unfold kernel.ct_decode_pairs_loop0_loop0
  apply loop.spec_decr_nat
    (fun (p : Std.U32 × Slice Std.U8 × Std.Usize) => 4 - p.2.2.val)
    (fun p => p.2.1.length = 4 ∧ p.2.2.val ≤ 4 ∧
      p.1.val = orAll (dw digits.val upper.val) (2 * m + 2 * p.2.2.val) ∧
      ∀ k < p.2.2.val, p.2.1.val[k]!.val = pairByte digits.val upper.val (m + k))
  · rintro ⟨fl, cur, pr⟩ ⟨hl, hpr, hfl, hk⟩
    simp only at hl hpr hfl hk ⊢
    unfold kernel.ct_decode_pairs_loop0_loop0.body
    split
    · rename_i hlt
      have hlt' : pr.val < 4 := by scalar_tac
      step*
      have hbd : ∀ j, (fun j => (digits.val[2 * m + j]! : Std.U8).val) j < 256 :=
        fun j => digit_bound _ _
      have hi3 : i3.val = word.val := by
        rw [i3_post, UScalar.val_or, i2_post, i1_post, UScalar.val_and, hz]; simp
      have hi9 : i9.val = word.val := by
        rw [i9_post, UScalar.val_or, i8_post, i7_post, UScalar.val_and, hz]; simp
      have hi5 : i5.val = (digits.val[2 * (m + pr.val)]! : Std.U8).val := by
        rw [i5_post, hi3, i4_post, hw, le8_byte _ hbd (2 * pr.val) (by omega)]
        simp only [Nat.mul_add]
      have hi11 : i11.val = (digits.val[2 * (m + pr.val) + 1]! : Std.U8).val := by
        rw [i11_post, hi9, i10_post, i4_post, hw, le8_byte _ hbd (2 * pr.val + 1) (by omega)]
        simp only [Nat.mul_add, Nat.add_assoc]
      have hhigh : high.val = dw digits.val upper.val (2 * (m + pr.val)) := by
        rw [high_post, hi5]; rfl
      have hlow : low.val = dw digits.val upper.val (2 * (m + pr.val) + 1) := by
        rw [low_post, hi11]; rfl
      refine ⟨by simp [s_post, hl], by omega, ?_, ?_, by omega⟩
      · rw [flags2_post, i12_post, UScalar.val_or, flags1_post, i6_post, UScalar.val_or, hfl,
          hhigh, hlow, pair1_post, show 2 * m + 2 * (pr.val + 1) = 2 * (m + pr.val) + 2 by ring,
          orAll_two, show 2 * m + 2 * pr.val = 2 * (m + pr.val) by ring, Nat.or_assoc]
      · intro k hk'
        by_cases hkk : k = pr.val
        · subst hkk
          simp_lists [s_post]
          rw [i15_post, i14_post, UScalar.val_or, i13_post, hhigh, hlow, pairByte, and_255,
            u32_size]
        · have h1 : k < pr.val := by omega
          have h2 := hk k h1
          have hkl : k < cur.val.length := by scalar_tac
          rw [getElem!_pos cur.val k hkl] at h2
          simp_lists [s_post]
          exact h2
    · rename_i hge
      rw [WP.spec_ok]
      have he : pr.val = 4 := by scalar_tac
      refine ⟨hl, by rw [hfl, he], fun k hk' => hk k (by omega)⟩
  · exact ⟨hb, hp, hf, ho⟩

theorem ct_decode_word_spec (digits out : Slice Std.U8) (upper zero flags : Std.U32)
    (at' : Std.Usize) (hz : zero.val = 0) (hlen : digits.length = 2 * out.length)
    (hmax : digits.length ≤ Usize.max / 2)
    (ha : at'.val % 2 = 0) (hal : at'.val ≤ digits.length)
    (hf : flags.val = orAll (dw digits.val upper.val) at'.val)
    (ho : ∀ k < at'.val / 2, out.val[k]!.val = pairByte digits.val upper.val k) :
    kernel.ct_decode_pairs_loop0 digits out upper zero flags at' ⦃ r =>
      r.1.length = out.length ∧ r.2.2.val % 2 = 0 ∧ r.2.2.val ≤ digits.length ∧
      r.2.1.val = orAll (dw digits.val upper.val) r.2.2.val ∧
      ∀ k < r.2.2.val / 2, r.1.val[k]!.val = pairByte digits.val upper.val k ⦄ := by
  unfold kernel.ct_decode_pairs_loop0
  apply loop.spec_decr_nat
    (fun (p : Slice Std.U8 × Std.U32 × Std.Usize) => digits.length - p.2.2.val)
    (fun p => p.1.length = out.length ∧ p.2.2.val % 2 = 0 ∧ p.2.2.val ≤ digits.length ∧
      p.2.1.val = orAll (dw digits.val upper.val) p.2.2.val ∧
      ∀ k < p.2.2.val / 2, p.1.val[k]!.val = pairByte digits.val upper.val k)
  · rintro ⟨cur, fl, a⟩ ⟨hl, hae, hale, hfl, hk⟩
    simp only at hl hae hale hfl hk ⊢
    unfold kernel.ct_decode_pairs_loop0.body ct_choice.barrier.hide
    simp only [kernel.WORD]
    step
    split
    · rename_i hle
      have hle' : a.val + 8 ≤ digits.length := by scalar_tac
      step*
      have h2m : 2 * (a.val / 2) = a.val := by omega
      apply WP.spec_bind (ct_decode_inner_spec digits i4 upper zero fl word bytes 0#usize
        (a.val / 2) (by simpa using i4_post) hz (by scalar_tac) (by simp)
        (by rw [word_post, h2m]) (by rw [hfl]; simp [h2m]) (by simp))
      rintro ⟨fl1, bytes1⟩ ⟨hb1, hfl1, hk1⟩
      simp only at hb1 hfl1 hk1
      step*
      refine ⟨by simp [bytes_post2, hl], by omega, by omega, ?_, ?_, by omega⟩
      · rw [hfl1, at1_post, h2m]
      · intro k hk'
        rw [bytes_post2, ← Slice.getElem!_Nat_eq]
        by_cases hkk : k < a.val / 2
        · rw [Slice.setSlice!_getElem!_prefix _ _ _ _ (by omega), Slice.getElem!_Nat_eq]
          exact hk k hkk
        · rw [Slice.setSlice!_getElem!_middle _ _ _ _ (by scalar_tac),
            List.getElem!_eq_getElem?_getD]
          have h1 := hk1 (k - i3.val) (by scalar_tac)
          rw [List.getElem!_eq_getElem?_getD] at h1
          rw [h1, i3_post]
          congr 1; omega
    · rename_i hgt
      rw [WP.spec_ok]
      exact ⟨hl, hae, hale, hfl, hk⟩
  · exact ⟨rfl, ha, hal, hf, ho⟩

theorem ct_decode_tail_spec (digits out : Slice Std.U8) (upper zero flags : Std.U32)
    (index : Std.Usize) (hz : zero.val = 0)
    (hlen : digits.length = 2 * out.length) (hi : index.val ≤ out.length)
    (hf : flags.val = orAll (dw digits.val upper.val) (2 * index.val))
    (ho : ∀ k < index.val, out.val[k]!.val = pairByte digits.val upper.val k) :
    kernel.ct_decode_pairs_loop1 digits out upper zero flags index ⦃ r =>
      r.2.length = out.length ∧
      r.1.val = orAll (dw digits.val upper.val) (2 * out.length) ∧
      ∀ k < out.length, r.2.val[k]!.val = pairByte digits.val upper.val k ⦄ := by
  unfold kernel.ct_decode_pairs_loop1
  apply loop.spec_decr_nat
    (fun (p : Slice Std.U8 × Std.U32 × Std.Usize) => out.length - p.2.2.val)
    (fun p => p.1.length = out.length ∧ p.2.2.val ≤ out.length ∧
      p.2.1.val = orAll (dw digits.val upper.val) (2 * p.2.2.val) ∧
      ∀ k < p.2.2.val, p.1.val[k]!.val = pairByte digits.val upper.val k)
  · rintro ⟨cur, fl, idx⟩ ⟨hl, hidx, hfl, hk⟩
    simp only at hl hidx hfl hk ⊢
    unfold kernel.ct_decode_pairs_loop1.body
    dsimp only
    split
    · rename_i hlt
      step*
      have hd1 : 2 * idx.val < digits.val.length := by scalar_tac
      have hd2 : 2 * idx.val + 1 < digits.val.length := by scalar_tac
      have hi6 : i6.val = i2.val := by
        rw [i6_post, i5_post, UScalar.val_or, i3_post, i4_post, UScalar.val_and, hz]
        simp only [Nat.and_zero, Nat.or_zero]
        exact Nat.mod_eq_of_lt (by scalar_tac)
      clear i6_post
      have hi13 : i13.val = i9.val := by
        rw [i13_post, i12_post, UScalar.val_or, i10_post, i11_post, UScalar.val_and, hz]
        simp only [Nat.and_zero, Nat.or_zero]
        exact Nat.mod_eq_of_lt (by scalar_tac)
      clear i13_post
      have hdw1 : dw digits.val upper.val (2 * idx.val) = high.val := by
        simp [high_post, hi6, dw, i2_post, i1_post, List.getElem?_eq_getElem hd1]
      have hdw2 : dw digits.val upper.val (2 * idx.val + 1) = low.val := by
        simp [low_post, hi13, dw, i9_post, i8_post, i1_post, List.getElem?_eq_getElem hd2]
      refine ⟨by simp [s_post, hl], by scalar_tac, ?_, ?_, by scalar_tac⟩
      · rw [flags2_post, i14_post, UScalar.val_or, flags1_post, i7_post, UScalar.val_or, hfl,
          index1_post, show 2 * (idx.val + 1) = 2 * idx.val + 2 by ring, orAll_two, hdw1, hdw2,
          Nat.or_assoc]
      · intro k hk'
        by_cases hkk : k = idx.val
        · subst hkk
          simp_lists [s_post]
          rw [i17_post, i16_post, UScalar.val_or, i15_post, pairByte, hdw1, hdw2, and_255,
            u32_size]
        · have h1 : k < idx.val := by scalar_tac
          have h2 := hk k h1
          have hkl : k < cur.val.length := by scalar_tac
          rw [getElem!_pos cur.val k hkl] at h2
          simp_lists [s_post]
          exact h2
    · rename_i hge
      rw [WP.spec_ok]
      have he : idx.val = out.length := by scalar_tac
      refine ⟨hl, by rw [hfl, he], fun k hk' => hk k (by omega)⟩
  · exact ⟨rfl, hi, hf, ho⟩

/-- `ct_decode_pairs` returns what `decode_pairs` returns. `hmax` is Rust's limit on a slice,
`isize::MAX` bytes, which keeps `at + WORD` from overflowing. -/
@[step] theorem ct_decode_pairs_spec (digits out : Slice Std.U8) (upper : Std.U32)
    (hlen : digits.length = 2 * out.length) (hmax : digits.length ≤ Usize.max / 2) :
    kernel.ct_decode_pairs digits out upper ⦃ r =>
      r.2.length = out.length ∧
      r.1.val = orAll (dw digits.val upper.val) digits.length ∧
      ∀ k < out.length, r.2.val[k]!.val = pairByte digits.val upper.val k ⦄ := by
  unfold kernel.ct_decode_pairs
  step*
  have hz : zero.val = 0 := by rw [zero_post]; rfl
  apply WP.spec_bind (ct_decode_word_spec digits out upper zero 0#u32 0#usize hz hlen hmax
    (by simp) (by simp) (by rfl) (by simp))
  rintro ⟨out1, flags, a⟩ ⟨hl1, hae, hale, hfl, hk⟩
  simp only at hl1 hae hale hfl hk
  step*
  apply WP.spec_mono (ct_decode_tail_spec digits out1 upper zero flags index hz
    (by rw [hl1]; exact hlen) (by scalar_tac) (by rw [hfl, index_post]; congr 1; omega)
    (fun k hk' => hk k (by scalar_tac)))
  rintro ⟨fl2, out2⟩ ⟨hl2, hfl2, hk2⟩
  refine ⟨by rw [hl2, hl1], by rw [hfl2, hl1, hlen], fun k hk' => hk2 k (by rw [hl1]; exact hk')⟩

end ct_hex
