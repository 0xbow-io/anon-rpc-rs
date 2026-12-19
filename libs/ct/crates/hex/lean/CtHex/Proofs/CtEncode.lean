/-
The constant-time encode `ct_encode_pairs`, proven on the extracted code to write exactly what
the public `encode_pairs` writes. Its word loop reads eight bytes at a time with `load_word` and
takes each back out with `byte_of`.
-/
import CtHex.Proofs.CtDecode

open Aeneas Aeneas.Std Result

namespace ct_hex

theorem hexDigit_lt (upper : Bool) (k : Nat) (hk : k < 16) : hexDigit upper k < 256 :=
  (hexDigit_ascii upper k hk).trans (by decide)

theorem ct_encode_inner_spec (bytes : Slice Std.U8) (upper : Bool) (word : Std.U64)
    (digits : Slice Std.U8) (index : Std.Usize) (m : Nat)
    (hd : digits.length = 16) (hi : index.val ≤ 8)
    (hw : word.val = le8 (fun j => bytes.val[m + j]!.val))
    (ho : ∀ k < index.val,
      digits.val[2 * k]!.val = hexDigit upper (bytes.val[m + k]!.val >>> 4) ∧
      digits.val[2 * k + 1]!.val = hexDigit upper (bytes.val[m + k]!.val &&& 15)) :
    kernel.ct_encode_pairs_loop0_loop0 upper word digits index ⦃ r =>
      r.length = 16 ∧
      ∀ k < 8,
        r.val[2 * k]!.val = hexDigit upper (bytes.val[m + k]!.val >>> 4) ∧
        r.val[2 * k + 1]!.val = hexDigit upper (bytes.val[m + k]!.val &&& 15) ⦄ := by
  unfold kernel.ct_encode_pairs_loop0_loop0
  apply loop.spec_decr_nat
    (fun (p : Slice Std.U8 × Std.Usize) => 8 - p.2.val)
    (fun p => p.1.length = 16 ∧ p.2.val ≤ 8 ∧
      ∀ k < p.2.val,
        p.1.val[2 * k]!.val = hexDigit upper (bytes.val[m + k]!.val >>> 4) ∧
        p.1.val[2 * k + 1]!.val = hexDigit upper (bytes.val[m + k]!.val &&& 15))
  · rintro ⟨cur, idx⟩ ⟨hl, hidx, hk⟩
    simp only at hl hidx hk ⊢
    unfold kernel.ct_encode_pairs_loop0_loop0.body
    simp only [kernel.WORD]
    split
    · rename_i hlt
      have hlt' : idx.val < 8 := by scalar_tac
      have hbd : ∀ j, (fun j => (bytes.val[m + j]! : Std.U8).val) j < 256 :=
        fun j => digit_bound _ _
      have hbyte : ∀ i : Std.U8, i.val = (word.val >>> (8 * idx.val)) % 256 →
          i.val = (bytes.val[m + idx.val]! : Std.U8).val := by
        intro i hi'; rw [hi', hw, le8_byte _ hbd idx.val hlt']
      step*
      have hb : byte.val = (bytes.val[m + idx.val]! : Std.U8).val := by
        rw [byte_post]; exact hbyte i i_post
      have hi4 : i4.val = hexDigit upper ((bytes.val[m + idx.val]! : Std.U8).val >>> 4) := by
        rw [i4_post, i3_post, i2_post, i1_post, hb]
        exact Nat.mod_eq_of_lt (hexDigit_lt _ _ (nibble_high _))
      have hi9 : i9.val = hexDigit upper ((bytes.val[m + idx.val]! : Std.U8).val &&& 15) := by
        rw [i9_post, i8_post, i7_post, i6_post, UScalar.val_and, hb]
        exact Nat.mod_eq_of_lt (hexDigit_lt _ _ (nibble_low _))
      clear i4_post i9_post
      refine ⟨by simp [s_post, digits1_post, hl], by scalar_tac, ?_, by scalar_tac⟩
      intro k hk'
      by_cases hkk : k = idx.val
      · subst hkk
        constructor
        · simp_lists [s_post, digits1_post, i10_post, i5_post]
          exact hi4
        · simp_lists [s_post, digits1_post, i10_post, i5_post]
          exact hi9
      · have h1 : k < idx.val := by omega
        have h2 := hk k h1
        have hl1 : 2 * k < cur.val.length := by scalar_tac
        have hl2 : 2 * k + 1 < cur.val.length := by scalar_tac
        rw [getElem!_pos cur.val _ hl1, getElem!_pos cur.val _ hl2] at h2
        constructor
        · simp_lists [s_post, digits1_post, i10_post, i5_post]; exact h2.1
        · simp_lists [s_post, digits1_post, i10_post, i5_post]; exact h2.2
    · rename_i hge
      rw [WP.spec_ok]
      have he : idx.val = 8 := by scalar_tac
      exact ⟨hl, fun k hk' => hk k (by omega)⟩
  · exact ⟨hd, hi, ho⟩

theorem setSlice_prefix (s : Slice Std.U8) (s' : List Std.U8) (i j : Nat) (h : j < i) :
    (s.setSlice! i s').val[j]! = s.val[j]! := by
  have := Slice.setSlice!_getElem!_prefix s s' i j h
  simpa only [Slice.getElem!_Nat_eq] using this

theorem setSlice_middle (s : Slice Std.U8) (s' : List Std.U8) (i j : Nat)
    (h : i ≤ j ∧ j - i < s'.length ∧ j < s.length) :
    (s.setSlice! i s').val[j]! = s'[j - i]! := by
  have := Slice.setSlice!_getElem!_middle s s' i j h
  simpa only [Slice.getElem!_Nat_eq] using this

/-- The first `n` bytes of `bytes` are encoded at the front of `digits`. -/
def EncodedTo (upper : Bool) (bytes digits : List Std.U8) (n : Nat) : Prop :=
  ∀ k < n,
    digits[2 * k]!.val = hexDigit upper (bytes[k]!.val >>> 4) ∧
    digits[2 * k + 1]!.val = hexDigit upper (bytes[k]!.val &&& 15)

theorem ct_encode_word_spec (bytes out : Slice Std.U8) (upper : Bool) (at' : Std.Usize)
    (hlen : out.length = 2 * bytes.length) (hmax : out.length ≤ Usize.max / 2)
    (hal : at'.val ≤ bytes.length) (ho : EncodedTo upper bytes.val out.val at'.val) :
    kernel.ct_encode_pairs_loop0 bytes out upper at' ⦃ r =>
      r.1.length = out.length ∧ r.2.val ≤ bytes.length ∧
      EncodedTo upper bytes.val r.1.val r.2.val ⦄ := by
  unfold kernel.ct_encode_pairs_loop0
  apply loop.spec_decr_nat
    (fun (p : Slice Std.U8 × Std.Usize) => bytes.length - p.2.val)
    (fun p => p.1.length = out.length ∧ p.2.val ≤ bytes.length ∧
      EncodedTo upper bytes.val p.1.val p.2.val)
  · rintro ⟨cur, a⟩ ⟨hl, hale, hk⟩
    simp only at hl hale hk ⊢
    unfold kernel.ct_encode_pairs_loop0.body ct_choice.barrier.hide
    simp only [kernel.WORD]
    step
    split
    · rename_i hle
      have hle' : a.val + 8 ≤ bytes.length := by scalar_tac
      step*
      apply WP.spec_bind (ct_encode_inner_spec bytes upper word digits 0#usize a.val
        (by scalar_tac) (by simp) word_post (by simp))
      intro digits1 ⟨hd1, hk1⟩
      step*
      refine ⟨by simp [digits_post2, hl], by scalar_tac, ?_, by scalar_tac⟩
      intro k hk'
      rw [digits_post2]
      by_cases hkk : k < a.val
      · rw [setSlice_prefix _ _ _ _ (by scalar_tac), setSlice_prefix _ _ _ _ (by scalar_tac)]
        exact hk k hkk
      · have h1 := hk1 (k - a.val) (by scalar_tac)
        rw [show a.val + (k - a.val) = k by omega] at h1
        rw [setSlice_middle _ _ _ _ (by scalar_tac), setSlice_middle _ _ _ _ (by scalar_tac),
          i3_post, show 2 * k - 2 * a.val = 2 * (k - a.val) by omega,
          show 2 * k + 1 - 2 * a.val = 2 * (k - a.val) + 1 by omega]
        exact h1
    · rename_i hgt
      rw [WP.spec_ok]
      exact ⟨hl, hale, hk⟩
  · exact ⟨rfl, hal, ho⟩

theorem ct_encode_tail_spec (bytes out : Slice Std.U8) (upper : Bool) (index : Std.Usize)
    (hlen : out.length = 2 * bytes.length) (hi : index.val ≤ bytes.length)
    (ho : EncodedTo upper bytes.val out.val index.val) :
    kernel.ct_encode_pairs_loop1 bytes out upper index ⦃ r => Encodes upper bytes.val r.val ⦄ := by
  unfold kernel.ct_encode_pairs_loop1
  apply loop.spec_decr_nat
    (fun (p : Slice Std.U8 × Std.Usize) => bytes.length - p.2.val)
    (fun p => p.1.length = 2 * bytes.length ∧ p.2.val ≤ bytes.length ∧
      EncodedTo upper bytes.val p.1.val p.2.val)
  · rintro ⟨cur, idx⟩ ⟨hl, hidx, hk⟩
    simp only at hl hidx hk ⊢
    unfold kernel.ct_encode_pairs_loop1.body
    dsimp only
    split
    · have hb : idx.val < bytes.val.length := by scalar_tac
      step*
      have hbv : byte.val = (bytes.val[idx.val]! : Std.U8).val := by
        rw [byte_post, i2_post, i1_post, getElem!_pos bytes.val _ hb]
      have hi6 : i6.val = hexDigit upper ((bytes.val[idx.val]! : Std.U8).val >>> 4) := by
        rw [i6_post, i5_post, i4_post, i3_post, hbv]
        exact Nat.mod_eq_of_lt (hexDigit_lt _ _ (nibble_high _))
      have hi11 : i11.val = hexDigit upper ((bytes.val[idx.val]! : Std.U8).val &&& 15) := by
        rw [i11_post, i10_post, i9_post, i8_post, UScalar.val_and, hbv]
        exact Nat.mod_eq_of_lt (hexDigit_lt _ _ (nibble_low _))
      clear i6_post i11_post
      refine ⟨by simp [s_post, out1_post, hl], by scalar_tac, ?_, by scalar_tac⟩
      intro k hk'
      by_cases hkk : k = idx.val
      · subst hkk
        constructor
        · simp_lists [s_post, out1_post, i12_post, i7_post]
          rw [hi6, getElem!_pos bytes.val _ hb]
        · simp_lists [s_post, out1_post, i12_post, i7_post]
          rw [hi11, getElem!_pos bytes.val _ hb]
      · have h1 : k < idx.val := by scalar_tac
        have h2 := hk k h1
        have hl1 : 2 * k < cur.val.length := by scalar_tac
        have hl2 : 2 * k + 1 < cur.val.length := by scalar_tac
        have hbk : k < bytes.val.length := by scalar_tac
        rw [getElem!_pos cur.val _ hl1, getElem!_pos cur.val _ hl2,
          getElem!_pos bytes.val _ hbk] at h2
        constructor
        · simp_lists [s_post, out1_post, i12_post, i7_post]; exact h2.1
        · simp_lists [s_post, out1_post, i12_post, i7_post]; exact h2.2
    · rename_i hge
      rw [WP.spec_ok]
      have he : idx.val = bytes.length := by scalar_tac
      refine ⟨by simpa [Slice.length] using hl, fun k hk' => hk k (by scalar_tac)⟩
  · exact ⟨hlen, hi, ho⟩

/-- `ct_encode_pairs` writes what `encode_pairs` writes. `hmax` is Rust's limit on a slice,
`isize::MAX` bytes, which keeps `2 * (at + WORD)` from overflowing. -/
@[step] theorem ct_encode_pairs_spec (bytes out : Slice Std.U8) (upper : Bool)
    (hlen : out.length = 2 * bytes.length) (hmax : out.length ≤ Usize.max / 2) :
    kernel.ct_encode_pairs bytes out upper ⦃ r => Encodes upper bytes.val r.val ⦄ := by
  unfold kernel.ct_encode_pairs
  step*
  apply WP.spec_bind (ct_encode_word_spec bytes out upper 0#usize hlen hmax (by simp)
    (fun k hk => by simp at hk))
  rintro ⟨out1, a⟩ ⟨hl1, hale, hk⟩
  simp only at hl1 hale hk
  exact ct_encode_tail_spec bytes out1 upper a (by rw [hl1]; exact hlen) hale hk

end ct_hex
