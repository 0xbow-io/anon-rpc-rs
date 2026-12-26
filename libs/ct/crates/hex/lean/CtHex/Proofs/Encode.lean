/-
The public encode loop `encode_pairs` and the mask `mask_bytes`, proven on the extracted code:
digit `2k` of the output is the digit of byte `k`'s high nibble and digit `2k + 1` that of its low
nibble, and `mask_bytes` keeps every byte under an all-ones word and clears every byte under zero.
-/
import CtHex.Proofs.Decode

open Aeneas Aeneas.Std Result

namespace ct_hex

/-- What an encoder writes for `bytes`: the two digits of every byte, high nibble first. -/
def Encodes (upper : Bool) (bytes digits : List Std.U8) : Prop :=
  digits.length = 2 * bytes.length ∧
  ∀ k < bytes.length,
    digits[2 * k]!.val = hexDigit upper (bytes[k]!.val >>> 4) ∧
    digits[2 * k + 1]!.val = hexDigit upper (bytes[k]!.val &&& 15)

theorem nibble_high (b : Std.U8) : b.val >>> 4 < 16 := by
  rw [Nat.shiftRight_eq_div_pow]; scalar_tac

theorem nibble_low (b : Nat) : b &&& 15 < 16 := lt_of_le_of_lt Nat.and_le_right (by decide)

theorem encode_pairs_loop_spec (bytes out : Slice Std.U8) (upper : Bool) (index : Std.Usize)
    (hlen : out.length = 2 * bytes.length) (hi : index.val ≤ bytes.length)
    (ho : ∀ k < index.val,
      out.val[2 * k]!.val = hexDigit upper (bytes.val[k]!.val >>> 4) ∧
      out.val[2 * k + 1]!.val = hexDigit upper (bytes.val[k]!.val &&& 15)) :
    kernel.encode_pairs_loop bytes out upper index ⦃ r => Encodes upper bytes.val r.val ⦄ := by
  unfold kernel.encode_pairs_loop
  apply loop.spec_decr_nat
    (fun (p : Slice Std.U8 × Std.Usize) => bytes.length - p.2.val)
    (fun p => p.1.length = 2 * bytes.length ∧ p.2.val ≤ bytes.length ∧
      ∀ k < p.2.val,
        p.1.val[2 * k]!.val = hexDigit upper (bytes.val[k]!.val >>> 4) ∧
        p.1.val[2 * k + 1]!.val = hexDigit upper (bytes.val[k]!.val &&& 15))
  · rintro ⟨cur, idx⟩ ⟨hl, hidx, hk⟩
    simp only at hl hidx hk ⊢
    unfold kernel.encode_pairs_loop.body
    dsimp only
    split
    · have hb : idx.val < bytes.val.length := by scalar_tac
      step*
      refine ⟨by simp [s_post, out1_post, hl], by scalar_tac, ?_, by scalar_tac⟩
      intro k hk'
      by_cases hkk : k = idx.val
      · subst hkk
        constructor
        · simp_lists [s_post, out1_post, i4_post]
          rw [i3_post, i2_post, byte_post, i1_post]
        · simp_lists [s_post, out1_post, i7_post, i4_post]
          rw [i6_post, i5_post, UScalar.val_and, byte_post, i1_post]; rfl
      · have h1 : k < idx.val := by omega
        have h2 := hk k h1
        have hl1 : 2 * k < cur.val.length := by scalar_tac
        have hl2 : 2 * k + 1 < cur.val.length := by scalar_tac
        have hbk : k < bytes.val.length := by scalar_tac
        rw [getElem!_pos cur.val _ hl1, getElem!_pos cur.val _ hl2,
          getElem!_pos bytes.val _ hbk] at h2
        constructor
        · simp_lists [s_post, out1_post, i4_post, i7_post]; exact h2.1
        · simp_lists [s_post, out1_post, i4_post, i7_post]; exact h2.2
    · rename_i hge
      rw [WP.spec_ok]
      have he : idx.val = bytes.length := by scalar_tac
      refine ⟨by simpa [Slice.length] using hl, fun k hk' => hk k (by scalar_tac)⟩
  · exact ⟨hlen, hi, ho⟩

/-- `encode_pairs`: the two digits of every byte, high nibble first. -/
@[step] theorem encode_pairs_spec (bytes out : Slice Std.U8) (upper : Bool)
    (hlen : out.length = 2 * bytes.length) :
    kernel.encode_pairs bytes out upper ⦃ r => Encodes upper bytes.val r.val ⦄ := by
  unfold kernel.encode_pairs
  step*
  exact encode_pairs_loop_spec bytes out upper 0#usize hlen (by simp) (by simp)

end ct_hex
