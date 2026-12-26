/-
The public decode loop `decode_pairs` and the scan `scan`, proven on the extracted code: the bit
they return is the or of every digit's `outside` bit, and byte `k` of the output is built from the
accepted values of digits `2k` and `2k + 1`. The constant-time loops (`CtDecode.lean`) reach the same shape over
`ct_digit_value`'s words. `Spec.lean` turns these exact results into the alphabet's terms.
-/
import CtHex.Proofs.Digit

open Aeneas Aeneas.Std Result

namespace ct_hex

/-- The or of `f j` for every `j < n`. -/
def orAll (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => orAll f n ||| f n

/-- The `ct_digit_value` word of digit `j` of `ds`. -/
def dw (ds : List Std.U8) (u j : Nat) : Nat := dvNat ds[j]!.val u

/-- The byte the constant-time kernel writes for digits `2k` and `2k + 1`. -/
def pairByte (ds : List Std.U8) (u k : Nat) : Nat :=
  ((dw ds u (2 * k) <<< 4) % 4294967296 ||| dw ds u (2 * k + 1)) &&& 255

/-- The `outside` bit of digit `j` of `ds`. -/
def ow (ds : List Std.U8) (f j : Nat) : Nat := obNat ds[j]!.val f

/-- The byte the public kernel writes for digits `2k` and `2k + 1`, from their accepted values. -/
def accPairByte (ds : List Std.U8) (k : Nat) : Nat :=
  (avNat ds[2 * k]!.val <<< 4) % 256 ||| avNat ds[2 * k + 1]!.val

theorem orAll_two (f : Nat → Nat) (n : Nat) :
    orAll f (2 * n + 2) = orAll f (2 * n) ||| (f (2 * n) ||| f (2 * n + 1)) := by
  show (orAll f (2 * n) ||| f (2 * n)) ||| f (2 * n + 1) = _
  rw [Nat.or_assoc]

theorem decode_pairs_loop_spec (digits out : Slice Std.U8) (fold : Std.U8)
    (flags : Std.U8) (index : Std.Usize)
    (hlen : digits.length = 2 * out.length) (hi : index.val ≤ out.length)
    (hf : flags.val = orAll (ow digits.val fold.val) (2 * index.val))
    (ho : ∀ k < index.val, out.val[k]!.val = accPairByte digits.val k) :
    kernel.decode_pairs_loop digits out fold flags index ⦃ r =>
      r.2.length = out.length ∧
      r.1.val = orAll (ow digits.val fold.val) (2 * out.length) ∧
      ∀ k < out.length, r.2.val[k]!.val = accPairByte digits.val k ⦄ := by
  unfold kernel.decode_pairs_loop
  apply loop.spec_decr_nat
    (fun (p : Slice Std.U8 × Std.U8 × Std.Usize) => out.length - p.2.2.val)
    (fun p => p.1.length = out.length ∧ p.2.2.val ≤ out.length ∧
      p.2.1.val = orAll (ow digits.val fold.val) (2 * p.2.2.val) ∧
      ∀ k < p.2.2.val, p.1.val[k]!.val = accPairByte digits.val k)
  · rintro ⟨cur, fl, idx⟩ ⟨hl, hidx, hfl, hk⟩
    simp only at hl hidx hfl hk ⊢
    unfold kernel.decode_pairs_loop.body
    dsimp only
    split
    · rename_i hlt
      step*
      have hlt' : idx.val < out.length := by scalar_tac
      have hd1 : 2 * idx.val < digits.val.length := by scalar_tac
      have hd2 : 2 * idx.val + 1 < digits.val.length := by scalar_tac
      have hh : high = digits.val[2 * idx.val]! := by
        simp [high_post, i1_post, List.getElem?_eq_getElem hd1]
      have hlo : low = digits.val[2 * idx.val + 1]! := by
        simp [low_post, i2_post, i1_post, List.getElem?_eq_getElem hd2]
      refine ⟨by simp [s_post, hl], by rw [index1_post]; omega, ?_, ?_, by omega⟩
      · rw [flags1_post, UScalar.val_or, i5_post, UScalar.val_or, hfl, i3_post, i4_post,
          index1_post, show 2 * (idx.val + 1) = 2 * idx.val + 2 by ring, orAll_two, hh, hlo]
        rfl
      · intro k hk'
        by_cases hkk : k = idx.val
        · subst hkk
          simp_lists [s_post]
          rw [i9_post, UScalar.val_or, i7_post, i6_post, i8_post, hh, hlo]
          simp [accPairByte, U8.size, U8.numBits]
        · have h1 : k < idx.val := by omega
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

/-- `decode_pairs`: the or of every digit's `outside` bit, and byte `k` from the accepted values of
digits `2k` and `2k + 1`. -/
@[step] theorem decode_pairs_spec (digits out : Slice Std.U8) (fold : Std.U8)
    (hlen : digits.length = 2 * out.length) :
    kernel.decode_pairs digits out fold ⦃ r =>
      r.2.length = out.length ∧
      r.1.val = orAll (ow digits.val fold.val) digits.length ∧
      ∀ k < out.length, r.2.val[k]!.val = accPairByte digits.val k ⦄ := by
  unfold kernel.decode_pairs
  step*
  rw [hlen]
  step with decode_pairs_loop_spec digits out fold 0#u8 0#usize hlen (by simp) (by rfl)
    (by simp)
  refine ⟨?_, ?_, ?_⟩ <;> assumption

theorem scan_loop_spec (digits : Slice Std.U8) (fold flags : Std.U8) (index : Std.Usize)
    (hi : index.val ≤ digits.length)
    (hf : flags.val = orAll (ow digits.val fold.val) index.val) :
    kernel.scan_loop digits fold flags index ⦃ r =>
      r.val = orAll (ow digits.val fold.val) digits.length ⦄ := by
  unfold kernel.scan_loop
  apply loop.spec_decr_nat
    (fun (p : Std.U8 × Std.Usize) => digits.length - p.2.val)
    (fun p => p.2.val ≤ digits.length ∧ p.1.val = orAll (ow digits.val fold.val) p.2.val)
  · rintro ⟨fl, idx⟩ ⟨hidx, hfl⟩
    simp only at hidx hfl ⊢
    unfold kernel.scan_loop.body
    dsimp only
    split
    · step*
      have hd : idx.val < digits.val.length := by scalar_tac
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [flags1_post, UScalar.val_or, hfl, i2_post, index1_post]
      simp [orAll, ow, i1_post, List.getElem?_eq_getElem hd]
    · rename_i hge
      rw [WP.spec_ok]
      have he : idx.val = digits.length := by scalar_tac
      show fl.val = _
      rw [hfl, he]
  · exact ⟨hi, hf⟩

/-- `scan`: the or of every digit's `outside` bit. -/
@[step] theorem scan_spec (digits : Slice Std.U8) (fold : Std.U8) :
    kernel.scan digits fold ⦃ r => r.val = orAll (ow digits.val fold.val) digits.length ⦄ :=
  scan_loop_spec digits fold 0#u8 0#usize (by simp) (by rfl)

end ct_hex
