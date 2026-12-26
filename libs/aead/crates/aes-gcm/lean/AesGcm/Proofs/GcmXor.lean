import AesGcm.Proofs.GcmCtr

/-!
# `xor_into` against SP 800-38D section 6.5 steps 6 and 7

`xor_into(chunk, keystream)` (`src/gcm.rs`) XORs a chunk of at most 16 octets with the leading
octets of the keystream block: a whole block through two `u128` values, a partial one octet by
octet.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.GcmXor

/-- `chunk'` is `chunk` XOR the leading octets of `ks`. -/
def XorOf (chunk chunk' : Slice Std.U8) (ks : Array Std.U8 16#usize) : Prop :=
  chunk'.length = chunk.length ∧
    ∀ j < chunk.length, (chunk'.val[j]!).bv = (chunk.val[j]!).bv ^^^ (ks.val[j]!).bv

theorem le_xor_byte (a b : Array Std.U8 16#usize) (k : Nat) (hk : k < 16) :
    ((core.num.U128.to_le_bytes (core.num.U128.from_le_bytes a ^^^ core.num.U128.from_le_bytes b)).val[k]!).bv =
      (a.val[k]!).bv ^^^ (b.val[k]!).bv := by
  have hla : a.val.length = 16 := by simp
  have hlb : b.val.length = 16 := by simp
  simp only [core.num.U128.to_le_bytes, core.num.U128.from_le_bytes, Std.Array.from_val]
  rw [List.getElem!_map_eq _ _ _ (by simp; omega)]
  apply (Byte.eq_iff _ _).mpr
  intro i hi
  simp only [Byte.testBit]
  rw [← Byte.testBit, BitVec.toLEBytes_getElem!_testBit _ _ _ hi]
  rw [show ∀ x y : Std.U128, U128.bv (x ^^^ y) = x.bv ^^^ y.bv from fun _ _ => rfl,
    BitVec.getElem!_eq_testBit_toNat, BitVec.toNat_xor, Nat.testBit_xor,
    BitVec.toNat_cast, BitVec.toNat_cast, ← BitVec.getElem!_eq_testBit_toNat,
    ← BitVec.getElem!_eq_testBit_toNat, BitVec.fromLEBytes_getElem!, BitVec.fromLEBytes_getElem!,
    show (8 * k + i) / 8 = k by omega, show (8 * k + i) % 8 = i by omega,
    List.getElem!_map_eq _ _ _ (show k < a.val.length by omega),
    List.getElem!_map_eq _ _ _ (show k < b.val.length by omega), BitVec.toNat_xor, Nat.testBit_xor]

theorem lset_self {α : Type} [Inhabited α] (l : List α) (j : Nat) (x : α) (h : j < l.length) :
    (l.set j x)[j]! = x := by
  simp [h]

theorem lset_ne {α : Type} [Inhabited α] (l : List α) (j m : Nat) (x : α) (h : m ≠ j) :
    (l.set j x)[m]! = l[m]! := by
  simp [List.getElem!_eq_getElem?_getD, Ne.symm h]

theorem xor_loop_spec (c0 : Slice Std.U8) (ks : Array Std.U8 16#usize) (chunk : Slice Std.U8)
    (i : Std.Usize) (hlen : c0.length ≤ 16) (hl : chunk.length = c0.length) (hi : i.val ≤ c0.length)
    (hlo : ∀ j < i.val, (chunk.val[j]!).bv = (c0.val[j]!).bv ^^^ (ks.val[j]!).bv)
    (hhi : ∀ j, i.val ≤ j → chunk.val[j]! = c0.val[j]!) :
    gcm.xor_into_loop chunk ks i ⦃ r => XorOf c0 r ks ⦄ := by
  unfold gcm.xor_into_loop
  apply loop.spec_decr_nat (fun (x : Slice Std.U8 × Std.Usize) => c0.length - x.2.val)
    (fun x => x.1.length = c0.length ∧ x.2.val ≤ c0.length ∧
      (∀ j < x.2.val, (x.1.val[j]!).bv = (c0.val[j]!).bv ^^^ (ks.val[j]!).bv) ∧
      ∀ j, x.2.val ≤ j → x.1.val[j]! = c0.val[j]!)
  · rintro ⟨t, j⟩ ⟨htl, hj, hlo', hhi'⟩
    simp only at htl hj hlo' hhi' ⊢
    unfold gcm.xor_into_loop.body
    dsimp only
    split
    · rename_i hlt
      have hj16 : j.val < 16 := by scalar_tac
      step*
      refine ⟨by simp_all, by scalar_tac, ?_, ?_, by scalar_tac⟩
      · intro m hm
        rw [s_post, i5_post] at *
        by_cases e : m = j.val
        · subst e
          simp only [Slice.set_val_eq]
          have e3 : i3 = t.val[j.val]! := by rw [i3_post, getElem!_pos]
          have e2 : i2 = ks.val[j.val]! := by rw [i2_post, getElem!_pos]
          rw [lset_self _ _ _ (by scalar_tac)]
          simp only [i4_post1, e3, e2, hhi' j.val le_rfl]
        · simp only [Slice.set_val_eq]
          rw [lset_ne _ _ _ _ e]
          exact hlo' m (by omega)
      · intro m hm
        rw [s_post, i5_post] at *
        simp only [Slice.set_val_eq]
        rw [lset_ne _ _ _ _ (by omega)]
        exact hhi' m (by omega)
    · simp only [WP.spec_ok]
      have : j.val = c0.length := by scalar_tac
      exact ⟨htl, fun m hm => hlo' m (by omega)⟩
  · exact ⟨hl, hi, hlo, hhi⟩

theorem try_from_spec (s : Slice Std.U8) :
    core.array.TryFromMutArraySlice.try_from 16#usize s ⦃ p =>
      (s.length = 16 → ∃ a : Array Std.U8 16#usize, a.val = s.val ∧ p.1 = .Ok a ∧
        ∀ b : Array Std.U8 16#usize, (p.2 (.Ok b)).val = b.val) ∧
      (s.length ≠ 16 → (∃ e, p.1 = .Err e) ∧ ∀ x, p.2 x = s) ⦄ := by
  unfold core.array.TryFromMutArraySlice.try_from
  split
  · rename_i h
    have h16 : s.length = 16 := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨fun _ => ⟨_, by simp, rfl, fun b => ?_⟩, fun h' => absurd h16 h'⟩
    have hb : b.length = s.length := by simp [h16]
    simp [hb]
  · rename_i h
    have h16 : s.length ≠ 16 := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨fun h' => absurd h' h16, fun _ => ⟨⟨(), trivial⟩, fun _ => trivial⟩⟩

/-- SP 800-38D section 6.5 steps 6 and 7 for one chunk of at most 16 octets. -/
@[step] theorem xor_into_spec (chunk : Slice Std.U8) (ks : Array Std.U8 16#usize)
    (hlen : chunk.length ≤ 16) :
    gcm.xor_into chunk ks ⦃ r => XorOf chunk r ks ⦄ := by
  unfold gcm.xor_into
  have hb : Slice.len chunk ≤ gcm.BLOCK_BYTES := by
    unfold gcm.BLOCK_BYTES; scalar_tac
  simp only [massert, hb, ↓reduceIte, bind_ok]
  step with try_from_spec chunk as ⟨r, back, hok, herr⟩
  by_cases h16 : chunk.length = 16
  · obtain ⟨a, ha, rfl, hback⟩ := hok h16
    simp only [core.num.U128.from_ne_bytes, core.num.U128.to_ne_bytes, lift, bind_ok, WP.spec_ok]
    refine ⟨by simp [Slice.length, hback, h16], fun j hj => ?_⟩
    rw [hback]
    have := le_xor_byte a ks j (by omega)
    rw [this, ha]
  · obtain ⟨⟨e, rfl⟩, hback⟩ := herr h16
    simp only
    rw [hback]
    exact xor_loop_spec chunk ks chunk 0#usize hlen rfl (by simp) (by simp) (by simp)

end AesGcm.GcmXor
