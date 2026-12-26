import X509Verify.Proofs.RsaAlgorithm

/-!
# Subject public keys (RFC 5480 §2, RFC 8410 §4, RFC 8017 A.1.1, RFC 9881 §4)
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der

namespace X509Verify

/-! ## The RSA key policy -/

/-- The bit length of an integer from its octets, the first of them nonzero. -/
theorem bitLength_osn (l : List Std.U8) (hpos : 0 < l.length) (h0 : (l[0]!).val ≠ 0) :
    (core.num.U8.leading_zeros l[0]!).val < 8 ∧
      Rsa.Spec.bitLength (RsaVerify.osn l) =
        8 * l.length - (core.num.U8.leading_zeros l[0]!).val := by
  obtain ⟨z1, z2, z3⟩ := RsaVerify.leading_zeros_u8 _ h0
  set z := (core.num.U8.leading_zeros l[0]!).val
  refine ⟨z1, ?_⟩
  rw [show 8 * l.length - z = 8 * (l.length - 1) + (7 - z) + 1 by omega]
  have hs : RsaVerify.osn l = (l[0]!).val * 2 ^ (8 * (l.length - 1)) +
      RsaVerify.osn (l.drop 1) := by
    have : l = l[0]! :: l.drop 1 := by
      rw [getElem!_pos l 0 hpos, ← List.drop_eq_getElem_cons hpos, List.drop_zero]
    conv_lhs => rw [this]
    rw [RsaVerify.osn, List.length_drop, pow_mul]
    norm_num
  have hr := RsaVerify.osn_lt (l.drop 1)
  rw [List.length_drop, show (256 : Nat) = 2 ^ 8 by norm_num, ← pow_mul] at hr
  apply RsaVerify.bitLength_unique
  · rw [hs, Nat.add_comm (8 * _), pow_add]
    have := Nat.mul_le_mul_right (2 ^ (8 * (l.length - 1))) z2
    omega
  · rw [hs, show 8 * (l.length - 1) + (7 - z) + 1 = (7 - z + 1) + 8 * (l.length - 1) by omega,
      pow_add]
    have := Nat.mul_le_mul_right (2 ^ (8 * (l.length - 1))) (Nat.succ_le_of_lt z3)
    rw [Nat.succ_mul] at this
    omega

theorem modulus_size_loop_spec (c : Slice Std.U8) :
    signature.modulus_size_allowed_loop c 0#usize ⦃ i => i.val ≤ c.length ∧
      RsaVerify.osn (c.val.drop i.val) = RsaVerify.osn c.val ∧
      (i.val < c.length → (c.val[i.val]!).val ≠ 0) ⦄ := by
  unfold signature.modulus_size_allowed_loop
  apply loop.spec_decr_nat (fun (j : Std.Usize) => c.length - j.val)
    (fun j => j.val ≤ c.length ∧ RsaVerify.osn (c.val.drop j.val) = RsaVerify.osn c.val)
  · rintro j ⟨hj, heq⟩
    unfold signature.modulus_size_allowed_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : j.val < c.length := by scalar_tac
      rw [index_usize_spec c j hlt', bind_ok]
      split
      · rename_i hz
        step as ⟨k, hk⟩
        have hcons : RsaVerify.osn (c.val.drop j.val) = RsaVerify.osn (c.val.drop (j.val + 1)) := by
          rw [List.drop_eq_getElem_cons hlt', RsaVerify.osn]
          rw [getElem!_pos c.val j.val hlt'] at hz
          simp [hz]
        rw [hk]
        exact ⟨by omega, by rw [← hcons, heq], by omega⟩
      · rename_i hz
        simp only [WP.spec_ok]
        refine ⟨hj, heq, fun _ h => hz (UScalar.eq_of_val_eq ?_)⟩
        rw [h]; rfl
    · rename_i hlt
      simp only [WP.spec_ok]
      exact ⟨hj, heq, fun h => absurd h (by scalar_tac)⟩
  · simp

theorem modulus_size_allowed_spec (c : Slice Std.U8) :
    signature.modulus_size_allowed c ⦃ b =>
      b = decide (2048 ≤ Rsa.Spec.bitLength (RsaVerify.osn c.val) ∧
        Rsa.Spec.bitLength (RsaVerify.osn c.val) ≤ 8192) ⦄ := by
  unfold signature.modulus_size_allowed
  refine WP.spec_bind (modulus_size_loop_spec c) ?_
  rintro i ⟨hi, heq, hne⟩
  dsimp only
  step as ⟨n, hn⟩
  have hn' : n.val = c.length - i.val := by scalar_tac
  simp only [signature.MAX_RSA_MODULUS_BITS, signature.MIN_RSA_MODULUS_BITS]
  by_cases h0 : n = 0#usize
  · have hz : c.length - i.val = 0 := by rw [← hn', h0]; rfl
    have : c.val.drop i.val = [] := List.drop_eq_nil_of_le (by simp [Slice.length] at *; omega)
    rw [this] at heq
    simp only [h0, ite_true, WP.spec_ok, ← heq]
    rfl
  have hlt : i.val < c.length := by
    rcases Nat.lt_or_ge i.val c.length with h | h
    · exact h
    · exact absurd (UScalar.eq_of_val_eq (j := 0#usize) (hn'.trans (Nat.sub_eq_zero_of_le h))) h0
  have hd : (c.val.drop i.val)[0]! = c.val[i.val]! := by simp [List.getElem!_drop]
  have hl : (c.val.drop i.val).length = n.val := by rw [List.length_drop, hn']
  obtain ⟨z1, hb⟩ := bitLength_osn (c.val.drop i.val) (by rw [hl, hn']; exact Nat.sub_pos_of_lt hlt)
    (by rw [hd]; exact hne hlt)
  rw [heq, hd, hl] at hb
  rw [hd] at z1
  rw [ite_eq_right h0]
  step as ⟨m, hm⟩
  have hm' : m.val = 1024 := by rw [hm]
  split
  · rename_i hgt
    have : m.val < n.val := hgt
    simp only [WP.spec_ok]
    rw [hb]; symm; rw [decide_eq_false_iff_not]; omega
  · rename_i hgt
    have hle : ¬ m.val < n.val := hgt
    rw [hm'] at hle
    have hmax := RsaVerify.usize_max_ge
    have hpos : 0 < n.val := by rw [hn']; exact Nat.sub_pos_of_lt hlt
    step as ⟨b, hbb⟩
    rw [index_usize_spec c i hlt, bind_ok]
    generalize hz : core.num.U8.leading_zeros c.val[i.val]! = z at z1 hb ⊢
    have hc : (UScalar.cast .Usize z).val = z.val := by
      rw [UScalar.cast_val_mod_pow_greater_numBits_eq]
      rcases System.Platform.numBits_eq with h | h <;> simp [h]
    generalize hw : UScalar.cast .Usize z = w at hc
    simp only [lift, bind_ok, hw]
    have hge : w.val ≤ b.val := by omega
    refine WP.spec_bind (Usize.sub_spec hge) ?_
    intro r hr
    have hr' : r.val = 8 * n.val - z.val := by omega
    simp only [WP.spec_ok]
    rw [hb, ← hr', decide_eq_decide]
    constructor
    · intro h
      have : (2048#usize : Std.Usize).val ≤ r.val := h
      exact ⟨this, by omega⟩
    · rintro ⟨h, _⟩
      exact (show (2048#usize : Std.Usize).val ≤ r.val from h)

end X509Verify
