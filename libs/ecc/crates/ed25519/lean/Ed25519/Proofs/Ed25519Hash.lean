/-
Ed25519's `hash` of `src/lib.rs`: SHA-512 over the concatenation of its three slices, on
sha2-hmac's proofs of the streaming hasher against FIPS 180-4.
-/
import Ed25519.Funs
import Ecc25519.Proofs.EdwardsMontgomery
import Sha2Hmac.Proofs.Hash512
import Ecc25519.Proofs.Scalar

open Aeneas Aeneas.Std Result

namespace ed25519

open _root_.ecc_25519

open Ecc25519 Ecc.Spec

/-- A wipe of an array of `Plain` items returns. -/
theorem wipe_spec {T : Type} {N : Std.Usize} (P : ct_wipe.wipe.Plain T) (d : T)
    (hd : P.coredefaultDefaultInst.default = ok d) (a : Array T N) :
    Array.Insts.Ct_wipeWipeWipe.wipe (ct_wipe.wipe.Wipe.Blanket P) a ⦃ _ => True ⦄ := by
  unfold Array.Insts.Ct_wipeWipeWipe.wipe ct_wipe.wipe.Wipe.Blanket
    ct_wipe.wipe.Wipe.Blanket.wipe
  simp only [hd, mapM_const, bind_ok, List.length_replicate]
  rw [dif_pos (by simp), WP.spec_ok]; trivial

theorem guard_set_spec : ecc_field.dit.dit_state.Guard.set ⦃ _ => True ⦄ := by
  unfold ecc_field.dit.dit_state.Guard.set
  exact (WP.spec_ok (p := fun _ => True) (() : ecc_field.dit.dit_state.Guard)).mpr trivial

theorem octets_ct_difference_spec (a b : Array Std.U8 32#usize) :
    Array.Insts.Ct_choiceTraitsCtEq.ct_difference U8.Insts.Ct_choiceTraitsCtEq a b
      ⦃ d => d.val = 0 ↔ a = b ⦄ := by
  unfold Array.Insts.Ct_choiceTraitsCtEq.ct_difference
  exact _root_.ct_choice.array_ct_difference_spec _
    (fun x y => _root_.ct_choice.u8_ct_difference_spec x y) a b

/-- SHA-512 over the specification's octet strings. -/
def sha512L (m : Bytes) : Bytes := (Sha2.Spec.Bytes.sha512 (Sha2Hmac.Model.bytes m)).data.toList

/-- A slice's octets. -/
def sOctets (s : Slice Std.U8) : Bytes := s.val.map w8

theorem w8_eq : Sha2Hmac.w8 = w8 := rfl

theorem bytes_toList (l : List UInt8) : (Sha2Hmac.Model.bytes l).data.toList = l := rfl

theorem hash_spec (first second message : Slice Std.U8)
    (hb : first.length + second.length + message.length < 2 ^ 64) :
    ed25519.hash first second message ⦃ r =>
      octets r = sha512L (sOctets first ++ sOctets second ++ sOctets message) ⦄ := by
  simp only [Slice.length] at hb
  unfold ed25519.hash
  step with Sha2Hmac.C512.sha512_new_spec as ⟨h0, hh0⟩
  step with Sha2Hmac.C512.sha512_update_spec _ [] h0 first hh0 (by simp; omega) as ⟨h1, hh1⟩
  step with Sha2Hmac.C512.sha512_update_spec _ _ h1 second hh1 (by simp; omega) as ⟨h2, hh2⟩
  step with Sha2Hmac.C512.sha512_update_spec _ _ h2 message hh2 (by simp; omega) as ⟨h3, hh3⟩
  apply WP.spec_mono (Sha2Hmac.C512.sha512_finalize_spec _ h3 hh3 (by simp; omega))
  intro r hr
  rw [w8_eq] at hr
  unfold sha512L sOctets octets
  rw [← bytes_toList (r.val.map w8), hr]
  simp

/-! ## Pruning -/

/-- The pruned secret scalar of RFC 8032 §5.1.5, bit by bit. -/
theorem prune_testBit (H n : Nat) :
    (H % 2 ^ 254 / 8 * 8 + 2 ^ 254).testBit n =
      ((decide (3 ≤ n) && (decide (n < 254) && H.testBit n)) || decide (n = 254)) := by
  have hv : H % 2 ^ 254 / 8 * 8 < 2 ^ 254 := by
    have := Nat.mod_lt H (show 0 < 2 ^ 254 by positivity)
    have := Nat.div_mul_le_self (H % 2 ^ 254) 8
    omega
  rw [show H % 2 ^ 254 / 8 * 8 + 2 ^ 254 = H % 2 ^ 254 / 8 * 8 + 1 * 2 ^ 254 by ring,
    ← or_disjoint _ _ _ hv, Nat.testBit_or, one_mul, Nat.testBit_two_pow,
    show (8 : Nat) = 2 ^ 3 by rfl, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow,
    Nat.testBit_mod_two_pow]
  by_cases h3 : 3 ≤ n
  · simp only [h3, decide_true, Bool.true_and, Nat.sub_add_cancel h3]
    by_cases h254 : n = 254
    · subst h254; simp
    · simp [h254, eq_comm]
  · have : n ≠ 254 := by omega
    simp [h3, this, eq_comm]

theorem prune_spec (half : Array Std.U8 32#usize) :
    ed25519.prune half ⦃ r => leNat r = leNat half % 2 ^ 254 / 8 * 8 + 2 ^ 254 ⦄ := by
  unfold ed25519.prune
  rw [show ecc_25519.scalar.SCALAR_BYTES = 32#usize by unfold ecc_25519.scalar.SCALAR_BYTES; rfl]
  step as ⟨b0, hb0⟩
  step as ⟨a0, ha0⟩
  step as ⟨h1, hh1⟩
  step as ⟨n31, hn31⟩
  step as ⟨b31, hb31⟩
  step as ⟨a31, ha31⟩
  step as ⟨h2, hh2⟩
  step as ⟨c31, hc31⟩
  step as ⟨o31, ho31⟩
  step as ⟨res, hres⟩
  have hn : n31.val = 31 := by rw [hn31]
  have hH : ∀ m, (half.val.getD m 0#u8).val = leNat half / 2 ^ (8 * m) % 256 :=
    fun m => (leNat_byte half m).symm
  have hlen : ∀ (a : Array Std.U8 32#usize), 31 < a.val.length := fun a => by
    rw [a.property]; decide
  have hlen0 : ∀ (a : Array Std.U8 32#usize), 0 < a.val.length := fun a => by
    rw [a.property]; decide
  have g1 : ∀ m, (h1.val.getD m 0#u8) = if m = 0 then a0 else half.val.getD m 0#u8 := by
    intro m; rw [hh1, Array.set_val_eq, show (0#usize).val = 0 from rfl,
      getD_set _ _ _ _ _ (hlen0 half)]
  have g2 : ∀ m, (h2.val.getD m 0#u8) = if m = 31 then a31 else h1.val.getD m 0#u8 := by
    intro m; rw [hh2, Array.set_val_eq, hn, getD_set _ _ _ _ _ (hlen h1)]
  have gr : ∀ m, (res.val.getD m 0#u8) = if m = 31 then o31 else h2.val.getD m 0#u8 := by
    intro m; rw [hres, Array.set_val_eq, hn, getD_set _ _ _ _ _ (hlen h2)]
  have vb0 : b0.val = leNat half / 2 ^ (8 * 0) % 256 := by
    rw [hb0, ← List.getD_eq_getElem (d := 0#u8)]; exact hH 0
  have vb31 : b31.val = leNat half / 2 ^ (8 * 31) % 256 := by
    rw [hb31, ← List.getD_eq_getElem (d := 0#u8), hn, g1 31,
      ite_eq_right_of_eq_false _ _ (eq_false (by decide)), hH 31]
  have vc31 : c31 = a31 := by
    rw [hc31, ← List.getD_eq_getElem (d := 0#u8), hn, g2 31]; simp
  generalize leNat half = H at hH vb0 vb31 ⊢
  apply leNat_of_bytes _ _ (by
    have := Nat.mod_lt H (show 0 < 2 ^ 254 by positivity)
    have := Nat.div_mul_le_self (H % 2 ^ 254) 8
    simp only [show (32#usize).val = 32 from rfl]; omega)
  intro m hm
  simp only [show (32#usize).val = 32 from rfl] at hm
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_byte, prune_testBit, gr m]
  by_cases h31 : m = 31
  · subst h31
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ho31, UScalar.val_or, Nat.testBit_or, vc31, ha31,
      UScalar.val_and, Nat.testBit_and, vb31, testBit_byte]
    generalize H.testBit (8 * 31 + j) = T
    by_cases hj : j < 8
    · interval_cases j <;> cases T <;> decide
    · have h1 : Nat.testBit 127 j = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 127 < 2 ^ 7)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have h2 : Nat.testBit 64 j = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 64 < 2 ^ 7)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [hj, h1, h2]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h31), g2 m, ite_eq_right_of_eq_false _ _ (eq_false h31),
      g1 m]
    by_cases h0 : m = 0
    · subst h0
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ha0, UScalar.val_and, Nat.testBit_and, vb0,
        testBit_byte]
      generalize H.testBit (8 * 0 + j) = T
      by_cases hj : j < 8
      · interval_cases j <;> cases T <;> decide
      · have h1 : Nat.testBit 248 j = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 248 < 2 ^ 8)
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
        simp [hj, h1]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0), hH m, testBit_byte]
      by_cases hj : j < 8
      · have e1 : 3 ≤ 8 * m + j := by omega
        have e2 : 8 * m + j < 254 := by omega
        have e3 : 8 * m + j ≠ 254 := by omega
        simp [hj, e1, e2, e3]
      · simp [hj]

/-! ## Key generation -/

theorem SB : ecc_25519.scalar.SCALAR_BYTES = 32#usize := by
  unfold ecc_25519.scalar.SCALAR_BYTES; rfl

theorem sha512_arr (h : Array Std.U8 64#usize) (m : List Std.U8)
    (hh : Sha2Hmac.Model.bytes (List.map Sha2Hmac.w8 h.val) =
      Sha2.Spec.Bytes.sha512 (Sha2Hmac.Model.bytes (List.map Sha2Hmac.w8 m))) :
    octets h = sha512L (m.map w8) := by
  unfold sha512L octets
  rw [← w8_eq, ← hh]
  rfl

theorem from_seed_spec (seed : Array Std.U8 32#usize) :
    ed25519.SigningKey.from_seed seed ⦃ sk =>
      octets sk.public =
        Ed25519.encodePoint (Ed25519.curve.smul (Ed25519.secretScalar (sha512L (octets seed)))
          Ed25519.curve.g) ∧
      octets sk.prefix = (sha512L (octets seed)).drop 32 ∧
      scalar.SRepr sk.scalar (Ed25519.secretScalar (sha512L (octets seed)) % Ed25519.L) ∧
      PtRepr sk.point
        (toPt (Ed25519.curve.smul (Ed25519.secretScalar (sha512L (octets seed))) Ed25519.curve.g)) ⦄ := by
  unfold ed25519.SigningKey.from_seed
  step with guard_set_spec
  step with Sha2Hmac.C512.sha512_new_spec as ⟨h0, hh0⟩
  simp only [lift, bind_ok]
  step with Sha2Hmac.C512.sha512_update_spec _ [] h0 seed.to_slice hh0 (by simp) as ⟨h1, hh1⟩
  step with Sha2Hmac.C512.sha512_finalize_spec _ h1 hh1 (by simp) as ⟨h, hh⟩
  have hH : octets h = sha512L (octets seed) := by
    rw [sha512_arr h _ hh]; simp [octets]
  simp only [Array.to_slice_mut, SB]
  step as ⟨s2, hs2v, hs2l⟩
  step as ⟨s3, hs3⟩
  step with prune_spec as ⟨pruned, hpr⟩
  step as ⟨s5, hs5v, hs5l⟩
  step as ⟨s6, hs6⟩
  step with mul_base_spec pruned as ⟨point, hpoint⟩
  step with compress_encode hpoint.proj as ⟨pub, hpub⟩
  step with scalar.from_bytes_reduced_spec pruned as ⟨sc, hsc⟩
  step with wipe_spec U8.Insts.Ct_wipeWipePlain 0#u8 rfl h
  step with wipe_spec U8.Insts.Ct_wipeWipePlain 0#u8 rfl
  step with wipe_spec U8.Insts.Ct_wipeWipePlain 0#u8 rfl pruned
  have hlen : h.val.length = 64 := h.property
  have hs : Ed25519.secretScalar (sha512L (octets seed)) = leNat pruned := by
    rw [hpr, ← hH, Ed25519.secretScalar, ← leInteger_octets]
    congr 3
    unfold octets
    rw [Array.from_slice_val _ _ (by rw [hs3, hs2v]; simp [hlen]), hs3, hs2v]
    simp [Ed25519.octets, List.map_take]
  rw [hs]
  refine ⟨hpub, ?_, hsc, hpoint⟩
  rw [← hH]
  unfold octets
  rw [Array.from_slice_val _ _ (by rw [hs6, hs5v]; simp [hlen]), hs6, hs5v]
  simp [List.map_drop]

end ed25519
