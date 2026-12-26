import AesGcm.Proofs.BitslicedInverse
import AesGcm.Proofs.AesKey
import AesGcm.Proofs.GhashHash
import AesGcm.X86.Funs

/-!
# The portable `Aes128Dec` on x86_64 against FIPS 197's inverse cipher

On x86_64 without AES-NI, `Inverse::detect` keeps the bitsliced schedule of `KEYEXPANSION(key)`
(section 5.2) and `Aes128Dec::decrypt` calls `decrypt_sliced`, which runs `INVCIPHER()` (section
5.3, Algorithm 3) on the packed block. The inverse cipher's code is the wasm32 extraction's up to
the namespace, so its proofs are `BitslicedInverseWasm32`'s with `aes_gcm.wasm32` read as
`aes_gcm.x86`. The AES-NI branch is proved elsewhere.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.InvX86

open Aead.Spec AesGcm.Bitsliced AesGcm.BitslicedInverse

/-! ## `INVSUBBYTES()` -/

theorem inv_affine_spec (q : Std.Array Std.U64 8#usize) :
    x86.aes.inverse.inv_affine q ⦃ r => ∀ b < 8, ∀ p < 64,
      (word r b).getLsbD p = iaF (fun j => (word q j).getLsbD p) b ⦄ := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ := arr8 q
  unfold x86.aes.inverse.inv_affine
  step*
  intro b hb p hp
  simp only [Array.make_val, l8_0, l8_1, l8_2, l8_3, l8_4, l8_5, l8_6, l8_7] at *
  interval_cases b <;>
    simp [word_make, iaF, UScalar.bv_not, *]

theorem inv_affine_holds (q : Std.Array Std.U64 8#usize) (B : Nat → Aes.State) (hq : Holds q B) :
    x86.aes.inverse.inv_affine q ⦃ r => Holds r (fun k => (B k).map invAffByte) ⦄ :=
  WP.spec_mono (inv_affine_spec q) (fun r hr => holds_invAffine q r B hq hr)

/-- FIPS 197 section 5.3.2: `inv_sub_bytes` applies `INVSUBBYTES()` to each of the four sliced
states. -/
@[step] theorem inv_sub_bytes_holds (q : Std.Array Std.U64 8#usize) (B : Nat → Aes.State)
    (hq : Holds q B) :
    x86.aes.inverse.inv_sub_bytes q ⦃ r => Holds r (fun k => Aes.invSubBytes (B k)) ⦄ := by
  unfold x86.aes.inverse.inv_sub_bytes
  step with inv_affine_holds q B hq as ⟨q1, h1⟩
  step with sub_bytes_spec q1 _ h1 as ⟨q2, h2⟩
  apply WP.spec_mono (inv_affine_holds q2 _ h2)
  intro r hr
  simpa only [invSubBytes_eq] using hr

/-! ## `INVSHIFTROWS()` -/

theorem inv_shift_rows_spec (q : Std.Array Std.U64 8#usize) :
    x86.aes.inverse.inv_shift_rows q ⦃ r => ∀ b < 8, word r b = isrW (word q b) ⦄ := by
  unfold x86.aes.inverse.inv_shift_rows x86.aes.inverse.inv_shift_rows_loop
  apply loop.spec_decr_nat (fun (x : Std.Array Std.U64 8#usize × Std.Usize) => 8 - x.2.val)
    (fun x => x.2.val ≤ 8 ∧ ∀ b < 8,
      word x.1 b = if b < x.2.val then isrW (word q b) else word q b)
  · rintro ⟨t, j⟩ ⟨hj, ht⟩
    simp only at hj ht ⊢
    unfold x86.aes.inverse.inv_shift_rows_loop.body
    split
    · rename_i hlt
      have hj8 : j.val < 8 := by scalar_tac
      step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro b hb
      rw [a_post, word_set _ _ _ _ hb]
      by_cases e : j.val = b
      · subst e
        have h1 := ht j.val hb
        simp only [lt_irrefl, ↓reduceIte] at h1
        simp only [↓reduceIte, show j.val < i20.val by omega]
        rw [← h1, word_getElem' _ _ hj8, ← x_post]
        simp only [isrW, *]
        rfl
      · simp only [e, ↓reduceIte]
        rw [ht b hb]
        by_cases h2 : b < j.val
        · simp [h2, show b < i20.val by omega]
        · simp [h2, show ¬ b < i20.val by omega]
    · simp only [WP.spec_ok]
      have : j.val = 8 := by scalar_tac
      intro b hb
      rw [ht b hb, this]
      simp [hb]
  · refine ⟨by simp, ?_⟩
    intro b hb
    simp

/-- FIPS 197 section 5.3.1: `inv_shift_rows` applies `INVSHIFTROWS()` to each of the four sliced
states. -/
@[step] theorem inv_shift_rows_holds (q : Std.Array Std.U64 8#usize) (B : Nat → Aes.State)
    (hq : Holds q B) :
    x86.aes.inverse.inv_shift_rows q ⦃ r => Holds r (fun k => Aes.invShiftRows (B k)) ⦄ :=
  WP.spec_mono (inv_shift_rows_spec q) (fun r hr => holds_invShiftRows q r B hq hr)

/-! ## `INVMIXCOLUMNS()` -/

local instance : Std.Associative (α := Bool) (· ^^ ·) := ⟨Bool.xor_assoc⟩
local instance : Std.Commutative (α := Bool) (· ^^ ·) := ⟨Bool.xor_comm⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem inv_mix_columns_spec (q : Std.Array Std.U64 8#usize) :
    x86.aes.inverse.inv_mix_columns q ⦃ r => ∀ b < 8, ∀ p < 64, (word r b).getLsbD p =
      imF (fun d j => (word q j).getLsbD ((p + 16 * d) % 64)) b ⦄ := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ := arr8 q
  unfold x86.aes.inverse.inv_mix_columns
    x86.aes.inverse.inv_mix_columns.closure.Insts.CoreOpsFunctionFnTupleU64U64.call
  step*
  intro b hb p hp
  simp only [Array.make_val] at *
  simp only [l8_0, l8_1, l8_2, l8_3, l8_4, l8_5, l8_6, l8_7] at *
  subst_vars
  have h16 : (16#u32 : Std.U32).val = 16 := rfl
  have h32 : (32#u32 : Std.U32).val = 32 := rfl
  rw [show p = p % 64 from (Nat.mod_eq_of_lt hp).symm]
  simp only [word_make]
  interval_cases b <;>
    simp only [l8!_0, l8!_1, l8!_2, l8!_3, l8!_4, l8!_5, l8!_6, l8!_7, *, rot_bv,
      BitVec.getLsbD_xor, rotR_bit _ 16 (by decide),
      rotR_bit _ 32 (by decide)] <;>
    simp (config := {decide := true}) only [imF, mulF, xorL, c9, c11, c13, c14,
      List.getElem!_cons_succ, List.getElem!_cons_zero, Nat.mod_add_mod, Nat.add_assoc,
      Nat.reduceAdd, Nat.reduceMul,
      Nat.mul_zero, Nat.add_zero, Nat.mod_mod, Bool.xor_false, ubit] <;> ac_rfl

/-- FIPS 197 section 5.3.3: `inv_mix_columns` applies `INVMIXCOLUMNS()` to each of the four
sliced states. -/
@[step] theorem inv_mix_columns_holds (q : Std.Array Std.U64 8#usize) (B : Nat → Aes.State)
    (hq : Holds q B) :
    x86.aes.inverse.inv_mix_columns q ⦃ r => Holds r (fun k => Aes.invMixColumns (B k)) ⦄ :=
  WP.spec_mono (inv_mix_columns_spec q) (fun r hr => holds_invMixColumns q r B hq hr)

/-! ## `INVCIPHER()` -/

theorem decrypt_loop_spec (keys : Std.Array (Std.Array Std.U64 8#usize) 15#usize)
    (w : _root_.Array Aes.Word) (rounds : Nat) (hr : rounds ≤ 14) (hk : KeysHold keys w rounds)
    (B : Nat → Aes.State) (q : Std.Array Std.U64 8#usize) (round : Std.Usize)
    (h1 : round.val ≤ rounds - 1) (hq : Holds q (fun k => invAfter w (B k) rounds round.val)) :
    x86.aes.inverse.decrypt_loop keys q round ⦃ r =>
      Holds r (fun k => invAfter w (B k) rounds 0) ⦄ := by
  unfold x86.aes.inverse.decrypt_loop
  apply loop.spec_decr_nat (fun (x : Std.Array Std.U64 8#usize × Std.Usize) => x.2.val)
    (fun x => x.2.val ≤ rounds - 1 ∧ Holds x.1 (fun k => invAfter w (B k) rounds x.2.val))
  · rintro ⟨t, j⟩ ⟨hj, ht⟩
    simp only at hj ht ⊢
    unfold x86.aes.inverse.decrypt_loop.body
    split
    · rename_i hgt
      have hj0 : 0 < j.val := by scalar_tac
      step with inv_shift_rows_holds t _ ht as ⟨q1, hq1⟩
      step with inv_sub_bytes_holds q1 _ hq1 as ⟨q2, hq2⟩
      have hjl : j.val < keys.length := by simp; omega
      step as ⟨a, ha⟩
      have hka : Holds a (fun _ => roundKey w j.val) := by
        have := hk j.val (by omega)
        rw [getElem!_pos keys.val j.val (by scalar_tac)] at this
        rw [ha]; exact this
      step with add_round_key_holds q2 a _ _ hq2 hka as ⟨q3, hq3⟩
      have hq3' := holds_ark q3 _ w j.val hq3
      step with inv_mix_columns_holds q3 _ hq3' as ⟨q4, hq4⟩
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hj1]
      intro k hk4 i hi b hb
      rw [hq4 k hk4 i hi b hb]
      dsimp only
      rw [invAfter_pred w _ _ _ (by omega) hj]
      rfl
    · simp only [WP.spec_ok]
      have : j.val = 0 := by scalar_tac
      rw [← this]; exact ht
  · exact ⟨h1, hq⟩

/-- FIPS 197 section 5.3, Algorithm 3: with round keys `0` to `rounds` sliced in all four block
positions, `decrypt` returns `INVCIPHER()` of each of the four sliced states, for 10, 12 and 14
rounds. -/
@[step] theorem decrypt_spec (keys : Std.Array (Std.Array Std.U64 8#usize) 15#usize)
    (w : _root_.Array Aes.Word) (rounds : Std.Usize)
    (hr : rounds.val = 10 ∨ rounds.val = 12 ∨ rounds.val = 14)
    (hk : KeysHold keys w rounds.val) (q : Std.Array Std.U64 8#usize) (B : Nat → Aes.State)
    (hq : Holds q B) :
    x86.aes.inverse.decrypt keys rounds q ⦃ r =>
      Holds r (fun k => Aes.invCipher (B k) rounds.val w) ⦄ := by
  unfold x86.aes.inverse.decrypt
  have hk0 : Holds (keys.val[0]!) (fun _ => roundKey w 0) := hk 0 (by omega)
  have hkr : Holds (keys.val[rounds.val]!) (fun _ => roundKey w rounds.val) := hk _ le_rfl
  have hpre : (if rounds = 10#usize then (ok () : Result Unit)
      else massert ((rounds = 12#usize) || (rounds = 14#usize))) = ok () := by
    split
    · rfl
    · rename_i h10
      have : rounds.val = 12 ∨ rounds.val = 14 := by
        rcases hr with h | h | h
        · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) h10
        · exact Or.inl h
        · exact Or.inr h
      simp only [massert]
      rcases this with h | h
      · simp [UScalar.eq_of_val_eq (by simpa using h : rounds.val = (12#usize).val)]
      · simp [UScalar.eq_of_val_eq (by simpa using h : rounds.val = (14#usize).val)]
  rw [hpre]
  simp only [bind_ok]
  have hlen : rounds.val < keys.length := by simp; omega
  step as ⟨a, ha⟩
  rw [getElem!_pos keys.val rounds.val (by simpa using hlen), ← ha] at hkr
  step with add_round_key_holds q a _ _ hq hkr as ⟨q1, hq1⟩
  have hq1' := holds_ark q1 B w rounds.val hq1
  have h1r : 1 ≤ rounds.val := by omega
  step as ⟨round, hround⟩
  have hq1'' : Holds q1 (fun k => invAfter w (B k) rounds.val round.val) := by
    rw [hround]
    intro k hk4 i hi b hb
    rw [hq1' k hk4 i hi b hb]
    dsimp only
    rw [invAfter_top]
  step with decrypt_loop_spec keys w rounds.val (by omega) hk B q1 round (by omega) hq1''
    as ⟨q2, hq2⟩
  step with inv_shift_rows_holds q2 _ hq2 as ⟨q3, hq3⟩
  step with inv_sub_bytes_holds q3 _ hq3 as ⟨q4, hq4⟩
  step as ⟨a1, ha1⟩
  rw [getElem!_pos keys.val 0 (by simp), ← ha1] at hk0
  step with add_round_key_holds q4 a1 _ _ hq4 hk0 as ⟨r, hr'⟩
  have := holds_ark r _ w 0 hr'
  simpa only [invCipher_eq] using this

end AesGcm.InvX86

namespace AesGcm.DecX86

open Aead.Spec AesGcm.Bitsliced AesGcm.AesKey AesGcm.GhashHash AesGcm.InvX86

/-! ## ct-wipe's wipes return, for this extraction's traits -/

theorem array_wipe_eq {T : Type} {N : Std.Usize} (W : x86.ct_wipe.wipe.Wipe T) (g : T → T)
    (hW : ∀ x, W.wipe x = ok (g x)) (a : Std.Array T N) :
    ∃ r, x86.Array.Insts.Ct_wipeWipeWipe.wipe W a = ok r := by
  unfold x86.Array.Insts.Ct_wipeWipeWipe.wipe
  rw [Wipe.mapM_ok _ g hW]
  simp

@[step] theorem wipe_u64s {N : Std.Usize} (a : Std.Array Std.U64 N) :
    x86.Array.Insts.Ct_wipeWipeWipe.wipe
      (x86.ct_wipe.wipe.Wipe.Blanket x86.U64.Insts.Ct_wipeWipePlain) a ⦃ _ => True ⦄ := by
  obtain ⟨r, hr⟩ := array_wipe_eq
    (x86.ct_wipe.wipe.Wipe.Blanket x86.U64.Insts.Ct_wipeWipePlain) (fun _ => 0#u64)
    (fun _ => rfl) a
  rw [hr]; simp

@[step] theorem wipe_u8s_arrays {M N : Std.Usize} (a : Std.Array (Std.Array Std.U8 M) N) :
    x86.Array.Insts.Ct_wipeWipeWipe.wipe (x86.Array.Insts.Ct_wipeWipeWipe M
      (x86.ct_wipe.wipe.Wipe.Blanket x86.U8.Insts.Ct_wipeWipePlain)) a ⦃ _ => True ⦄ := by
  have h : ∀ b : Std.Array Std.U8 M, ∃ r, (x86.Array.Insts.Ct_wipeWipeWipe M
      (x86.ct_wipe.wipe.Wipe.Blanket x86.U8.Insts.Ct_wipeWipePlain)).wipe b = ok r :=
    fun b => array_wipe_eq _ (fun _ => 0#u8) (fun _ => rfl) b
  obtain ⟨r, hr⟩ := array_wipe_eq _ (fun b => Classical.choose (h b))
    (fun b => Classical.choose_spec (h b)) a
  rw [hr]; simp

/-! ## The schedule -/

theorem rounds_eq : x86.block.AES128_ROUNDS = 10#usize := by
  unfold x86.block.AES128_ROUNDS; rfl

theorem keyBytes_blk (key : Std.Array Std.U8 16#usize) :
    keyBytes (Std.Array.to_slice key) = toBytes (blk key) := by
  apply ByteArray.ext
  simp [keyBytes, blk, Std.Array.to_slice]
  rfl

/-- `s` holds round keys 0 to 10 of `KEYEXPANSION(K)` for AES-128, each sliced in all four block
positions. -/
def SlicedDecKeyed (s : Std.Array (Std.Array Std.U64 8#usize) 15#usize) (K : Vector UInt8 16) :
    Prop :=
  KeysHold s (Aes.keyExpansion 4 10 (toBytes K)) 10

/-- FIPS 197 section 5.2: the sliced schedule of a 16-octet key for AES-128's 10 rounds. -/
theorem sliced_schedule_dec_spec (key : Std.Array Std.U8 16#usize) :
    aes.sliced_schedule (Std.Array.to_slice key) x86.block.AES128_ROUNDS ⦃ s =>
      SlicedDecKeyed s (blk key) ⦄ := by
  rw [rounds_eq]
  have hp : Params (Std.Array.to_slice key).length 4 10 := by
    unfold Params; left; simp
  apply WP.spec_mono (sliced_schedule_spec (Std.Array.to_slice key) 4 10 hp 10#usize rfl)
  intro s hs
  unfold SlicedDecKeyed
  rw [← keyBytes_blk]
  exact hs

/-! ## One block -/

/-- FIPS 197 equation 5.1's inverse: `decrypt_sliced` returns `INVCIPHER(in, 10, w)` for the
AES-128 schedule `w` of `K`. -/
theorem decrypt_sliced_spec (s : Std.Array (Std.Array Std.U64 8#usize) 15#usize)
    (K : Vector UInt8 16) (h : SlicedDecKeyed s K) (octets : Std.Array Std.U8 16#usize) :
    x86.block.decrypt_sliced s octets ⦃ r =>
      blk r = Aead.Spec.Aes.decrypt Aead.Spec.Aes.aes128 K (blk octets) ⦄ := by
  unfold x86.block.decrypt_sliced
  rw [rounds_eq]
  step with pack_spec as ⟨q, hq⟩
  step with InvX86.decrypt_spec s _ 10#usize (by simp) h q _ hq as ⟨q1, hq1⟩
  step with unpack_spec q1 _ hq1 as ⟨a3, ha3⟩
  step as ⟨first, hfirst⟩
  step*
  have := ha3 0 (by omega)
  simp only [blocksOf] at this
  show sv first = _
  rw [hfirst, ← getElem!_pos, this]
  rfl

end AesGcm.DecX86
