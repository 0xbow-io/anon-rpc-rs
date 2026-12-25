import AesGcm.Proofs.GcmAead
import AesGcm.Armv7.Funs

/-!
# The AES and GHASH dispatch on 32-bit Arm (Armv7)

The Armv7 extraction equals the wasm32 one up to its namespace, so this module is the wipes, AES and
GHASH sections of `Wasm32Gcm` with `aes_gcm.wasm32` read as `aes_gcm.armv7`: the bitsliced AES and the
soft GHASH are the only backends.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.Armv7Gcm

open Aead.Spec Aead.Spec.Gcm AesGcm.Bitsliced AesGcm.ClmulSoft AesGcm.Gf128
  AesGcm.GhashHash AesGcm.GcmCtr AesGcm.GcmXor AesGcm.GcmCtrLoop
  AesGcm.GcmGctr AesGcm.AesKey

/-! ## ct-wipe's wipes return, for this extraction's traits -/

theorem array_wipe_eq {T : Type} {N : Std.Usize} (W : armv7.ct_wipe.wipe.Wipe T) (g : T → T)
    (hW : ∀ x, W.wipe x = ok (g x)) (a : Std.Array T N) :
    ∃ r, armv7.Array.Insts.Ct_wipeWipeWipe.wipe W a = ok r := by
  unfold armv7.Array.Insts.Ct_wipeWipeWipe.wipe
  rw [Wipe.mapM_ok _ g hW]
  simp

@[step] theorem wipe_u8s {N : Std.Usize} (a : Std.Array Std.U8 N) :
    armv7.Array.Insts.Ct_wipeWipeWipe.wipe
      (armv7.ct_wipe.wipe.Wipe.Blanket armv7.U8.Insts.Ct_wipeWipePlain) a ⦃ _ => True ⦄ := by
  obtain ⟨r, hr⟩ := array_wipe_eq (armv7.ct_wipe.wipe.Wipe.Blanket armv7.U8.Insts.Ct_wipeWipePlain)
    (fun _ => 0#u8) (fun _ => rfl) a
  rw [hr]; simp

@[step] theorem wipe_u64s {N : Std.Usize} (a : Std.Array Std.U64 N) :
    armv7.Array.Insts.Ct_wipeWipeWipe.wipe
      (armv7.ct_wipe.wipe.Wipe.Blanket armv7.U64.Insts.Ct_wipeWipePlain) a ⦃ _ => True ⦄ := by
  obtain ⟨r, hr⟩ := array_wipe_eq (armv7.ct_wipe.wipe.Wipe.Blanket armv7.U64.Insts.Ct_wipeWipePlain)
    (fun _ => 0#u64) (fun _ => rfl) a
  rw [hr]; simp

@[step] theorem wipe_u8s_arrays {M N : Std.Usize} (a : Std.Array (Std.Array Std.U8 M) N) :
    armv7.Array.Insts.Ct_wipeWipeWipe.wipe (armv7.Array.Insts.Ct_wipeWipeWipe M
      (armv7.ct_wipe.wipe.Wipe.Blanket armv7.U8.Insts.Ct_wipeWipePlain)) a ⦃ _ => True ⦄ := by
  have h : ∀ b : Std.Array Std.U8 M, ∃ r, (armv7.Array.Insts.Ct_wipeWipeWipe M
      (armv7.ct_wipe.wipe.Wipe.Blanket armv7.U8.Insts.Ct_wipeWipePlain)).wipe b = ok r :=
    fun b => array_wipe_eq _ (fun _ => 0#u8) (fun _ => rfl) b
  obtain ⟨r, hr⟩ := array_wipe_eq _ (fun b => Classical.choose (h b))
    (fun b => Classical.choose_spec (h b)) a
  rw [hr]; simp

/-! ## AES -/

/-- `c` holds the schedule `W` for `nr` rounds. -/
def AesHolds (c : armv7.aes.Aes) (nr : Nat) (W : _root_.Array Aes.Word) : Prop :=
  c.rounds.val = nr ∧ ∃ s, c.schedule = armv7.aes.Schedule.Portable s ∧ KeysHold s W nr

/-- FIPS 197 section 5.1: `encrypt4` runs `CIPHER()` on each of four blocks. -/
theorem encrypt4_spec (c : armv7.aes.Aes) (nr : Nat) (W : _root_.Array Aes.Word)
    (hc : AesHolds c nr W) (hnr : nr = 10 ∨ nr = 12 ∨ nr = 14)
    (blocks : Std.Array (Std.Array Std.U8 16#usize) 4#usize) :
    armv7.aes.Aes.encrypt4 c blocks ⦃ r =>
      ∀ k < 4, blocksOf r k = Aes.cipher (blocksOf blocks k) nr W ⦄ := by
  obtain ⟨hr, s, hs, hk⟩ := hc
  subst hr
  unfold armv7.aes.Aes.encrypt4
  rw [hs]
  simp only
  step with pack_spec blocks as ⟨q, hq⟩
  step with encrypt_spec s W c.rounds hnr hk q _ hq as ⟨q1, hq1⟩
  step with unpack_spec q1 _ hq1 as ⟨r, hr'⟩
  step*

/-- FIPS 197 section 5.1: `encrypt1` runs `CIPHER()` on one block. -/
theorem encrypt1_spec (c : armv7.aes.Aes) (nr : Nat) (W : _root_.Array Aes.Word)
    (hc : AesHolds c nr W) (hnr : nr = 10 ∨ nr = 12 ∨ nr = 14)
    (block : Std.Array Std.U8 16#usize) :
    armv7.aes.Aes.encrypt1 c block ⦃ r => sv r = Aes.cipher (sv block) nr W ⦄ := by
  unfold armv7.aes.Aes.encrypt1
  simp only
  step with encrypt4_spec c nr W hc hnr as ⟨r, hr'⟩
  step as ⟨b, hb⟩
  step*
  have := hr' 0 (by omega)
  simp only [Bitsliced.blocksOf] at this
  rw [hb, ← getElem!_pos, this]
  rfl

/-- `Aes::new` expands a 16-, 24- or 32-octet key with FIPS 197's Algorithm 2. -/
theorem aes_new_spec (key : Slice Std.U8)
    (h : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) (b : armv7.aes.Backend) :
    armv7.aes.Aes.new key b ⦃ c => ∃ nk nr, Params key.length nk nr ∧
      AesHolds c nr (Aes.keyExpansion nk nr (keyBytes key)) ⦄ := by
  unfold armv7.aes.Aes.new
  step with parameters_spec (Slice.len key) (by simpa using h) as ⟨nk, nr, hp⟩
  have hl : (Slice.len key).val = key.length := by simp
  rw [hl] at hp
  step with sliced_schedule_spec key nk.val nr.val hp nr rfl as ⟨s, hs⟩
  exact ⟨nk.val, nr.val, hp, rfl, s, rfl, hs⟩

/-! ## GHASH -/

/-- `k` multiplies by `H`. -/
def KeyHolds (k : armv7.ghash.Key) (H : Block) : Prop :=
  ∀ (x : Std.U128) (X : Block), x.val = int X →
    armv7.ghash.Key.mul k x ⦃ r => r.val = int (mul X H) ⦄

/-- `Key::new(h, backend)` keys GHASH with the subkey `H = h`. -/
theorem key_new_spec (hb : Std.Array Std.U8 16#usize) (b : armv7.ghash.Backend) :
    armv7.ghash.Key.new hb b ⦃ k => KeyHolds k (blk hb) ⦄ := by
  unfold armv7.ghash.Key.new
  step as ⟨h1, hh1⟩
  have hv : h1.val = int (blk hb) := by
    rw [← fromBEBytes_toNat hb (by simp), ← hh1]; rfl
  step with GhashPortable.clmulSpec h1 as ⟨key, hkey⟩
  intro x X hx
  unfold armv7.ghash.Key.mul
  simp only
  step with hkey x as ⟨high, low, hp⟩
  step with reduce_mul X (blk hb) high low (by rw [hp, hx, hv]) as ⟨r, hr⟩
  exact hr

end AesGcm.Armv7Gcm
