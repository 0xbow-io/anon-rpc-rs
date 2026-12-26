import AesGcm.Proofs.BitslicedInverseWasm32
import AesGcm.Proofs.AesKey
import AesGcm.Proofs.GhashHash

/-!
# `Aes128Dec` on wasm32 against FIPS 197's inverse cipher

On wasm32 the only backend is `Portable`: `Aes128Dec::new` keeps the bitsliced schedule of
`KEYEXPANSION(key)` (section 5.2), and `Aes128Dec::decrypt` packs the block with three zero
blocks, runs `INVCIPHER()` (section 5.3, Algorithm 3) and unpacks the first block. Equation 5.1's
inverse, `Aes.decrypt`, is the specification.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.Cgo.Wasm32

open Aead.Spec AesGcm.Bitsliced AesGcm.AesKey AesGcm.GhashHash AesGcm.InvWasm32

/-! ## ct-wipe's wipes return, for this extraction's traits -/

theorem array_wipe_eq {T : Type} {N : Std.Usize} (W : wasm32.ct_wipe.wipe.Wipe T) (g : T → T)
    (hW : ∀ x, W.wipe x = ok (g x)) (a : Std.Array T N) :
    ∃ r, wasm32.Array.Insts.Ct_wipeWipeWipe.wipe W a = ok r := by
  unfold wasm32.Array.Insts.Ct_wipeWipeWipe.wipe
  rw [Wipe.mapM_ok _ g hW]
  simp

@[step] theorem wipe_u64s {N : Std.Usize} (a : Std.Array Std.U64 N) :
    wasm32.Array.Insts.Ct_wipeWipeWipe.wipe
      (wasm32.ct_wipe.wipe.Wipe.Blanket wasm32.U64.Insts.Ct_wipeWipePlain) a ⦃ _ => True ⦄ := by
  obtain ⟨r, hr⟩ := array_wipe_eq
    (wasm32.ct_wipe.wipe.Wipe.Blanket wasm32.U64.Insts.Ct_wipeWipePlain) (fun _ => 0#u64)
    (fun _ => rfl) a
  rw [hr]; simp

@[step] theorem wipe_u8s_arrays {M N : Std.Usize} (a : Std.Array (Std.Array Std.U8 M) N) :
    wasm32.Array.Insts.Ct_wipeWipeWipe.wipe (wasm32.Array.Insts.Ct_wipeWipeWipe M
      (wasm32.ct_wipe.wipe.Wipe.Blanket wasm32.U8.Insts.Ct_wipeWipePlain)) a ⦃ _ => True ⦄ := by
  have h : ∀ b : Std.Array Std.U8 M, ∃ r, (wasm32.Array.Insts.Ct_wipeWipeWipe M
      (wasm32.ct_wipe.wipe.Wipe.Blanket wasm32.U8.Insts.Ct_wipeWipePlain)).wipe b = ok r :=
    fun b => array_wipe_eq _ (fun _ => 0#u8) (fun _ => rfl) b
  obtain ⟨r, hr⟩ := array_wipe_eq _ (fun b => Classical.choose (h b))
    (fun b => Classical.choose_spec (h b)) a
  rw [hr]; simp

/-! ## The schedule -/

theorem rounds_eq : wasm32.block.AES128_ROUNDS = 10#usize := by
  unfold wasm32.block.AES128_ROUNDS; rfl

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

/-- `d` decrypts under the AES-128 key `K`. -/
def DecKeyed (d : wasm32.block.Aes128Dec) (K : Vector UInt8 16) : Prop :=
  ∃ s, d = wasm32.block.Inverse.Portable s ∧ SlicedDecKeyed s K

/-- FIPS 197 section 5.2: the sliced schedule of a 16-octet key for AES-128's 10 rounds. -/
theorem sliced_schedule_dec_spec (key : Std.Array Std.U8 16#usize) :
    aes.sliced_schedule (Std.Array.to_slice key) wasm32.block.AES128_ROUNDS ⦃ s =>
      SlicedDecKeyed s (blk key) ⦄ := by
  rw [rounds_eq]
  have hp : Params (Std.Array.to_slice key).length 4 10 := by
    unfold Params; left; simp
  apply WP.spec_mono (sliced_schedule_spec (Std.Array.to_slice key) 4 10 hp 10#usize rfl)
  intro s hs
  unfold SlicedDecKeyed
  rw [← keyBytes_blk]
  exact hs

theorem detect_spec (key : Std.Array Std.U8 16#usize) :
    wasm32.block.Inverse.detect key ⦃ d => DecKeyed d (blk key) ⦄ := by
  unfold wasm32.block.Inverse.detect wasm32.aes.Backend.detect
  simp only [lift, bind_ok]
  step with sliced_schedule_dec_spec key as ⟨s, hs⟩
  exact ⟨s, rfl, hs⟩

/-- `Aes128Dec::new(key)` keeps the AES-128 schedule of `key`. -/
theorem dec_new_spec (key : Std.Array Std.U8 16#usize) :
    aes_gcm.wasm32.block.Aes128Dec.new key ⦃ d => DecKeyed d (GhashHash.blk key) ⦄ := by
  unfold wasm32.block.Aes128Dec.new
  step with detect_spec key as ⟨d, hd⟩
  exact hd

/-! ## One block -/

/-- FIPS 197 equation 5.1's inverse: `decrypt_sliced` returns `INVCIPHER(in, 10, w)` for the
AES-128 schedule `w` of `K`. -/
theorem decrypt_sliced_spec (s : Std.Array (Std.Array Std.U64 8#usize) 15#usize)
    (K : Vector UInt8 16) (h : SlicedDecKeyed s K) (octets : Std.Array Std.U8 16#usize) :
    wasm32.block.decrypt_sliced s octets ⦃ r =>
      blk r = Aead.Spec.Aes.decrypt Aead.Spec.Aes.aes128 K (blk octets) ⦄ := by
  unfold wasm32.block.decrypt_sliced
  rw [rounds_eq]
  step with pack_spec as ⟨q, hq⟩
  step with InvWasm32.decrypt_spec s _ 10#usize (by simp) h q _ hq as ⟨q1, hq1⟩
  step with unpack_spec q1 _ hq1 as ⟨a3, ha3⟩
  step as ⟨first, hfirst⟩
  step*
  have := ha3 0 (by omega)
  simp only [blocksOf] at this
  show sv first = _
  rw [hfirst, ← getElem!_pos, this]
  rfl

/-- FIPS 197 equation 5.1's inverse: under a key `K` that `d` holds, `Aes128Dec::decrypt`
returns `INVCIPHER(in, 10, KEYEXPANSION(K))`. -/
theorem decrypt_spec (d : aes_gcm.wasm32.block.Aes128Dec) (K : Vector UInt8 16) (h : DecKeyed d K)
    (octets : Std.Array Std.U8 16#usize) :
    aes_gcm.wasm32.block.Aes128Dec.decrypt d octets ⦃ r =>
      GhashHash.blk r = Aead.Spec.Aes.decrypt Aead.Spec.Aes.aes128 K (GhashHash.blk octets) ⦄ := by
  obtain ⟨s, rfl, hs⟩ := h
  unfold wasm32.block.Aes128Dec.decrypt
  exact decrypt_sliced_spec s K hs octets

end AesGcm.Cgo.Wasm32
