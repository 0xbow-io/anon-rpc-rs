import AesGcm.Proofs.CgoAndroidInv
import AesGcm.Proofs.CtrAndroid
import AesGcm.Proofs.CgoHost
import AesGcm.Proofs.Armv8Decrypt

/-!
# The Android aarch64 block cipher against FIPS 197

`aarch64-linux-android` has no `aes` target feature, so `Aes128Enc::new` and `Inverse::detect`
(`src/block.rs`) ask `aes::Backend::detect` at run time, and no theorem here needs a CPU premise.

- `Aes128Enc` is the host's `Aes`, with the host's `Aes::new` and `Aes::encrypt1`: `new(key)`
  keeps `KEYEXPANSION(key)` on either AES backend (`enc_new_spec`), and `encrypt` is FIPS 197
  equation 5.1 (`encrypt_spec`), through `Dispatch`.
- `Aes128Dec::new(key)` keeps the equivalent inverse cipher's Armv8 round keys (section 5.3.5)
  where the CPU has the instructions, and the bitsliced schedule of `KEYEXPANSION(key)`
  (section 5.2) otherwise (`dec_new_spec`). `decrypt` returns `INVCIPHER(in, 10,
  KEYEXPANSION(K))`, equation 5.1's inverse, on either (`decrypt_spec`): the Armv8 branch through
  the host's `Armv8Dec` lemmas, the Portable one through `CgoAndroidInv`, `CgoDecWasm32`'s
  lemmas for this namespace.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.Cgo.Android

open Aead.Spec AesGcm.Bitsliced AesGcm.AesKey AesGcm.GhashHash AesGcm.Armv8 AesGcm.Armv8Dec
  AesGcm.InvAndroid

/-! ## `Aes128Enc` -/

/-- `e` encrypts under the AES-128 key `K`. -/
def EncKeyed (e : android.block.Aes128Enc) (K : Vector UInt8 16) : Prop :=
  Dispatch.AesHolds e 10 (Aes.keyExpansion 4 10 (toBytes K))

theorem enc_new_spec (key : Std.Array Std.U8 16#usize) :
    android.block.Aes128Enc.new key ⦃ e => EncKeyed e (blk key) ⦄ := by
  unfold android.block.Aes128Enc.new
  simp only [lift, bind_ok]
  step with CtrAndroid.aes_detect_spec as ⟨b, hb⟩
  step with Dispatch.aes_new_spec (Std.Array.to_slice key) (Or.inl (by simp)) b hb
    as ⟨c, nk, nr, hp, hc⟩
  have e : nk = 4 ∧ nr = 10 := by unfold Params at hp; simp at hp; omega
  obtain ⟨rfl, rfl⟩ := e
  unfold EncKeyed
  rw [← Cgo.Host.keyBytes_blk]
  exact hc

/-- FIPS 197 equation 5.1: `AES(in, K) = CIPHER(in, 10, KEYEXPANSION(K))`. -/
theorem encrypt_spec (e : android.block.Aes128Enc) (K : Vector UInt8 16) (h : EncKeyed e K)
    (octets : Std.Array Std.U8 16#usize) :
    android.block.Aes128Enc.encrypt e octets ⦃ r =>
      blk r = Aes.encrypt Aes.aes128 K (blk octets) ⦄ := by
  unfold android.block.Aes128Enc.encrypt
  exact Dispatch.encrypt1_spec e 10 _ h (Or.inl rfl) octets

/-! ## The schedules -/

theorem rounds_eq : android.block.AES128_ROUNDS = 10#usize := by
  unfold android.block.AES128_ROUNDS; rfl

/-- `s` holds round keys 0 to 10 of `KEYEXPANSION(K)` for AES-128, each sliced in all four block
positions. -/
def SlicedDecKeyed (s : Std.Array (Std.Array Std.U64 8#usize) 15#usize) (K : Vector UInt8 16) :
    Prop :=
  KeysHold s (Aes.keyExpansion 4 10 (toBytes K)) 10

/-- `a` holds the equivalent inverse cipher's round keys of AES-128 for the key `K`. -/
def Armv8DecKeyed (a : Std.Array (Std.Array Std.U8 16#usize) 11#usize) (K : Vector UInt8 16) :
    Prop :=
  ∀ j ≤ 10, sv (a.val[j]!) = eqKey (Aes.keyExpansion 4 10 (toBytes K)) 10 j

/-- `d` decrypts under the AES-128 key `K`: with the Armv8 inverse round keys only on a CPU that
has the instructions, else with the bitsliced schedule. -/
def DecKeyed (d : android.block.Aes128Dec) (K : Vector UInt8 16) : Prop :=
  (∃ s, d = android.block.Inverse.Portable s ∧ SlicedDecKeyed s K) ∨
    cpuHasAes = true ∧ ∃ a, d = android.block.Inverse.Armv8 a ∧ Armv8DecKeyed a K

/-- FIPS 197 section 5.2: the sliced schedule of a 16-octet key for AES-128's 10 rounds. -/
theorem sliced_schedule_dec_spec (key : Std.Array Std.U8 16#usize) :
    aes.sliced_schedule (Std.Array.to_slice key) android.block.AES128_ROUNDS ⦃ s =>
      SlicedDecKeyed s (blk key) ⦄ := by
  rw [rounds_eq]
  have hp : Params (Std.Array.to_slice key).length 4 10 := by
    unfold Params; left; simp
  apply WP.spec_mono (sliced_schedule_spec (Std.Array.to_slice key) 4 10 hp 10#usize rfl)
  intro s hs
  unfold SlicedDecKeyed
  rw [← Cgo.Host.keyBytes_blk]
  exact hs

/-- FIPS 197 section 5.3.5, on a CPU with the instructions: `Inverse::armv8` keeps the
equivalent inverse cipher's round keys. -/
theorem inverse_armv8_spec (key : Std.Array Std.U8 16#usize) (hcpu : cpuHasAes = true) :
    android.block.Inverse.armv8 key ⦃ d => ∃ a, d = android.block.Inverse.Armv8 a ∧
      Armv8DecKeyed a (blk key) ⦄ := by
  unfold android.block.Inverse.armv8
  simp only [lift, bind_ok]
  have hl : (Std.Array.to_slice key).length = 16 := by simp [Std.Array.to_slice]
  have hl' : (Slice.len (Std.Array.to_slice key)).val = (Std.Array.to_slice key).length := by simp
  have hq : ∀ c : Std.Usize, Slice.len (Std.Array.to_slice key) = c ↔
      (Std.Array.to_slice key).length = c.val := fun c => by
    rw [← hl']; exact UScalar.eq_equiv _ c
  unfold aes.armv8.expand aes.armv8.available
  simp only [hcpu, bind_ok, massert, ↓reduceIte, hq, hl]
  simp only [show ((16#usize : Std.Usize).val) = 16 from rfl, decide_true, Bool.true_or,
    ↓reduceIte, bind_ok]
  step with expand128_spec (Std.Array.to_slice key) hl as ⟨fw, hfw⟩
  rw [rounds_eq]
  step with invert_spec fw _ 10#usize hcpu (Or.inl rfl) hfw as ⟨inv, hinv⟩
  step
  step with first_keys_spec _ _ default_ok inv as ⟨a, ha⟩
  step
  refine ⟨a, rfl, fun j hj => ?_⟩
  rw [ha j hj, ← Cgo.Host.keyBytes_blk]
  exact hinv j hj

/-- `Aes128Dec::new(key)` keys the inverse cipher with `key`, whatever the CPU. -/
theorem dec_new_spec (key : Std.Array Std.U8 16#usize) :
    android.block.Aes128Dec.new key ⦃ d => DecKeyed d (blk key) ⦄ := by
  unfold android.block.Aes128Dec.new android.block.Inverse.detect
  step with CtrAndroid.aes_detect_spec as ⟨b, hb⟩
  cases b with
  | Portable =>
    simp only [lift, bind_ok]
    step with sliced_schedule_dec_spec key as ⟨s, hs⟩
    exact Or.inl ⟨s, rfl, hs⟩
  | Armv8 =>
    simp only [bind_ok]
    step with inverse_armv8_spec key (hb rfl) as ⟨d, a, hd, ha⟩
    exact Or.inr ⟨hb rfl, a, hd, ha⟩

/-! ## One block -/

/-- FIPS 197 equation 5.1's inverse: `decrypt_sliced` returns `INVCIPHER(in, 10, w)` for the
AES-128 schedule `w` of `K`. -/
theorem decrypt_sliced_spec (s : Std.Array (Std.Array Std.U64 8#usize) 15#usize)
    (K : Vector UInt8 16) (h : SlicedDecKeyed s K) (octets : Std.Array Std.U8 16#usize) :
    android.block.decrypt_sliced s octets ⦃ r =>
      blk r = Aead.Spec.Aes.decrypt Aead.Spec.Aes.aes128 K (blk octets) ⦄ := by
  unfold android.block.decrypt_sliced
  rw [rounds_eq]
  step with pack_spec as ⟨q, hq⟩
  step with InvAndroid.decrypt_spec s _ 10#usize (by simp) h q _ hq as ⟨q1, hq1⟩
  step with unpack_spec q1 _ hq1 as ⟨a3, ha3⟩
  step as ⟨first, hfirst⟩
  step*
  have := ha3 0 (by omega)
  simp only [blocksOf] at this
  show sv first = _
  rw [hfirst, ← getElem!_pos, this]
  rfl

/-- FIPS 197 equation 5.1's inverse: under a key `K` that `d` holds, `Aes128Dec::decrypt`
returns `INVCIPHER(in, 10, KEYEXPANSION(K))`, on either backend. -/
theorem decrypt_spec (d : android.block.Aes128Dec) (K : Vector UInt8 16) (h : DecKeyed d K)
    (octets : Std.Array Std.U8 16#usize) :
    android.block.Aes128Dec.decrypt d octets ⦃ r =>
      blk r = Aead.Spec.Aes.decrypt Aead.Spec.Aes.aes128 K (blk octets) ⦄ := by
  rcases h with ⟨s, rfl, hs⟩ | ⟨hcpu, a, rfl, ha⟩
  · unfold android.block.Aes128Dec.decrypt
    simp only
    exact decrypt_sliced_spec s K hs octets
  · unfold android.block.Aes128Dec.decrypt
    simp only [lift, bind_ok, rounds_eq]
    have hl : (10#usize : Std.Usize).val < (Std.Array.to_slice a).length := by
      simp [Std.Array.to_slice]
    step with decrypt_one_spec (Std.Array.to_slice a) 10#usize
      (Aes.keyExpansion 4 10 (toBytes K)) hcpu (Or.inl rfl) hl
      (fun j hj => by simpa [Std.Array.to_slice] using ha j hj) octets as ⟨r, hr⟩
    exact hr

end AesGcm.Cgo.Android
