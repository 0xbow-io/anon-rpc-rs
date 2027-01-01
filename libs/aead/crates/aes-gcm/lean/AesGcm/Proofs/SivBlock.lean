import AesGcm.Proofs.Armv8CtrXor
import AesGcm.Proofs.Armv8Key
import AesGcm.Proofs.CtrHost
import AesGcm.Proofs.Dispatch

/-!
# `Aes256Enc` is AES-256

`Aes256Enc` (`src/block.rs`) keeps AES-256's 15 round keys as blocks on both backends. `Keyed e W`
says that they are the round keys of the schedule `W`, and that the Armv8 backend runs only on a
CPU with the AES instructions. `new` and `keyed` expand a 32-octet key with FIPS 197's Algorithm 2
(`new_spec`, `keyed_spec`), and `encrypt4` and `encrypt` run `CIPHER()` with 14 rounds
(`encrypt4_spec`, `encrypt_spec`).

The Armv8 path rests on the named externals of `AesGcm/FunsExternal.lean`: the feature check
`cpuHasAes`, the models of `load`, `load_words` and `store` as LD1 and ST1, and the `AESE`,
`AESMC` and NEON models of `lean/arm-a64`. The portable path rests on none.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.SivBlock

open Aead.Spec AesGcm.Bitsliced AesGcm.AesKey AesGcm.Armv8 AesGcm.CtrHost

/-- AES-256's schedule for the key `key`. -/
def W256 (key : Std.Array Std.U8 32#usize) : _root_.Array Aes.Word :=
  Aes.keyExpansion 8 14 (toBytes (key256 key))

/-- `e` holds the round keys of the schedule `W`, and its Armv8 backend runs only on a CPU that
has the AES instructions. -/
def Keyed (e : block.Aes256Enc) (W : _root_.Array Aes.Word) : Prop :=
  KeysOk e.keys W 14 ∧ (e.backend = .Armv8 → cpuHasAes = true)

theorem rounds_val : block.AES256_ROUNDS.val = 14 := by unfold block.AES256_ROUNDS; rfl

/-- Whether a backend is the Armv8 one. -/
def isArmv8 : aes.Backend → Bool
  | .Armv8 => true
  | .Portable => false

theorem eq_armv8 (a : aes.Backend) :
    aes.Backend.Insts.CoreCmpPartialEqBackend.eq a .Armv8 = ok (isArmv8 a) := by
  cases a <;> simp [aes.Backend.Insts.CoreCmpPartialEqBackend.eq, aes.Backend.read_discriminant,
    isArmv8]

/-- `keyed(key, backend)` expands a 32-octet key with Algorithm 2 on either backend. -/
theorem keyed_spec (key : Std.Array Std.U8 32#usize) (b : aes.Backend)
    (hb : b = .Armv8 → cpuHasAes = true) :
    block.Aes256Enc.keyed key b ⦃ e => e.backend = b ∧ Keyed e (W256 key) ⦄ := by
  unfold block.Aes256Enc.keyed
  have hl : (Std.Array.to_slice key).length = 32 := by simp [Std.Array.to_slice, Slice.length]
  rw [eq_armv8]
  cases b with
  | Armv8 =>
    have hcpu := hb rfl
    simp only [isArmv8, ↓reduceIte, lift, bind_ok]
    unfold aes.armv8.expand aes.armv8.available
    have hq : ∀ c : Std.Usize, Slice.len (Std.Array.to_slice key) = c ↔
        (Std.Array.to_slice key).length = c.val := fun c => by
      rw [← Slice.len_val]; exact UScalar.eq_equiv _ c
    simp only [hcpu, bind_ok, massert, ↓reduceIte, hq, hl]
    simp
    step with expand256_spec (Std.Array.to_slice key) hl as ⟨ks, hks⟩
    refine ⟨?_, fun _ => hcpu⟩
    simpa [W256, keyBytes256] using hks
  | Portable =>
    simp only [isArmv8, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
    step with key_expansion_spec (Std.Array.to_slice key) (by omega) as ⟨w, nk, nr, hp, hw⟩
    have e : nk = 8 ∧ nr = 14 := by rw [hl] at hp; unfold Params at hp; omega
    obtain ⟨rfl, rfl⟩ := e
    step with round_keys_spec w as ⟨keys, hk⟩
    step*
    refine ⟨fun i hi => ?_, fun h => nomatch h⟩
    rw [sv_roundKey w keys _ 14 (by omega) hw hk i hi, W256, keyBytes256]

/-- `Aes256Enc::new(key)` expands a 32-octet key with Algorithm 2 on the backend the CPU has. -/
theorem new_spec (key : Std.Array Std.U8 32#usize) :
    block.Aes256Enc.new key ⦃ e => Keyed e (W256 key) ⦄ := by
  unfold block.Aes256Enc.new
  step with Dispatch.aes_detect_spec as ⟨b, hb⟩
  apply WP.spec_mono (keyed_spec key b hb)
  exact fun e he => he.2

/-! ## The bitsliced lanes -/

theorem sliced_keys_loop_spec (keys : Std.Array (Std.Array Std.U8 16#usize) 15#usize)
    (W : _root_.Array Aes.Word) (hk : KeysOk keys W 14)
    (sliced : Std.Array (Std.Array Std.U64 8#usize) 15#usize) (i : Std.Usize) (hi : i.val ≤ 15)
    (hs : ∀ i' < i.val, Holds (sliced.val[i']!) (fun _ => roundKey W i')) :
    block.sliced_keys_loop keys sliced i ⦃ r => KeysHold r W 14 ⦄ := by
  unfold block.sliced_keys_loop
  apply loop.spec_decr_nat
    (fun (x : Std.Array (Std.Array Std.U64 8#usize) 15#usize × Std.Usize) => 15 - x.2.val)
    (fun x => x.2.val ≤ 15 ∧ ∀ i' < x.2.val, Holds (x.1.val[i']!) (fun _ => roundKey W i'))
  · rintro ⟨t, j⟩ ⟨hj, ht⟩
    simp only at hj ht ⊢
    unfold block.sliced_keys_loop.body
    split
    · rename_i hlt
      have hj15 : j.val < 15 := by rw [← max_round_keys_val]; scalar_tac
      step as ⟨a, ha⟩
      step with pack_spec (Std.Array.make 4#usize [a, a, a, a]) as ⟨q, hq⟩
      step as ⟨t1, ht1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro i' hi'
      have h15 : j.val < (15#usize : Std.Usize).val := hj15
      rw [ht1, set_getElem! _ _ _ _ h15]
      split
      · subst i'
        apply holds_congr q _ _ hq
        intro k hk'
        rw [blocksOf_rep a k hk', ha, ← getElem!_pos]
        exact hk j.val (by omega)
      · exact ht i' (by scalar_tac)
    · simp only [WP.spec_ok]
      have : ¬ j.val < 15 := by rw [← max_round_keys_val]; scalar_tac
      intro i' hi'
      exact ht i' (by omega)
  · exact ⟨hi, hs⟩

/-- `sliced_keys` holds each round key in all four lanes. -/
theorem sliced_keys_spec (keys : Std.Array (Std.Array Std.U8 16#usize) 15#usize)
    (W : _root_.Array Aes.Word) (hk : KeysOk keys W 14) :
    block.sliced_keys keys ⦃ r => KeysHold r W 14 ⦄ := by
  unfold block.sliced_keys
  exact sliced_keys_loop_spec keys W hk _ 0#usize (by simp) (by simp)

/-- `encrypt4_sliced` runs `CIPHER()` with 14 rounds on each of four blocks. -/
theorem encrypt4_sliced_spec (sliced : Std.Array (Std.Array Std.U64 8#usize) 15#usize)
    (W : _root_.Array Aes.Word) (hk : KeysHold sliced W 14)
    (blocks : Std.Array (Std.Array Std.U8 16#usize) 4#usize) :
    block.encrypt4_sliced sliced blocks ⦃ r =>
      ∀ k < 4, blocksOf r k = Aes.cipher (blocksOf blocks k) 14 W ⦄ := by
  unfold block.encrypt4_sliced
  step with pack_spec blocks as ⟨q, hq⟩
  rw [← rounds_val] at hk
  step with encrypt_spec sliced W block.AES256_ROUNDS (by rw [rounds_val]; omega) hk q _ hq
    as ⟨q1, hq1⟩
  step with unpack_spec q1 _ hq1 as ⟨r, hr⟩
  step*
  intro k hk
  rw [hr k hk, rounds_val]

/-! ## `encrypt4` and `encrypt` -/

/-- FIPS 197 section 5.1 on either backend: `encrypt4` runs `CIPHER()` with 14 rounds on each of
four blocks. -/
theorem encrypt4_spec (e : block.Aes256Enc) (W : _root_.Array Aes.Word) (he : Keyed e W)
    (blocks : Std.Array (Std.Array Std.U8 16#usize) 4#usize) :
    block.Aes256Enc.encrypt4 e blocks ⦃ r =>
      ∀ k < 4, blocksOf r k = Aes.cipher (blocksOf blocks k) 14 W ⦄ := by
  obtain ⟨hk, hcpu⟩ := he
  unfold block.Aes256Enc.encrypt4
  cases hb : e.backend with
  | Portable =>
    simp only
    step with sliced_keys_spec e.keys W hk as ⟨s, hs⟩
    step with encrypt4_sliced_spec s W hs blocks as ⟨r, hr⟩
    step*
  | Armv8 =>
    simp only
    rw [← rounds_val] at hk
    apply WP.spec_mono (Armv8.encrypt4_spec e.keys W block.AES256_ROUNDS (hcpu hb)
      (by rw [rounds_val]; omega) hk blocks)
    intro r hr k hk'
    rw [hr k hk', rounds_val]

/-- FIPS 197 section 5.1 on either backend: `encrypt` runs `CIPHER()` with 14 rounds on one
block. -/
theorem encrypt_spec (e : block.Aes256Enc) (W : _root_.Array Aes.Word) (he : Keyed e W)
    (octets : Std.Array Std.U8 16#usize) :
    block.Aes256Enc.encrypt e octets ⦃ r => sv r = Aes.cipher (sv octets) 14 W ⦄ := by
  unfold block.Aes256Enc.encrypt
  rw [eq_armv8]
  cases hb : e.backend with
  | Armv8 =>
    simp only [isArmv8, ↓reduceIte, bind_ok]
    have hk := he.1
    rw [← rounds_val] at hk
    apply WP.spec_mono (encrypt_one_spec (he.2 hb) e.keys block.AES256_ROUNDS
      (by rw [rounds_val]; omega) W hk octets)
    intro r hr
    rw [hr, rounds_val]
  | Portable =>
    simp only [isArmv8, Bool.false_eq_true, ↓reduceIte, bind_ok]
    step with encrypt4_spec e W he _ as ⟨bs, hbs⟩
    step as ⟨o, ho⟩
    step*
    have := hbs 0 (by omega)
    simp only [blocksOf] at this
    rw [ho, ← getElem!_pos, this]
    rfl

end AesGcm.SivBlock
