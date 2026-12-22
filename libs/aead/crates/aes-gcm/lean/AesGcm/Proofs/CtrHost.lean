import AesGcm.Proofs.CtrArmv8

/-!
# `Aes128Ctr` and `Aes256Ctr` on aarch64 with `aes` are SP 800-38A counter mode

`CtrState c ciph T1 o` says that `c` is counter mode under `ciph` from the initial counter block
`T1` with the first `o` keystream octets spent. `new` starts at octet 0 (`new128_spec`,
`new256_spec`) and `apply` on `data` XORs it with keystream octets `o` to `o + data.length` and
moves to octet `o + data.length` (`apply_spec`), so any split of a message across `apply` calls
gives the same octets as one call.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.CtrHost

open Aead.Spec Aead.Spec.Gcm AesGcm.Gf128 AesGcm.GhashHash AesGcm.AesKey AesGcm.Armv8
  AesGcm.CtrMode AesGcm.CtrArmv8

/-- A 16-octet key as FIPS 197 reads it. -/
def key128 (key : Std.Array Std.U8 16#usize) : Vector UInt8 (4 * Aes.aes128.Nk) := blk key

/-- A 32-octet key as FIPS 197 reads it. -/
def key256 (key : Std.Array Std.U8 32#usize) : Vector UInt8 (4 * Aes.aes256.Nk) :=
  ⟨(key.val.map toU8).toArray, by simp [Aes.aes256]⟩

theorem keyBytes128 (key : Std.Array Std.U8 16#usize) :
    keyBytes (Std.Array.to_slice key) = toBytes (key128 key) := by
  apply ByteArray.ext
  simp [keyBytes, key128, blk, Std.Array.to_slice]
  rfl

theorem keyBytes256 (key : Std.Array Std.U8 32#usize) :
    keyBytes (Std.Array.to_slice key) = toBytes (key256 key) := by
  apply ByteArray.ext
  simp [keyBytes, key256, Std.Array.to_slice]
  rfl

theorem aesCiph_eq128 (K : Vector UInt8 (4 * Aes.aes128.Nk)) :
    aesCiph Aes.aes128 K = fun B => Aes.cipher B 10 (Aes.keyExpansion 4 10 (toBytes K)) := rfl

theorem aesCiph_eq256 (K : Vector UInt8 (4 * Aes.aes256.Nk)) :
    aesCiph Aes.aes256 K = fun B => Aes.cipher B 14 (Aes.keyExpansion 8 14 (toBytes K)) := rfl

/-- `c` is counter mode under `ciph` from the initial counter block `T1`, with the first `o`
keystream octets spent: `ciph` is AES under a schedule the engine holds, the engine keeps the
rest of keystream block `o / 16` when `o` is not a block boundary, and the counter is the next
unused counter block. -/
def CtrState {R : Std.Usize} (c : ctr.Ctr R) (ciph : Block → Block) (T1 : Block) (o : Nat) :
    Prop :=
  cpuHasAes = true ∧ ∃ nr W, ciph = (fun B => Aes.cipher B nr W) ∧ (nr = 10 ∨ nr = 14) ∧
    R.val = nr + 1 ∧ ∃ keys pad used, c.engine = .Armv8 keys pad used ∧ KeysOk keys W nr ∧
      used.val = o % 16 ∧ PadAt (Ctr.keystream ciph T1) pad used o ∧
      c.counter.val = (int T1 + (o + 15) / 16) % 2 ^ 128

/-- `apply(data)` from keystream octet `o` returns `data` XOR keystream octets `o` to
`o + data.length` and moves to octet `o + data.length`. -/
theorem apply_spec {R : Std.Usize} (c : ctr.Ctr R) (ciph : Block → Block) (T1 : Block) (o : Nat)
    (hs : CtrState c ciph T1 o) (data : Slice Std.U8) :
    ctr.Ctr.apply c data ⦃ r =>
      CtrState r.1 ciph T1 (o + data.length) ∧ XorAt (Ctr.keystream ciph T1) o data.val r.2.val ⦄ := by
  obtain ⟨hcpu, nr, W, rfl, hnr, hR, keys, pad, used, he, hk, hu, hp, hc⟩ := hs
  unfold ctr.Ctr.apply
  rw [he]
  simp only
  step as ⟨rounds, hr⟩
  have hrv : rounds.val = nr := by omega
  step with apply_armv8_spec hcpu keys rounds (by omega) W (by rw [hrv]; exact hk) T1 o pad used
    c.counter hu (by rw [hrv]; exact hp) hc data as ⟨pad1, used1, c1, d1, hpost⟩
  obtain ⟨hu1, hp1, hc1, hx⟩ := hpost
  rw [hrv] at hp1 hx
  exact ⟨⟨hcpu, nr, W, rfl, hnr, hR, keys, pad1, used1, rfl, hk, hu1, hp1, hc1⟩, hx⟩

theorem r128 : ctr.AES128_ROUND_KEYS = 11#usize := by unfold ctr.AES128_ROUND_KEYS; rfl
theorem r256 : ctr.AES256_ROUND_KEYS = 15#usize := by unfold ctr.AES256_ROUND_KEYS; rfl

/-- `Aes128Ctr::new(K, IV)` is counter mode under AES-128 with key `K` from the initial counter
block `IV`, with no keystream spent. -/
theorem new128_spec (hcpu : cpuHasAes = true) (key iv : Std.Array Std.U8 16#usize) :
    ctr.Ctr11.new key iv ⦃ c => CtrState c (aesCiph Aes.aes128 (key128 key)) (blk iv) 0 ⦄ := by
  have hl : (Std.Array.to_slice key).length = 16 := by simp
  have hq : Slice.len (Std.Array.to_slice key) = 16#usize := by
    apply UScalar.eq_of_val_eq; rw [Slice.len_val, hl]; rfl
  unfold ctr.Ctr11.new ctr.Engine.detect ctr.Engine.armv8 ctr.Engine.key_len_is_valid ctr.Ctr.keyed
    aes.armv8.expand aes.armv8.available
  simp only [lift, bind_ok, hcpu, massert, r128, r256, hq, ↓reduceIte, decide_true,
    Bool.true_or]
  step with Armv8.expand128_spec (Std.Array.to_slice key) hl as ⟨ks, hks⟩
  refine ⟨hcpu, 10, _, by rw [aesCiph_eq128, keyBytes128], Or.inl rfl, rfl, ks, _, 0#u8, rfl, hks,
    rfl, fun h => absurd rfl h, ?_⟩
  rw [from_be_bytes_val]
  have := int_lt (blk iv)
  omega

/-- `Aes256Ctr::new(K, IV)` is counter mode under AES-256 with key `K` from the initial counter
block `IV`, with no keystream spent. -/
theorem new256_spec (hcpu : cpuHasAes = true) (key : Std.Array Std.U8 32#usize)
    (iv : Std.Array Std.U8 16#usize) :
    ctr.Ctr15.new key iv ⦃ c => CtrState c (aesCiph Aes.aes256 (key256 key)) (blk iv) 0 ⦄ := by
  have hl : (Std.Array.to_slice key).length = 32 := by simp
  have hq : Slice.len (Std.Array.to_slice key) = 32#usize := by
    apply UScalar.eq_of_val_eq; rw [Slice.len_val, hl]; rfl
  unfold ctr.Ctr15.new ctr.Engine.detect ctr.Engine.armv8 ctr.Engine.key_len_is_valid ctr.Ctr.keyed
    aes.armv8.expand aes.armv8.available
  have h1 : ¬ (32#usize = 16#usize) := by
    intro h; have := congrArg UScalar.val h; simp at this
  have h2 : ¬ (15#usize = 11#usize) := by
    intro h; have := congrArg UScalar.val h; simp at this
  simp only [lift, bind_ok, hcpu, massert, r128, r256, hq, h1, h2, ↓reduceIte, decide_true,
    decide_false, Bool.or_true]
  step with Armv8.expand256_spec (Std.Array.to_slice key) hl as ⟨ks, hks⟩
  refine ⟨hcpu, 14, _, by rw [aesCiph_eq256, keyBytes256], Or.inr rfl, rfl, ks, _, 0#u8, rfl, hks,
    rfl, fun h => absurd rfl h, ?_⟩
  rw [from_be_bytes_val]
  have := int_lt (blk iv)
  omega

/-- `restart(iv)` from any state is counter mode under the same cipher from the initial counter
block `iv`, with no keystream spent. -/
theorem restart_spec {R : Std.Usize} (c : ctr.Ctr R) (ciph : Block → Block) (T1 : Block) (o : Nat)
    (hs : CtrState c ciph T1 o) (iv : Std.Array Std.U8 16#usize) :
    ctr.Ctr.restart c iv ⦃ c1 => CtrState c1 ciph (blk iv) 0 ⦄ := by
  obtain ⟨hcpu, nr, W, rfl, hnr, hR, keys, pad, used, he, hk, _, _, _⟩ := hs
  unfold ctr.Ctr.restart
  rw [he]
  simp only [lift, bind_ok]
  step*
  refine ⟨hcpu, nr, W, rfl, hnr, hR, keys, _, 0#u8, rfl, hk, rfl, fun h => absurd rfl h, ?_⟩
  rw [from_be_bytes_val]
  have := int_lt (blk iv)
  omega

end AesGcm.CtrHost
