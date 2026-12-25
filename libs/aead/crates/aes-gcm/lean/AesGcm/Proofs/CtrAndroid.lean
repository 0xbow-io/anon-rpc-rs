import AesGcm.Proofs.CtrAndroidBatch

/-!
# `Aes128Ctr` and `Aes256Ctr` on the Android aarch64 build are SP 800-38A counter mode

`aarch64-linux-android` has no `aes` target feature, so `Engine::detect` (`src/ctr.rs`) asks
`aes::Backend::detect` at run time: the `Armv8` engine, which `CtrHost` proves, where the CPU has
the instructions (the opaque `cpuHasAes`), and the bitsliced `Portable` engine with its `Batch`
(`CtrAndroidBatch`) otherwise. `CtrState c ciph T1 o` says that `c` is counter mode under `ciph`
from the initial counter block `T1` with the first `o` keystream octets spent, on either engine.
`new` starts at octet 0 (`new128_spec`, `new256_spec`) whatever the CPU, and `apply` on `data`
XORs it with keystream octets `o` to `o + data.length` and moves to octet `o + data.length`
(`apply_spec`), so any split of a message across `apply` calls gives the same octets as one call.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.CtrAndroid

open Aead.Spec Aead.Spec.Gcm AesGcm.Gf128 AesGcm.GhashHash AesGcm.Bitsliced AesGcm.AesKey
  AesGcm.Armv8 AesGcm.CtrMode AesGcm.CtrXor AesGcm.CtrArmv8

/-- `c` is counter mode under `ciph` from the initial counter block `T1`, with the first `o`
keystream octets spent: `ciph` is AES under a schedule the engine holds (the Armv8 one only on a
CPU that has the instructions), and either the Armv8 engine keeps the rest of keystream block
`o / 16` when `o` is not a block boundary and the counter is the next unused counter block, or the
batch holds the unspent keystream and the counter is the block after the batch. -/
def CtrState {R : Std.Usize} (c : android.ctr.Ctr R) (ciph : Block → Block) (T1 : Block)
    (o : Nat) : Prop :=
  ∃ nr W, ciph = (fun B => Aes.cipher B nr W) ∧ (nr = 10 ∨ nr = 14) ∧ R.val = nr + 1 ∧
    ((cpuHasAes = true ∧ ∃ keys pad used, c.engine = .Armv8 keys pad used ∧ KeysOk keys W nr ∧
        used.val = o % 16 ∧ PadAt (Ctr.keystream ciph T1) pad used o ∧
        c.counter.val = (int T1 + (o + 15) / 16) % 2 ^ 128) ∨
      (∃ s b, c.engine = .Portable s b ∧ SlicedOk s W nr ∧
        BatchAt (Ctr.keystream ciph T1) T1 b c.counter o))

/-- `apply(data)` from keystream octet `o` returns `data` XOR keystream octets `o` to
`o + data.length` and moves to octet `o + data.length`, on either engine. -/
theorem apply_spec {R : Std.Usize} (c : android.ctr.Ctr R) (ciph : Block → Block) (T1 : Block)
    (o : Nat) (hs : CtrState c ciph T1 o) (data : Slice Std.U8) :
    android.ctr.Ctr.apply c data ⦃ r =>
      CtrState r.1 ciph T1 (o + data.length) ∧ XorAt (Ctr.keystream ciph T1) o data.val r.2.val ⦄ := by
  obtain ⟨nr, W, rfl, hnr, hR, hc⟩ := hs
  unfold android.ctr.Ctr.apply
  rcases hc with ⟨hcpu, keys, pad, used, he, hk, hu, hp, hc⟩ | ⟨sl, b, he, hk, hb⟩
  · rw [he]
    simp only
    step as ⟨rounds, hr⟩
    have hrv : rounds.val = nr := by omega
    step with apply_armv8_spec hcpu keys rounds (by omega) W (by rw [hrv]; exact hk) T1 o pad used
      c.counter hu (by rw [hrv]; exact hp) hc data as ⟨pad1, used1, c1, d1, hpost⟩
    obtain ⟨hu1, hp1, hc1, hx⟩ := hpost
    rw [hrv] at hp1 hx
    exact ⟨⟨nr, W, rfl, hnr, hR, Or.inl ⟨hcpu, keys, pad1, used1, rfl, hk, hu1, hp1, hc1⟩⟩, hx⟩
  · rw [he]
    simp only
    step with batch_apply_spec _ sl _ (portable_enc4 sl nr W hnr hR hk) T1 o b c.counter hb
      data as ⟨b1, c1, d1, hb1, hx⟩
    exact ⟨⟨nr, W, rfl, hnr, hR, Or.inr ⟨sl, b1, rfl, hk, hb1⟩⟩, hx⟩

theorem portable_loop_spec {R : Std.Usize} (all : Std.Array (Std.Array Std.U64 8#usize) 15#usize)
    (sliced : Std.Array (Std.Array Std.U64 8#usize) R) (i : Std.Usize) (hR : R.val ≤ 15)
    (hi : i.val ≤ R.val) (hs : ∀ j < i.val, sliced.val[j]! = all.val[j]!) :
    android.ctr.Engine.portable_loop all sliced i ⦃ r => ∀ j < R.val, r.val[j]! = all.val[j]! ⦄ := by
  unfold android.ctr.Engine.portable_loop
  apply loop.spec_decr_nat
    (fun (x : Std.Array (Std.Array Std.U64 8#usize) R × Std.Usize) => R.val - x.2.val)
    (fun x => x.2.val ≤ R.val ∧ ∀ j < x.2.val, x.1.val[j]! = all.val[j]!)
  · rintro ⟨sl, k⟩ ⟨hk, hsl⟩
    unfold android.ctr.Engine.portable_loop.body
    dsimp only at hk hsl ⊢
    split
    · rename_i hlt
      simp only [lift, bind_ok]
      have hlt2 : k < Slice.len (Std.Array.to_slice all) := by scalar_tac
      simp only [hlt2, ↓reduceIte]
      step as ⟨a, ha⟩
      step as ⟨a1, ha1⟩
      step as ⟨k1, hk1⟩
      refine ⟨by scalar_tac, fun j hj => ?_, by scalar_tac⟩
      by_cases hjk : j = k.val
      · subst hjk
        have hkr : k.val < R.val := by scalar_tac
        have hka : k.val < all.val.length := by have := all.property; scalar_tac
        simp [ha1, ha, hkr, List.getElem?_eq_getElem hka]
      · have : j < k.val := by scalar_tac
        have h := hsl j this
        simp [ha1, hjk]
        simpa using h
    · rename_i hge
      simp only [WP.spec_ok]
      intro j hj
      exact hsl j (by scalar_tac)
  · exact ⟨hi, hs⟩

theorem key_len_spec (R : Std.Usize) (key : Slice Std.U8) (nk nr : Nat)
    (hp : Params key.length nk nr) (hnr : nr = 10 ∨ nr = 14) (hR : R.val = nr + 1) :
    android.ctr.Engine.key_len_is_valid R key ⦃ b => b = true ⦄ := by
  unfold android.ctr.Engine.key_len_is_valid
  have e1 : android.ctr.AES128_ROUND_KEYS = 11#usize := by unfold android.ctr.AES128_ROUND_KEYS; rfl
  have e2 : android.ctr.AES256_ROUND_KEYS = 15#usize := by unfold android.ctr.AES256_ROUND_KEYS; rfl
  have hl : (Slice.len key).val = key.length := by simp
  rw [e1, e2]
  simp only [Params] at hp
  rcases hnr with rfl | rfl
  · have h11 : R = 11#usize := by apply UScalar.eq_of_val_eq; rw [hR]; rfl
    have h16 : Slice.len key = 16#usize := by
      have : key.length = 16 := by omega
      apply UScalar.eq_of_val_eq; rw [hl, this]; rfl
    simp [h11, h16]
  · have h15 : R = 15#usize := by apply UScalar.eq_of_val_eq; rw [hR]; rfl
    have h32 : Slice.len key = 32#usize := by
      have : key.length = 32 := by omega
      apply UScalar.eq_of_val_eq; rw [hl, this]; rfl
    have hne : ¬ (15#usize = 11#usize) := by
      intro h; have := congrArg UScalar.val h; simp at this
    simp [h15, h32, hne]

/-- `Backend::detect` picks Armv8 only on a CPU that has the instructions. -/
theorem aes_detect_spec :
    android.aes.Backend.detect ⦃ b => b = .Armv8 → cpuHasAes = true ⦄ := by
  unfold android.aes.Backend.detect aes.armv8.available
  cases h : cpuHasAes <;> simp

/-- The host's `aes::armv8::expand`, on a CPU with the instructions, expands a 16- or 32-octet key
with FIPS 197's Algorithm 2. -/
theorem expand_spec (hcpu : cpuHasAes = true) (key : Slice Std.U8) (nk nr : Nat)
    (hp : Params key.length nk nr) (hnr : nr = 10 ∨ nr = 14) :
    aes.armv8.expand key ⦃ ks => KeysOk ks (Aes.keyExpansion nk nr (keyBytes key)) nr ⦄ := by
  have hl : (Slice.len key).val = key.length := by simp
  have hq : ∀ c : Std.Usize, Slice.len key = c ↔ key.length = c.val := fun c => by
    rw [← hl]; exact UScalar.eq_equiv _ c
  unfold aes.armv8.expand aes.armv8.available
  simp only [hcpu, bind_ok, massert, ↓reduceIte, hq]
  simp only [Params] at hp
  rcases hnr with rfl | rfl
  · have h : key.length = 16 := by omega
    have e : nk = 4 := by omega
    subst e
    simp [h]
    exact Armv8.expand128_spec key h
  · have h : key.length = 32 := by omega
    have e : nk = 8 := by omega
    subst e
    simp [h]
    exact Armv8.expand256_spec key h

/-- The engine `Engine::detect` builds for a key of `Nk` words: the Armv8 round keys on a CPU that
has the instructions, with nothing buffered, else the sliced round keys with a spent batch. -/
def EngineOk {R : Std.Usize} (e : android.ctr.Engine R) (W : _root_.Array Aes.Word) (nr : Nat) :
    Prop :=
  (cpuHasAes = true ∧ ∃ keys, e = .Armv8 keys (Std.Array.repeat 16#usize 0#u8) 0#u8 ∧
      KeysOk keys W nr) ∨
    (∃ s b, e = .Portable s b ∧ SlicedOk s W nr ∧ b.used.val = 64)

theorem empty_spec : android.ctr.Batch.empty ⦃ b => b.used.val = 64 ⦄ := by
  unfold android.ctr.Batch.empty
  simp [spent]

theorem detect_spec (R : Std.Usize) (key : Slice Std.U8) (nk nr : Nat)
    (hp : Params key.length nk nr) (hnr : nr = 10 ∨ nr = 14) (hR : R.val = nr + 1) :
    android.ctr.Engine.detect R key ⦃ e =>
      EngineOk e (Aes.keyExpansion nk nr (keyBytes key)) nr ⦄ := by
  unfold android.ctr.Engine.detect
  step with aes_detect_spec as ⟨bk, hbk⟩
  cases bk with
  | Portable =>
    simp only
    unfold android.ctr.Engine.portable
    step with key_len_spec R key nk nr hp hnr hR as ⟨v, hv⟩
    subst hv
    simp only [massert, ↓reduceIte, bind_ok]
    step as ⟨i, hi⟩
    step with sliced_schedule_spec key nk nr hp i (by omega) as ⟨all, hall⟩
    step with portable_loop_spec (R := R) all _ 0#usize (by omega) (by simp) (by simp) as ⟨sl, hsl⟩
    step*
    step with empty_spec as ⟨b, hb⟩
    exact Or.inr ⟨sl, b, rfl, fun i hi => by rw [hsl i (by omega)]; exact hall i hi, hb⟩
  | Armv8 =>
    have hcpu := hbk rfl
    simp only
    unfold android.ctr.Engine.armv8
    step with key_len_spec R key nk nr hp hnr hR as ⟨v, hv⟩
    subst hv
    simp only [massert, ↓reduceIte, bind_ok]
    step with expand_spec hcpu key nk nr hp hnr as ⟨ks, hks⟩
    exact Or.inl ⟨hcpu, ks, rfl, hks⟩

theorem keyed_spec {R : Std.Usize} (e : android.ctr.Engine R) (iv : Std.Array Std.U8 16#usize)
    (W : _root_.Array Aes.Word) (nr : Nat) (hnr : nr = 10 ∨ nr = 14) (hR : R.val = nr + 1)
    (he : EngineOk e W nr) :
    android.ctr.Ctr.keyed e iv ⦃ c =>
      CtrState c (fun B => Aes.cipher B nr W) (blk iv) 0 ⦄ := by
  unfold android.ctr.Ctr.keyed
  have e1 : android.ctr.AES128_ROUND_KEYS = 11#usize := by unfold android.ctr.AES128_ROUND_KEYS; rfl
  have e2 : android.ctr.AES256_ROUND_KEYS = 15#usize := by unfold android.ctr.AES256_ROUND_KEYS; rfl
  have hok : ((R = 11#usize) || (R = 15#usize)) = true := by
    rcases hnr with rfl | rfl
    · have : R = 11#usize := by apply UScalar.eq_of_val_eq; rw [hR]; rfl
      simp [this]
    · have : R = 15#usize := by apply UScalar.eq_of_val_eq; rw [hR]; rfl
      simp [this]
  simp only [e1, e2, hok, massert, ↓reduceIte, bind_ok, lift]
  have hc : (core.num.U128.from_be_bytes iv).val = (int (blk iv) + (0 + 64 - 64) / 16) % 2 ^ 128 := by
    rw [from_be_bytes_val]
    have := int_lt (blk iv)
    omega
  have hb0 : ∀ b : android.ctr.Batch, b.used.val = 64 →
      BatchAt (Ctr.keystream (fun B => Aes.cipher B nr W) (blk iv)) (blk iv) b
        (core.num.U128.from_be_bytes iv) 0 := by
    intro b hb
    refine ⟨⟨by omega, fun k hk1 hk2 => absurd hk2 (by omega)⟩, by rw [hb], by rw [hb]; exact hc⟩
  simp only [WP.spec_ok]
  rcases he with ⟨hcpu, keys, rfl, hk⟩ | ⟨sl, b, rfl, hk, hb⟩
  · refine ⟨nr, W, rfl, hnr, hR, Or.inl ⟨hcpu, keys, _, 0#u8, rfl, hk, rfl,
      fun h => absurd rfl h, ?_⟩⟩
    rw [from_be_bytes_val]
    have := int_lt (blk iv)
    omega
  · exact ⟨nr, W, rfl, hnr, hR, Or.inr ⟨sl, b, rfl, hk, hb0 b hb⟩⟩

/-- `Aes128Ctr::new(K, IV)` is counter mode under AES-128 with key `K` from the initial counter
block `IV`, with no keystream spent, on either engine, whatever the CPU. -/
theorem new128_spec (key iv : Std.Array Std.U8 16#usize) :
    android.ctr.Ctr11.new key iv ⦃ c =>
      CtrState c (aesCiph Aes.aes128 (CtrHost.key128 key)) (blk iv) 0 ⦄ := by
  unfold android.ctr.Ctr11.new
  have hp : Params (Std.Array.to_slice key).length 4 10 := by simp [Params]
  simp only [lift, bind_ok]
  step with detect_spec 11#usize (Std.Array.to_slice key) 4 10 hp (Or.inl rfl) rfl as ⟨e, he⟩
  rw [CtrHost.aesCiph_eq128, ← CtrHost.keyBytes128]
  exact keyed_spec e iv _ 10 (Or.inl rfl) rfl he

/-- `Aes256Ctr::new(K, IV)` is counter mode under AES-256 with key `K` from the initial counter
block `IV`, with no keystream spent, on either engine, whatever the CPU. -/
theorem new256_spec (key : Std.Array Std.U8 32#usize) (iv : Std.Array Std.U8 16#usize) :
    android.ctr.Ctr15.new key iv ⦃ c =>
      CtrState c (aesCiph Aes.aes256 (CtrHost.key256 key)) (blk iv) 0 ⦄ := by
  unfold android.ctr.Ctr15.new
  have hp : Params (Std.Array.to_slice key).length 8 14 := by simp [Params]
  simp only [lift, bind_ok]
  step with detect_spec 15#usize (Std.Array.to_slice key) 8 14 hp (Or.inr rfl) rfl as ⟨e, he⟩
  rw [CtrHost.aesCiph_eq256, ← CtrHost.keyBytes256]
  exact keyed_spec e iv _ 14 (Or.inr rfl) rfl he

/-- `restart(iv)` from any state is counter mode under the same cipher from the initial counter
block `iv`, with no keystream spent, on either engine. -/
theorem restart_spec {R : Std.Usize} (c : android.ctr.Ctr R) (ciph : Block → Block) (T1 : Block)
    (o : Nat) (hs : CtrState c ciph T1 o) (iv : Std.Array Std.U8 16#usize) :
    android.ctr.Ctr.restart c iv ⦃ c1 => CtrState c1 ciph (blk iv) 0 ⦄ := by
  have hc : (core.num.U128.from_be_bytes iv).val =
      (int (blk iv) + (0 + 64 - 64) / 16) % 2 ^ 128 := by
    rw [from_be_bytes_val]
    have := int_lt (blk iv)
    omega
  have hb0 : ∀ b : android.ctr.Batch, b.used.val = 64 →
      BatchAt (Ctr.keystream ciph (blk iv)) (blk iv) b (core.num.U128.from_be_bytes iv) 0 := by
    intro b hb
    refine ⟨⟨by omega, fun k hk1 hk2 => absurd hk2 (by omega)⟩, by rw [hb], by rw [hb]; exact hc⟩
  have hsp : ∀ b : android.ctr.Batch, android.ctr.Batch.spend b ⦃ b1 => b1.used.val = 64 ⦄ := by
    intro b
    unfold android.ctr.Batch.spend
    step*
    rw [spent]; rfl
  unfold android.ctr.Ctr.restart
  obtain ⟨nr, W, rfl, hnr, hR, ⟨hcpu, keys, pad, used, he, hk, _⟩ | ⟨sl, b, he, hk, _⟩⟩ := hs
  · rw [he]
    simp only [lift, bind_ok]
    step*
    refine ⟨nr, W, rfl, hnr, hR, Or.inl ⟨hcpu, keys, _, 0#u8, rfl, hk, rfl,
      fun h => absurd rfl h, ?_⟩⟩
    rw [from_be_bytes_val]
    have := int_lt (blk iv)
    omega
  · rw [he]
    simp only [lift, bind_ok]
    step with hsp b as ⟨b1, hb1⟩
    exact ⟨nr, W, rfl, hnr, hR, Or.inr ⟨sl, b1, rfl, hk, hb0 b1 hb1⟩⟩

end AesGcm.CtrAndroid
