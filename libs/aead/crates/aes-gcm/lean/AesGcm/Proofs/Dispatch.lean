import AesGcm.Proofs.GcmSeal
import AesGcm.Proofs.GhashPortable
import AesGcm.Proofs.Armv8Key
import AesGcm.Proofs.Armv8Ctr
import AesGcm.Proofs.PmullHash

/-!
# Every backend runs one AES and one GHASH

`Aes` (`src/aes/mod.rs`) and `ghash::Key` (`src/ghash/mod.rs`) each hold the portable form or the
Armv8 one. `AesHolds c nr W` says that `c` holds the key schedule `W` in either form, and
`KeyHolds k H` that `k` holds the subkey `H`; the Armv8 forms also need a CPU that has the
instructions, because `expand` and `powers` panic otherwise, and an Armv8 schedule has 10 or 14
rounds, because `expand` takes only 16- and 32-octet keys. Counter mode and GHASH return the
same octets for both forms (`gctr_spec`, `hash_spec`), and the constructors establish the
predicates (`aes_new_spec`, `key_new_spec`).
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.Dispatch

open Aead.Spec Aead.Spec.Gcm AesGcm.Gf128 AesGcm.GhashHash AesGcm.GcmCtr
  AesGcm.GcmCtrLoop AesGcm.GcmGctr AesGcm.AesKey

/-! ## AES -/

/-- `c` holds the schedule `W` for `nr` rounds, on either backend. -/
def AesHolds (c : aes.Aes) (nr : Nat) (W : _root_.Array Aes.Word) : Prop :=
  PortableAes c nr W ∨ cpuHasAes = true ∧ (nr = 10 ∨ nr = 14) ∧ c.rounds.val = nr ∧
    ∃ keys, c.schedule = aes.Schedule.Armv8 keys ∧ Armv8.KeysOk keys W nr

theorem int_inc32 (X : Block) : int (inc32 X) = incN (int X) 1 :=
  (congrArg int (inc32_eq X)).trans (int_ofInt _ (incN_lt _ _ (int_lt _)))

/-- `ctrDone_gctr` from a block's value, which the Armv8 loop keeps instead of its octets. -/
theorem ctrDone_inc (ciph : Block → Block) (J : Block) (b0 b : Slice Std.U8)
    (h : CtrDone ciph (incN (int J) 1) b0 b b0.length) :
    bytesOf b.val = gctr ciph (inc32 J) (bytesOf b0.val) := by
  rw [← int_inc32] at h
  exact GcmSeal.ctrDone_gctr ciph _ b0 b h

/-- SP 800-38D sections 7.1 steps 3 and 6, on either backend: `Gcm::gctr(J0, buffer)` returns
`CIPH_K(J0)` and `GCTR_K(inc_32(J0), buffer)`. -/
@[step] theorem gctr_spec (g : gcm.Gcm) (nr : Nat) (W : _root_.Array Aes.Word) (hc : AesHolds g.aes nr W)
    (hnr : nr = 10 ∨ nr = 12 ∨ nr = 14) (j0 : Std.Array Std.U8 16#usize) (buffer : Slice Std.U8) :
    gcm.Gcm.gctr g j0 buffer ⦃ p => blk p.1 = Aes.cipher (blk j0) nr W ∧
      bytesOf p.2.val = gctr (fun B => Aes.cipher B nr W) (inc32 (blk j0)) (bytesOf buffer.val) ⦄ := by
  rcases hc with hc | ⟨hcpu, h14, hr, keys, hs, hk⟩
  · exact GcmSeal.gctr_spec g nr W hc hnr j0 buffer
  · subst hr
    obtain ⟨⟨p, c⟩, e, hp, hd⟩ := eq_ok_of_spec
      (Armv8.gctr_spec hcpu keys g.aes.rounds h14 W hk j0 buffer)
    unfold gcm.Gcm.gctr aes.Aes.gctr
    rw [hs]
    simp only [e, bind_ok]
    have hc : bytesOf c.val = gctr (fun B => Aes.cipher B g.aes.rounds.val W) (inc32 (blk j0))
        (bytesOf buffer.val) := by
      exact ctrDone_inc _ _ _ _ hd
    simpa [WP.spec_ok] using ⟨hp, hc⟩

/-- FIPS 197 section 5.1 on either backend: `encrypt1` runs `CIPHER()` on one block. -/
theorem encrypt1_spec (c : aes.Aes) (nr : Nat) (W : _root_.Array Aes.Word) (hc : AesHolds c nr W)
    (hnr : nr = 10 ∨ nr = 12 ∨ nr = 14) (block : Std.Array Std.U8 16#usize) :
    aes.Aes.encrypt1 c block ⦃ r => blk r = Aes.cipher (blk block) nr W ⦄ := by
  rcases hc with hc | ⟨hcpu, h14, hr, keys, hs, hk⟩
  · exact encrypt1_portable_spec c nr W hc hnr block
  · subst hr
    unfold aes.Aes.encrypt1
    rw [hs]
    simp only [lift, bind_ok, Array.to_slice_mut]
    step with Armv8.gctr_spec hcpu keys c.rounds h14 W hk block _ as ⟨p, c, hp, hd⟩
    exact hp

/-- `Aes::new` expands a 16- or 32-octet key with FIPS 197's Algorithm 2, on either backend. -/
theorem aes_new_spec (key : Slice Std.U8) (h : key.length = 16 ∨ key.length = 32)
    (b : aes.Backend) (hb : b = .Armv8 → cpuHasAes = true) :
    aes.Aes.new key b ⦃ c => ∃ nk nr, Params key.length nk nr ∧
      AesHolds c nr (Aes.keyExpansion nk nr (keyBytes key)) ⦄ := by
  cases b with
  | Portable =>
    apply WP.spec_mono (AesKey.new_portable_spec key (by omega))
    rintro c ⟨nk, nr, hp, hc⟩
    exact ⟨nk, nr, hp, Or.inl hc⟩
  | Armv8 =>
    have hcpu := hb rfl
    have hl : (Slice.len key).val = key.length := by simp
    unfold aes.Aes.new
    step with parameters_spec (Slice.len key) (by rw [hl]; omega) as ⟨nk, nr, hp⟩
    rw [hl] at hp
    unfold aes.armv8.expand aes.armv8.available
    have hq : ∀ c : Std.Usize, Slice.len key = c ↔ key.length = c.val := fun c => by
      rw [← hl]; exact UScalar.eq_equiv _ c
    simp only [hcpu, bind_ok, massert, ↓reduceIte, hq]
    rcases h with h | h
    · have e : nk.val = 4 ∧ nr.val = 10 := by unfold Params at hp; omega
      simp [h]
      step with Armv8.expand128_spec key h as ⟨ks, hks⟩
      refine ⟨4, 10, by unfold Params; omega, Or.inr ⟨hcpu, Or.inl rfl, e.2, ks, rfl, hks⟩⟩
    · have e : nk.val = 8 ∧ nr.val = 14 := by unfold Params at hp; omega
      simp [h]
      step with Armv8.expand256_spec key h as ⟨ks, hks⟩
      refine ⟨8, 14, by unfold Params; omega, Or.inr ⟨hcpu, Or.inr rfl, e.2, ks, rfl, hks⟩⟩

theorem aes_detect_spec :
    aes.Backend.detect ⦃ b => b = .Armv8 → cpuHasAes = true ⦄ := by
  unfold aes.Backend.detect aes.armv8.available
  cases h : cpuHasAes <;> simp

/-! ## GHASH -/

/-- `k` holds the hash subkey `H`, on either backend. -/
def KeyHolds (k : ghash.Key) (H : Block) : Prop :=
  PortableKey k H ∨ cpuHasPmull = true ∧
    ∃ ps, k = ghash.Form.Pmull ps ∧ Pmull.PowersOk ps (ψ H)

theorem blk_be_int (y : Std.U128) (X : Block) (h : y.val = int X) :
    blk (core.num.U128.to_be_bytes y) = X := by
  rw [blk_to_be_bytes, h, ofInt_int]

/-- SP 800-38D section 7.1 step 5 on either backend: with `lengths = [len(A)]_64 || [len(C)]_64`
in bits, `Key::hash(A, C, lengths)` returns
`S = GHASH_H(A || 0^v || C || 0^u || [len(A)]_64 || [len(C)]_64)`. -/
theorem hash_spec (k : ghash.Key) (H : Block) (hk : KeyHolds k H)
    (aad ct : Slice Std.U8) (lengths : Std.Array Std.U8 16#usize)
    (hlen : u8s lengths.val =
      (numToBeBytes (8 * aad.length) 8 ++ numToBeBytes (8 * ct.length) 8).data.toList) :
    ghash.Key.hash k aad ct lengths ⦃ out =>
      Aead.Spec.Gcm.S H (bytesOf aad.val) (bytesOf ct.val) = some (blk out) ⦄ := by
  rcases hk with hk | ⟨hcpu, ps, rfl, hp⟩
  · exact GhashHash.hash_spec k H hk aad ct lengths hlen
  · unfold ghash.Key.hash
    simp only
    have ha : aad.length ≤ Usize.max := aad.property
    have hc : ct.length ≤ Usize.max := ct.property
    have hm : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
    step with Pmull.hash_spec hcpu H ps hp aad ct lengths (by omega) as ⟨r, hr⟩
    have hsz : ∀ l : List Std.U8, (bytesOf l).size = l.length := by
      intro l; show ((u8s l).toArray).size = l.length; simp [u8s]
    rw [S_eq H _ _ (blk lengths) (by rw [hsz, hsz]; exact hlen.symm.trans (by simp [blk, u8s])),
      blk_be_int r _ hr]
    rfl

/-- `Key::new(h, backend)` keys GHASH with the subkey `H = h`. -/
theorem key_new_spec (h : Std.Array Std.U8 16#usize) (b : ghash.Backend)
    (hb : b = .Pmull → cpuHasPmull = true) :
    ghash.Key.new h b ⦃ k => KeyHolds k (blk h) ⦄ := by
  cases b with
  | Portable =>
    apply WP.spec_mono (GhashHash.key_new_spec GhashPortable.clmulSpec h)
    exact fun k hk => Or.inl hk
  | Pmull =>
    have hcpu := hb rfl
    unfold ghash.Key.new
    step as ⟨h1, hh1⟩
    have hv : h1.val = int (blk h) := by
      rw [← fromBEBytes_toNat h (by simp), ← hh1]; rfl
    step with Pmull.powers_spec hcpu h1 as ⟨ps, hps⟩
    exact Or.inr ⟨hcpu, ps, rfl, by rw [hv] at hps; exact hps⟩

theorem ghash_detect_spec :
    ghash.Backend.detect ⦃ b => b = .Pmull → cpuHasPmull = true ⦄ := by
  unfold ghash.Backend.detect ghash.pmull.available
  cases h : cpuHasPmull <;> simp

end AesGcm.Dispatch
