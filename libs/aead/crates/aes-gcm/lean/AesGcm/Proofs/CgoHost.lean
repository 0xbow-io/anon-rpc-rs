import AesGcm.Proofs.CgoDecHost
import AesGcm.Proofs.PolyvalPmull
import AesGcm.Proofs.Dispatch

/-!
# The aarch64 block cipher and POLYVAL against FIPS 197 and RFC 8452

`Aes128Enc::new(key)` keeps `KEYEXPANSION(key)` on either AES backend (`enc_new_spec`), and
`encrypt` is FIPS 197 equation 5.1 (`encrypt_spec`). `Uhf::<N>::new(h)` keys POLYVAL with `H = h`
on either backend: the PMULL powers of `H` when the CPU has PMULL, else GHASH keyed with
`mulX_GHASH(ByteReverse(H))` (`polyval_new_spec`). `hash_padded`, `hash` and `hash_one` then
return RFC 8452 section 3's `POLYVAL(H, X_1, ..., X_n)` of their blocks, the rest padded with
zeros to a whole block.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.Cgo.Host

open Aead.Spec AesGcm.Gf128 AesGcm.GhashHash AesGcm.AesKey AesGcm.PolyvalSpec AesGcm.PolyvalGhash

/-! ## `Aes128Enc` -/

/-- `e` encrypts under the AES-128 key `K`. -/
def EncKeyed (e : block.Aes128Enc) (K : Vector UInt8 16) : Prop :=
  Dispatch.AesHolds e 10 (Aes.keyExpansion 4 10 (toBytes K))

theorem enc_new_spec (key : Std.Array Std.U8 16#usize) :
    block.Aes128Enc.new key ⦃ e => EncKeyed e (blk key) ⦄ := by
  unfold block.Aes128Enc.new
  simp only [lift, bind_ok]
  step with Dispatch.aes_detect_spec as ⟨b, hb⟩
  step with Dispatch.aes_new_spec (Std.Array.to_slice key) (Or.inl (by simp)) b hb
    as ⟨c, nk, nr, hp, hc⟩
  have hl : (Std.Array.to_slice key).length = 16 := by simp
  have e : nk = 4 ∧ nr = 10 := by unfold Params at hp; omega
  obtain ⟨rfl, rfl⟩ := e
  unfold EncKeyed
  rw [← keyBytes_blk]
  exact hc

/-- FIPS 197 equation 5.1: `AES(in, K) = CIPHER(in, 10, KEYEXPANSION(K))`. -/
theorem encrypt_spec (e : block.Aes128Enc) (K : Vector UInt8 16) (h : EncKeyed e K)
    (octets : Std.Array Std.U8 16#usize) :
    block.Aes128Enc.encrypt e octets ⦃ r => blk r = Aes.encrypt Aes.aes128 K (blk octets) ⦄ :=
  Dispatch.encrypt1_spec e 10 _ h (Or.inl rfl) octets

/-! ## POLYVAL -/

/-- `u` computes POLYVAL keyed with `H`: PMULL powers of `H`, or GHASH keyed with
`mulX_GHASH(ByteReverse(H))`. -/
def PolyvalKeyed {N : Std.Usize} (u : polyval.Uhf N) (H : Vector UInt8 16) : Prop :=
  (∃ key b, u = polyval.Form.Ghash key b ∧ blk key = mulX (rev H) ∧
    (b = .Pmull → cpuHasPmull = true)) ∨
  (cpuHasPmull = true ∧ (N.val = 2 ∨ N.val = 8) ∧
    ∃ p, u = polyval.Form.Pmull p ∧ PolyvalPmull.PowersOk p H)

/-- `Uhf::<N>::new(h)`, for `Polyval` (`N = 8`) and `PolyvalBlock` (`N = 2`), keys POLYVAL with
`H = h`. -/
theorem polyval_new_spec (N : Std.Usize) (hN : N.val = 2 ∨ N.val = 8)
    (h : Std.Array Std.U8 16#usize) :
    polyval.Uhf.new N h ⦃ u => PolyvalKeyed u (blk h) ⦄ := by
  unfold polyval.Uhf.new polyval.pmull.available
  cases hc : cpuHasPmull
  · simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    step with Dispatch.ghash_detect_spec as ⟨b, hb⟩
    step with with_spec N h b as ⟨u, key, hu, hk⟩
    exact Or.inl ⟨key, b, hu, hk, hb⟩
  · simp only [bind_ok, ↓reduceIte]
    step with PolyvalPmull.powers_spec hc N hN h as ⟨p, hp⟩
    exact Or.inr ⟨hc, hN, p, rfl, hp⟩

/-- RFC 8452 section 3: `hash_padded(lead, rest)` is `POLYVAL(H, X_1, ..., X_n)` of the lead
blocks and the blocks of `rest` padded with zeros. -/
theorem hash_padded_spec {N : Std.Usize} (u : polyval.Uhf N) (H : Vector UInt8 16) (hu : PolyvalKeyed u H)
    (lead : Slice (Std.Array Std.U8 16#usize)) (rest : Slice Std.U8) :
    polyval.Uhf.hash_padded u lead rest ⦃ out =>
      blk out = Polyval.polyval H (lead.val.map blk ++ Polyval.padBlocks (bytesOf rest.val)) ⦄ := by
  rcases hu with ⟨key, b, rfl, hk, hb⟩ | ⟨hc, hN, p, rfl, hp⟩
  · unfold polyval.Uhf.hash_padded
    simp only
    step with Dispatch.key_new_spec key b hb as ⟨k, hkh⟩
    step with ghash_padded_spec k (blk key) (mulBy_of_keyHolds k _ hkh) lead rest as ⟨out, hout⟩
    rw [hout, polyval_eq_ghash, ← hk, PolyvalPmull.padBlocks_bytesOf]
  · unfold polyval.Uhf.hash_padded
    simp only
    exact PolyvalPmull.hash_spec hc hN p H hp lead rest

/-- RFC 8452 section 3 on `BLOCKS > 0` whole blocks. -/
theorem hash_spec {N BLOCKS : Std.Usize} (u : polyval.Uhf N) (H : Vector UInt8 16) (hu : PolyvalKeyed u H)
    (blocks : Std.Array (Std.Array Std.U8 16#usize) BLOCKS) (hB : 0 < BLOCKS.val) :
    polyval.Uhf.hash u blocks ⦃ out => blk out = Polyval.polyval H (blocks.val.map blk) ⦄ := by
  unfold polyval.Uhf.hash
  have hB' : BLOCKS > 0#usize := by scalar_tac
  simp only [massert, hB', ↓reduceIte, lift, bind_ok]
  apply WP.spec_mono (hash_padded_spec u H hu _ _)
  intro out hout
  rw [hout]
  have he : Polyval.padBlocks (bytesOf (Std.Array.empty Std.U8).val) = [] := by
    simp [Polyval.padBlocks, bytesOf, u8s, ByteArray.size, Std.Array.empty]
  rw [show (Std.Array.to_slice blocks).val = blocks.val by simp [Std.Array.to_slice],
    show (Std.Array.to_slice (Std.Array.empty Std.U8)).val = (Std.Array.empty Std.U8).val by simp [Std.Array.to_slice],
    he, List.append_nil]

/-- RFC 8452 section 3 on one block: `POLYVAL(H, X_1)`. -/
theorem hash_one_spec {N : Std.Usize} (u : polyval.Uhf N) (H : Vector UInt8 16) (hu : PolyvalKeyed u H)
    (block : Std.Array Std.U8 16#usize) :
    polyval.Uhf.hash_one u block ⦃ out => blk out = Polyval.polyval H [blk block] ⦄ := by
  unfold polyval.Uhf.hash_one core.array.from_ref
  simp only [bind_ok]
  apply WP.spec_mono (hash_spec u H hu _ (by simp))
  intro out hout
  rw [hout]
  rfl

end AesGcm.Cgo.Host
