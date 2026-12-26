import AnonRpcTor.Proofs.CgoEt

/-!
# `PRF`, proposal 359's counter-mode pseudorandom function

`Prf::restart` starts counter mode at `MASK(UH(B, T)) + offset`, the masked hash read as a
128-bit big-endian value plus the offset modulo `2^128` (`restart_spec`). So `xor_payload` is
`X_R ⊕ PRF((K, B), T, 0)` (`xor_payload_spec`) and `update_stream` is `PRF((K, B), T, 1)`, the
offset `C = 31` blocks past it (`update_stream_spec`). `PrfOk` relates a `Prf` to its key.
-/

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Cgo

open Aead.Spec AnonRpcTor.Spec.Cgo AesGcm.GhashHash

theorem toU8_and (x y : Std.U8) : toU8 (x &&& y) = toU8 x &&& toU8 y := rfl

theorem last_mut_spec (s : Slice Std.U8) (h : 0 < s.length) :
    core.slice.Slice.last_mut s ⦃ r => r.1 = some s.val[s.length - 1]! ∧
      ∀ y, (r.2 (some y)).val = s.val.set (s.length - 1) y ⦄ := by
  unfold core.slice.Slice.last_mut
  rw [dif_pos h]
  simp only [WP.spec_ok]
  refine ⟨?_, fun y => by simp⟩
  have : s.length - 1 < s.val.length := by simp [Slice.length] at h ⊢; omega
  simp [this]

theorem blk_mask (a b : Std.Array Std.U8 16#usize) (h15 : 15 < a.val.length)
    (h : b.val = a.val.set 15 (a.val[15]! &&& 192#u8)) : blk b = mask (blk a) := by
  apply Vector.ext
  intro j hj
  rw [blk_getElem _ _ hj]
  simp only [mask, Vector.getElem_set]
  have hb : b.val[j]'(by simp; omega) = (a.val.set 15 (a.val[15]! &&& 192#u8))[j]'(by simp; omega) := by
    simp only [h]
  rw [hb, List.getElem_set]
  by_cases hj15 : 15 = j
  · subst hj15
    simp only [if_true, toU8_and, blk_getElem _ _ hj, getElem!_pos a.val 15 h15]
    rfl
  · simp only [hj15, if_false, blk_getElem _ _ hj]

theorem restart_spec (P : Prims) (p : cgo.Prf) (k : PrfKey) (T1 : Block) (o : Nat)
    (hc : P.CtrAt p.k k.k T1 o) (hb : P.UhfKeyed p.b k.b) (tweak : Std.Array Std.U8 16#usize)
    (offset : Std.U128) :
    cgo.Prf.restart p tweak offset ⦃ p' => p'.b = p.b ∧
      P.CtrAt p'.k k.k
        (Gcm.ofInt ((Gcm.int (mask (uh k.b (toBytes (blk tweak)))) + offset.val) % 2 ^ 128)) 0 ⦄ := by
  unfold cgo.Prf.restart
  step with P.hash_one p.b k.b hb tweak as ⟨iv, hiv⟩
  step*
  have hs : 0 < s.length := by simp [Slice.length, s_post]
  step with last_mut_spec s hs as ⟨o1, back, ho, hback⟩
  rw [ho]
  simp only [lift, bind_ok]
  have hm : blk (to_slice_mut_back (back (some (s.val[s.length - 1]! &&& cgo.PRF_IV_MASK)))) =
      mask (blk iv) := by
    apply blk_mask _ _ (by simp)
    have h16 : s.length = 16 := by simp [Slice.length, s_post]
    rw [to_slice_mut_back_post, Std.Array.from_slice_val _ _ (by simp [hback, s_post]), hback]
    simp only [h16, s_post, cgo.PRF_IV_MASK]
  generalize to_slice_mut_back (back (some (s.val[s.length - 1]! &&& cgo.PRF_IV_MASK))) = iv1 at hm
  obtain ⟨w1, hw1⟩ := wipe_u8 P iv1
  simp only [hw1, bind_ok]
  step with P.ctr_restart p.k k.k T1 o hc _ as ⟨c, hc'⟩
  obtain ⟨w2, hw2⟩ := wipe_u8 P (core.num.U128.to_be_bytes
    (core.num.U128.wrapping_add (core.num.U128.from_be_bytes iv1) offset))
  rw [hw2]
  simp only [bind_ok, WP.spec_ok]
  refine ⟨trivial, ?_⟩
  rw [blk_to_be_bytes, core.num.U128.wrapping_add_val_eq, from_be_bytes_val, hm, hiv,
    ← uh_block] at hc'
  have hsz : UScalar.size UScalarTy.U128 = 2 ^ 128 := by simp [UScalar.size_UScalarTyU128, U128.size, U128.numBits]
  rw [hsz] at hc'
  exact hc'

/-- `p` is `PRF` keyed with `k`, its counter anywhere. -/
def PrfOk (P : Prims) (p : cgo.Prf) (k : PrfKey) : Prop :=
  (∃ T1 o, P.CtrAt p.k k.k T1 o) ∧ P.UhfKeyed p.b k.b

theorem prf_new_spec (P : Prims) (keys : Std.Array Std.U8 32#usize) :
    cgo.Prf.new keys ⦃ p => PrfOk P p (PrfKey.ofBytes (vec keys)) ⦄ := by
  unfold cgo.Prf.new
  step with halves_spec keys as ⟨kk, kb, hkk, hkb⟩
  step with P.ctr_new kk cgo.ZERO_IV as ⟨c, hc⟩
  step with P.uhf_new 2#usize (Or.inl rfl) kb as ⟨u, hu⟩
  refine ⟨⟨blk cgo.ZERO_IV, 0, ?_⟩, ?_⟩
  · simp only [PrfKey.ofBytes]
    rw [← blk_part kk keys 0 (by simp) (by simp [hkk])]
    exact hc
  · simp only [PrfKey.ofBytes]
    rw [← blk_part kb keys 16 (by simp) (by simp [hkb])]
    exact hu

theorem bytesOf_size' (l : List Std.U8) : (bytesOf l).size = l.length := by
  simp [bytesOf, u8s, ByteArray.size]

theorem bytesOf_zeros (n : Nat) : bytesOf (List.replicate n 0#u8) = zeros n := by
  simp only [bytesOf, u8s, zeros, List.map_replicate]
  rfl

theorem xor_payload_spec (P : Prims) (p : cgo.Prf) (k : PrfKey) (hp : PrfOk P p k)
    (tweak : Std.Array Std.U8 16#usize) (payload : Std.Array Std.U8 493#usize) :
    cgo.Prf.xor_payload p tweak payload ⦃ r => PrfOk P r.1 k ∧
      bytesOf r.2.val = xorBytes (bytesOf payload.val) (prf k (blk tweak) 0) ⦄ := by
  obtain ⟨⟨T1, o, hc⟩, hb⟩ := hp
  unfold cgo.Prf.xor_payload
  step with restart_spec P p k T1 o hc hb tweak 0#u128 as ⟨p1, hb1, hc1⟩
  step*
  step with P.ctr_apply p1.k k.k _ 0 hc1 s as ⟨c, s1, hr, hx⟩
  refine ⟨⟨⟨_, _, hr⟩, hb1 ▸ hb⟩, ?_⟩
  have hlen : s.val.length = 493 := by simp [s_post]
  have hv : (to_slice_mut_back s1).val = s1.val := by
    rw [to_slice_mut_back_post, Std.Array.from_slice_val _ _ (by rw [hx.1, hlen]; rfl)]
  rw [hv, AesGcm.CtrMode.encrypt_of_xorAt _ _ _ _ hx, s_post, ctr_xor, bytesOf_size']
  rw [show payload.val.length = 493 by simp]
  simp only [prf, ctr, prfStart, payloadLen, if_true, Nat.zero_mul, Nat.add_zero]

theorem update_stream_spec (P : Prims) (p : cgo.Prf) (k : PrfKey) (hp : PrfOk P p k)
    (tweak : Std.Array Std.U8 16#usize) :
    cgo.Prf.update_stream p tweak ⦃ r => PrfOk P r.2 k ∧
      bytesOf r.1.val = prf k (blk tweak) 1 ⦄ := by
  obtain ⟨⟨T1, o, hc⟩, hb⟩ := hp
  unfold cgo.Prf.update_stream
  step with restart_spec P p k T1 o hc hb tweak cgo.PRF_UPDATE_BLOCKS as ⟨p1, hb1, hc1⟩
  step*
  step with P.ctr_apply p1.k k.k _ 0 hc1 s as ⟨c, s1, hr, hx⟩
  refine ⟨⟨⟨_, _, hr⟩, hb1 ▸ hb⟩, ?_⟩
  have hlen : s.val.length = 80 := by simp [s_post]
  have hv : (to_slice_mut_back s1).val = s1.val := by
    rw [to_slice_mut_back_post, Std.Array.from_slice_val _ _ (by rw [hx.1, hlen]; rfl)]
  rw [hv, AesGcm.CtrMode.encrypt_of_xorAt _ _ _ _ hx, s_post]
  have hz : bytesOf (Array.repeat 80#usize 0#u8).val = zeros 80 := by
    rw [← bytesOf_zeros]; rfl
  have h31 : cgo.PRF_UPDATE_BLOCKS.val = 1 * counterOffset := by
    simp [cgo.PRF_UPDATE_BLOCKS, counterOffset]
  rw [hz, h31]
  simp only [prf, ctr, prfStart, seedLen, if_neg (by decide : (1 : Nat) ≠ 0)]

end AnonRpcTor.Cgo
