import AnonRpcTor.Proofs.CgoSplit

/-!
# `ET`, proposal 359's tweakable block cipher

`Et::new` keys `ENC_BC` or `DEC_BC` with `KB` and POLYVAL with `KU` (`et_new_spec`), the tweak
hash is `UH(KU, T' | AD | X_R)` over the code's two lead blocks and the rest of the payload
(`tweak_hash_spec`), and `Et::apply` is `UH ⊕ BC(KB, M ⊕ UH)` (`et_apply_spec`). `Dir` is a
direction, `encDir` and `decDir` the two the layers use. The wipes the code runs return
(`wipe_total`).
-/

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Cgo

open Aead.Spec AnonRpcTor.Spec.Cgo AesGcm.GhashHash

theorem mapM_ok {α β : Type} (f : α → Result β) (hf : ∀ x, ∃ y, f x = ok y) :
    ∀ l : List α, ∃ l', l.mapM f = ok l' ∧ l'.length = l.length
  | [] => ⟨[], rfl, rfl⟩
  | x :: l => by
    obtain ⟨y, hy⟩ := hf x
    obtain ⟨l', hl, hlen⟩ := mapM_ok f hf l
    refine ⟨y :: l', ?_, by simp [hlen]⟩
    rw [List.mapM_cons, hy, hl]
    simp
    first | rfl | simp [Functor.map] | simp [Functor.map, Result.bind] | (unfold Functor.map; simp; rfl)

theorem wipe_total {T : Type} {N : Std.Usize} (W : ct_wipe.wipe.Wipe T)
    (hW : ∀ x, ∃ y, W.wipe x = ok y) (a : Std.Array T N) :
    ∃ b, Array.Insts.Ct_wipeWipeWipe.wipe W a = ok b := by
  obtain ⟨l', hl, hlen⟩ := mapM_ok W.wipe hW a.val
  unfold Array.Insts.Ct_wipeWipeWipe.wipe
  rw [hl, bind_ok, dif_pos (by simp [hlen])]
  exact ⟨_, rfl⟩

theorem wipe_u8 (P : Prims) {N : Std.Usize} (a : Std.Array Std.U8 N) :
    ∃ b, Array.Insts.Ct_wipeWipeWipe.wipe
      (ct_wipe.wipe.Wipe.Blanket U8.Insts.Ct_wipeWipePlain) a = ok b :=
  wipe_total _ P.wipe a

theorem wipe_blocks (P : Prims) {M : Std.Usize} (a : Std.Array (Std.Array Std.U8 16#usize) M) :
    ∃ b, Array.Insts.Ct_wipeWipeWipe.wipe
      (Array.Insts.Ct_wipeWipeWipe 16#usize
        (ct_wipe.wipe.Wipe.Blanket U8.Insts.Ct_wipeWipePlain)) a = ok b :=
  wipe_total _ (fun x => wipe_u8 P x) a

/-- Discarding a wipe's result: the code after it runs. -/
theorem wipe_bind {α T : Type} {N : Std.Usize} {W : ct_wipe.wipe.Wipe T}
    {a : Std.Array T N} {r : Result α} (h : ∃ b, Array.Insts.Ct_wipeWipeWipe.wipe W a = ok b) :
    (do let _ ← Array.Insts.Ct_wipeWipeWipe.wipe W a; r) = r := by
  obtain ⟨b, hb⟩ := h
  rw [hb, bind_ok]

theorem vec_part {M N : Std.Usize} (a : Std.Array Std.U8 M) (k : Std.Array Std.U8 N) (i : Nat)
    (hi : i + M.val ≤ N.val) (h : a.val = (k.val.drop i).take M.val) :
    vec a = part (vec k) i M.val hi := by
  apply Vector.ext
  intro j hj
  simp only [vec, part, Vector.getElem_ofFn]
  simp [h, List.getElem_take, List.getElem_drop]

theorem blk_vec (a : Std.Array Std.U8 16#usize) : blk a = vec a := rfl

theorem blk_part {N : Std.Usize} (a : Std.Array Std.U8 16#usize) (k : Std.Array Std.U8 N) (i : Nat)
    (hi : i + 16 ≤ N.val) (h : a.val = (k.val.drop i).take 16) :
    blk a = part (vec k) i 16 hi :=
  vec_part a k i hi h

theorem split_first_mut_spec {T : Type} (s : Slice T) (h : 0 < s.length) :
    core.slice.Slice.split_first_mut s ⦃ r => ∃ x t, r.1 = some (x, t) ∧ t.val = s.val.drop 1 ∧
      ∀ y (t' : Slice T), t'.length = s.length - 1 → (r.2 (some (y, t'))).val = y :: t'.val ⦄ := by
  unfold core.slice.Slice.split_first_mut
  rw [dif_pos h]
  simp only [WP.spec_ok]
  refine ⟨_, _, rfl, by simp, ?_⟩
  intro y t' ht'
  simp [ht']

theorem tweak_hash_spec (P : Prims) {D : Type} (inst : cgo.EtDirection D) (e : cgo.Et D)
    (H : Block) (hu : P.UhfKeyed e.ku H) (tag : Std.Array Std.U8 16#usize) (ad : Std.U8)
    (payload : Std.Array Std.U8 493#usize) :
    cgo.Et.tweak_hash inst e tag ad payload ⦃ r =>
      blk r = uh H (tweak (blk tag) (toU8 ad) ++ bytesOf payload.val) ⦄ := by
  unfold cgo.Et.tweak_hash
  simp only [cgo.CGO_BLOCK_LEN]
  step*
  have ha1 : a1.val = List.replicate 16 0#u8 := by
    rw [a1_post]; simp
  step with split_first_mut_spec s1 (by simp [s1_post, ha1]) as ⟨o, back, x, t, hr, ht, hback⟩
  rw [hr]
  simp only
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 t head
    (by simp [ht, s1_post, ha1, head_post, i_post]) as ⟨text1, htext⟩
  subst htext
  have hmid : (to_slice_mut_back (back (some (ad, text1)))).val = ad :: text1.val := by
    have hb := hback ad text1 (by simp [head_post, i_post, s1_post, ha1])
    rw [to_slice_mut_back_post, Std.Array.from_slice_val _ _ (by simp [hb, head_post, i_post]), hb]
  generalize hM : to_slice_mut_back (back (some (ad, text1))) = M at hmid
  have hlead : (index_mut_back M).val = [tag, M] := by
    rw [index_mut_back_post]; simp [Std.Array.set_val_eq]
  obtain ⟨w, hw⟩ := wipe_blocks P (index_mut_back M)
  rw [hw]
  simp only [bind_ok]
  step*
  step with P.hash_padded e.ku H hu _ rest as ⟨hash, hh⟩
  rw [hh, s2_post, Std.Array.val_to_slice, hlead]
  simp only [List.map_cons, List.map_nil]
  rw [show [blk tag, blk M] ++ Polyval.padBlocks (bytesOf rest.val) =
    [blk tag, blk M] ++ Polyval.padBlocks (bytesOf rest.val) from rfl, ← uh_lead]
  congr 1
  apply ByteArray.ext
  simp only [tweak, ByteArray.data_append, ByteArray.data_push, toBytes, bytesOf, u8s, blk, hmid,
    head_post2, head_post3, s_post, Std.Array.val_to_slice, i_post]
  apply Array.ext'
  simp only [Array.toList_append, Array.toList_push, List.map_cons, List.cons_append]
  conv_rhs => rw [← List.take_append_drop (16 - 1) payload.val]
  simp

/-- A direction of `ET`: its block cipher keyed under `K` computes `f K`. -/
structure Dir (D : Type) where
  inst : cgo.EtDirection D
  Keyed : D → Block → Prop
  f : Block → Block → Block
  keyed : ∀ key, inst.keyed key ⦃ d => Keyed d (blk key) ⦄
  apply : ∀ d K, Keyed d K → ∀ x, inst.apply d x ⦃ r => blk r = f K (blk x) ⦄

abbrev encDir (P : Prims) : Dir cgo.Encrypt where
  inst := cgo.Encrypt.Insts.Anon_rpc_torCgoEtDirection
  Keyed := P.EncKeyed
  f := encBc
  keyed := by
    intro key
    simp only [cgo.Encrypt.Insts.Anon_rpc_torCgoEtDirection,
      cgo.Encrypt.Insts.Anon_rpc_torCgoEtDirection.keyed]
    step with P.enc_new key as ⟨e, he⟩
    exact he
  apply := by
    intro d K hd x
    simp only [cgo.Encrypt.Insts.Anon_rpc_torCgoEtDirection,
      cgo.Encrypt.Insts.Anon_rpc_torCgoEtDirection.apply]
    exact P.enc d K hd x

abbrev decDir (P : Prims) : Dir cgo.Decrypt where
  inst := cgo.Decrypt.Insts.Anon_rpc_torCgoEtDirection
  Keyed := P.DecKeyed
  f := decBc
  keyed := by
    intro key
    simp only [cgo.Decrypt.Insts.Anon_rpc_torCgoEtDirection,
      cgo.Decrypt.Insts.Anon_rpc_torCgoEtDirection.keyed]
    step with P.dec_new key as ⟨e, he⟩
    exact he
  apply := by
    intro d K hd x
    simp only [cgo.Decrypt.Insts.Anon_rpc_torCgoEtDirection,
      cgo.Decrypt.Insts.Anon_rpc_torCgoEtDirection.apply]
    exact P.dec d K hd x

/-- `e` is `ET` keyed with `k`. -/
def EtOk (P : Prims) {D : Type} (Dr : Dir D) (e : cgo.Et D) (k : EtKey) : Prop :=
  Dr.Keyed e.kb k.kb ∧ P.UhfKeyed e.ku k.ku

theorem et_new_spec (P : Prims) {D : Type} (Dr : Dir D) (keys : Std.Array Std.U8 32#usize) :
    cgo.Et.new Dr.inst keys ⦃ e => EtOk P Dr e (EtKey.ofBytes (vec keys)) ⦄ := by
  unfold cgo.Et.new
  step with halves_spec keys as ⟨kb, ku, hkb, hku⟩
  step with Dr.keyed kb as ⟨d, hd⟩
  step with P.uhf_new 8#usize (Or.inr rfl) ku as ⟨u, hu⟩
  refine ⟨?_, ?_⟩
  · simp only [EtKey.ofBytes]
    rw [← blk_part kb keys 0 (by simp) (by simp [hkb])]
    exact hd
  · simp only [EtKey.ofBytes]
    rw [← blk_part ku keys 16 (by simp) (by simp [hku])]
    exact hu

theorem xorBlock_comm (a b : Block) : xorBlock a b = xorBlock b a := by
  apply Vector.ext; intro i hi; simp [xorBlock, UInt8.xor_comm]

theorem et_apply_spec (P : Prims) {D : Type} (Dr : Dir D) (e : cgo.Et D) (k : EtKey)
    (he : EtOk P Dr e k) (tag : Std.Array Std.U8 16#usize) (ad : Std.U8)
    (payload : Std.Array Std.U8 493#usize) (block : Std.Array Std.U8 16#usize) :
    cgo.Et.apply Dr.inst e tag ad payload block ⦃ r =>
      blk r = xorBlock (uh k.ku (tweak (blk tag) (toU8 ad) ++ bytesOf payload.val))
        (Dr.f k.kb (xorBlock (blk block) (uh k.ku (tweak (blk tag) (toU8 ad) ++ bytesOf payload.val)))) ⦄ := by
  unfold cgo.Et.apply
  step with tweak_hash_spec P Dr.inst e k.ku he.2 tag ad payload as ⟨mask, hm⟩
  step with xor_block_spec block mask as ⟨b1, h1⟩
  step with Dr.apply e.kb k.kb he.1 b1 as ⟨b2, h2⟩
  step with xor_block_spec b2 mask as ⟨b3, h3⟩
  obtain ⟨w, hw⟩ := wipe_u8 P mask
  rw [hw]
  simp only [bind_ok, WP.spec_ok]
  rw [h3, h2, h1, hm, xorBlock_comm]

end AnonRpcTor.Cgo
