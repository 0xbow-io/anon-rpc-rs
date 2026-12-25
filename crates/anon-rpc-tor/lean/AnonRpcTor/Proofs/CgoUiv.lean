import AnonRpcTor.Proofs.CgoPrf

/-!
# UIV+, proposal 359's wide-block cipher

`split_body` cuts a cell body into the tag `X_L` and the rest `X_R` and writes them back in
place (`split_body_spec`). `Uiv::encrypt` is `ENC_UIV` (`uiv_encrypt_spec`), `Uiv::decrypt` is
`DEC_UIV` (`uiv_decrypt_spec`), `Uiv::new` keys `(J, S)` from `J | S` (`uiv_new_spec`) and
`Uiv::update` is `UPDATE_UIV` (`uiv_update_spec`). `UivOk` relates a `Uiv` to its key.
-/

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Cgo

open Aead.Spec AnonRpcTor.Spec.Cgo AesGcm.GhashHash

theorem split_first_chunk_mut_spec {T : Type} (N : Std.Usize) (s : Slice T) (h : N.val ≤ s.length) :
    core.slice.Slice.split_first_chunk_mut N s ⦃ r => ∃ a t, r.1 = some (a, t) ∧
      a.val = s.val.take N.val ∧ t.val = s.val.drop N.val ∧
      ∀ (a' : Std.Array T N) (t' : Slice T), t'.length = s.length - N.val →
        (r.2 (some (a', t'))).val = a'.val ++ t'.val ⦄ := by
  unfold core.slice.Slice.split_first_chunk_mut
  rw [dif_pos h]
  simp only [WP.spec_ok]
  refine ⟨_, _, rfl, by simp, by simp, ?_⟩
  intro a' t' ht'
  simp [ht']

theorem try_from_mut_spec {T : Type} (N : Std.Usize) (s : Slice T) (h : s.length = N.val) :
    core.array.TryFromMutArraySlice.try_from N s ⦃ r => ∃ a, r.1 = .Ok a ∧ a.val = s.val ∧
      ∀ a' : Std.Array T N, (r.2 (.Ok a')).val = a'.val ⦄ := by
  unfold core.array.TryFromMutArraySlice.try_from
  have hl : s.len = N := by apply UScalar.eq_of_val_eq; simp [Slice.len_val]; omega
  rw [dif_pos hl]
  simp only [WP.spec_ok]
  refine ⟨_, rfl, by simp, ?_⟩
  intro a'
  have : a'.length = s.length := by simp [h]
  simp [this]

theorem split_body_spec (body : Std.Array Std.U8 509#usize) :
    cgo.split_body body ⦃ r => ∃ left right, r.1 = some (left, right) ∧
      left.val = body.val.take 16 ∧ right.val = body.val.drop 16 ∧
      ∀ a b, (r.2 (some (a, b))).val = a.val ++ b.val ⦄ := by
  unfold cgo.split_body
  step*
  step with split_first_chunk_mut_spec 16#usize s (by simp [Slice.length, s_post]) as
    ⟨o, back, a, t, ho, ha, ht, hback⟩
  rw [ho]
  step with try_from_mut_spec 493#usize t (by simp [Slice.length, ht, s_post]) as
    ⟨r, tb, b, hr, hb, htb⟩
  rw [hr]
  refine (WP.spec_ok _).mpr ⟨a, b, rfl, by simp [ha, s_post], by simp [hb, ht, s_post], ?_⟩
  intro a' b'
  show (to_slice_mut_back (back (some (a', tb (.Ok b'))))).val = a'.val ++ b'.val
  have h1 : (tb (.Ok b')).length = s.length - 16 := by
    simp [Slice.length, htb, s_post]
  rw [to_slice_mut_back_post, Std.Array.from_slice_val _ _ (by rw [hback _ _ h1]; simp [htb]),
    hback _ _ h1, htb]

theorem bytesOf_get! (l : List Std.U8) (j : Nat) (hj : j < l.length) :
    (bytesOf l).get! j = toU8 (l[j]'hj) := by
  simp only [ByteArray.get!, bytesOf, u8s]
  rw [getElem!_pos _ _ (by simpa using hj)]
  simp

/-- `n` octets of an extracted list from `i` are the array cut there. -/
theorem vec_bytes {N : Std.Usize} (a : Std.Array Std.U8 N) (l : List Std.U8) (i : Nat)
    (hlen : i + N.val ≤ l.length) (h : a.val = (l.drop i).take N.val) :
    vec a = take (bytesOf l) i N.val := by
  apply Vector.ext
  intro j hj
  simp only [vec, take, Vector.getElem_ofFn]
  rw [bytesOf_get! _ _ (by omega)]
  simp [h, List.getElem_take, List.getElem_drop]

theorem cellOf_join (b : Std.Array Std.U8 509#usize) (a : Std.Array Std.U8 16#usize)
    (c : Std.Array Std.U8 493#usize) (h : b.val = a.val ++ c.val) :
    cellOf b = (blk a, bytesOf c.val) := by
  have ha : a.val.length = 16 := by simp
  have hc : c.val.length = 493 := by simp
  simp only [cellOf]
  congr 1
  · have e : vec a = take (bytesOf b.val) 0 16 := vec_bytes a b.val 0 (by simp) (by simp [h, ha])
    rw [blk_vec, e]
  · apply ByteArray.ext
    apply Array.ext'
    simp only [ByteArray.data_extract, Array.toList_extract, bytesOf, u8s, h, List.map_append,
      List.extract_eq_drop_take]
    simp [ha, hc, List.drop_append]

/-- `u` is UIV+ keyed with `k` in direction `Dr`. -/
def UivOk (P : Prims) {D : Type} (Dr : Dir D) (u : cgo.Uiv D) (k : UivKey) : Prop :=
  EtOk P Dr u.j k.j ∧ PrfOk P u.s k.s

theorem uiv_new_spec (P : Prims) {D : Type} (Dr : Dir D) (keys : Std.Array Std.U8 64#usize) :
    cgo.Uiv.new Dr.inst keys ⦃ u => UivOk P Dr u (UivKey.ofBytes (vec keys)) ⦄ := by
  unfold cgo.Uiv.new
  step with split_keys_spec keys as ⟨j, s, hj, hs⟩
  step with et_new_spec P Dr j as ⟨e, he⟩
  step with prf_new_spec P s as ⟨p, hp⟩
  refine ⟨?_, ?_⟩
  · simp only [UivKey.ofBytes]
    have e : vec j = part (vec keys) 0 32 (by simp) := vec_part j keys 0 (by simp) (by simp [hj])
    rw [← e]
    exact he
  · simp only [UivKey.ofBytes]
    have e : vec s = part (vec keys) 32 32 (by simp) := vec_part s keys 32 (by simp) (by simp [hs])
    rw [← e]
    exact hp

theorem uiv_update_spec (P : Prims) {D : Type} (Dr : Dir D) (u : cgo.Uiv D) (k : UivKey)
    (hu : UivOk P Dr u k) (nonce : Std.Array Std.U8 16#usize) :
    cgo.Uiv.update Dr.inst u nonce ⦃ r => UivOk P Dr r.1 (updateUiv k (blk nonce)).1 ∧
      blk r.2 = (updateUiv k (blk nonce)).2 ⦄ := by
  unfold cgo.Uiv.update
  step with update_stream_spec P u.s k.s hu.2 nonce as ⟨seed, p, hp, hseed⟩
  step with split_seed_spec seed as ⟨keys, next, hk, hn⟩
  step with uiv_new_spec P Dr keys as ⟨u', hu'⟩
  obtain ⟨w, hw⟩ := wipe_u8 P seed
  simp only [hw, bind_ok, WP.spec_ok]
  have hl : seed.val.length = 80 := by simp
  refine ⟨?_, ?_⟩
  · simp only [updateUiv, ← hseed]
    have e : vec keys = take (bytesOf seed.val) 0 64 :=
      vec_bytes keys seed.val 0 (by simp) (by simp [hk])
    rw [← e]
    exact hu'
  · simp only [updateUiv, ← hseed]
    have e : vec next = take (bytesOf seed.val) 64 16 :=
      vec_bytes next seed.val 64 (by simp) (by simp [hn, hl])
    rw [blk_vec, e]

theorem uiv_encrypt_spec (P : Prims) (u : cgo.Uiv cgo.Encrypt) (k : UivKey)
    (hu : UivOk P (encDir P) u k) (tag : Std.Array Std.U8 16#usize) (ad : Std.U8)
    (body : Std.Array Std.U8 509#usize) :
    cgo.UivEncrypt.encrypt u tag ad body ⦃ r => UivOk P (encDir P) r.1 k ∧
      cellOf r.2 = encUiv k (tweak (blk tag) (toU8 ad)) (cellOf body) ⦄ := by
  unfold cgo.UivEncrypt.encrypt
  step with split_body_spec body as ⟨sp, back, left, right, hs, hl, hr, hback⟩
  rw [hs]
  simp only [massert, Option.isSome_some, if_true, bind_ok]
  step with et_apply_spec P (encDir P) u.j k.j hu.1 tag ad right left as ⟨l1, hl1⟩
  step with xor_payload_spec P u.s k.s hu.2 l1 right as ⟨p1, r1, hp1, hr1⟩
  refine ⟨⟨hu.1, hp1⟩, ?_⟩
  have hb : cellOf body = (blk left, bytesOf right.val) :=
    cellOf_join body left right (by rw [hl, hr, List.take_append_drop])
  rw [cellOf_join _ l1 r1 (hback l1 r1), hb]
  simp only [encUiv, encEt]
  rw [hr1, hl1]

theorem uiv_decrypt_spec (P : Prims) (u : cgo.Uiv cgo.Decrypt) (k : UivKey)
    (hu : UivOk P (decDir P) u k) (tag : Std.Array Std.U8 16#usize) (ad : Std.U8)
    (body : Std.Array Std.U8 509#usize) :
    cgo.UivDecrypt.decrypt u tag ad body ⦃ r => UivOk P (decDir P) r.1 k ∧
      cellOf r.2 = decUiv k (tweak (blk tag) (toU8 ad)) (cellOf body) ⦄ := by
  unfold cgo.UivDecrypt.decrypt
  step with split_body_spec body as ⟨sp, back, left, right, hs, hl, hr, hback⟩
  rw [hs]
  simp only [massert, Option.isSome_some, if_true, bind_ok]
  step with xor_payload_spec P u.s k.s hu.2 left right as ⟨p1, r1, hp1, hr1⟩
  step with et_apply_spec P (decDir P) u.j k.j hu.1 tag ad r1 left as ⟨l1, hl1⟩
  refine ⟨⟨hu.1, hp1⟩, ?_⟩
  have hb : cellOf body = (blk left, bytesOf right.val) :=
    cellOf_join body left right (by rw [hl, hr, List.take_append_drop])
  rw [cellOf_join _ l1 r1 (hback l1 r1), hb]
  simp only [decUiv, decEt]
  rw [hl1, hr1]

end AnonRpcTor.Cgo
