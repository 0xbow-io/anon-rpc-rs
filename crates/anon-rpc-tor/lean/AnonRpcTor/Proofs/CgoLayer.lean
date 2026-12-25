import AnonRpcTor.Proofs.CgoUiv

/-!
# `cgo.rs`'s layers against proposal 359's level 4

`StOk` relates one direction's `CgoState` to a hop state `(K, N, T')`, and `LayerOk` and
`RelayOk` relate the client's and the relay's layers to the forward and backward states.

The client's layer: `CgoLayer::new` is the states of the circuit key material with `KH`
(`layer_new_spec`); `originate` is `ENC_OP_DEST` and returns the cell's tag (`originate_spec`);
`encrypt_outbound` is `ENC_OP_MID` (`encrypt_spec`); `decrypt_inbound` is `DEC_OP_INNER` for the
hop and returns the tag the cell arrived with when the hop recognizes it (`decrypt_spec`). The
`_held` forms are the same under a held `dit` guard.

The relay's layer: `CgoRelayLayer::new` (`relay_layer_new_spec`); `decrypt_outbound` is `DEC_OR`
(`relay_decrypt_spec`); `encrypt_inbound` is `PROC_OR` (`relay_encrypt_spec`); `originate` is
`ENC_OR` and returns the cell's tag (`relay_originate_spec`).
-/

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Cgo

open Aead.Spec AnonRpcTor.Spec.Cgo AesGcm.GhashHash

theorem cellOf_fst (b : Std.Array Std.U8 509#usize) (a : Std.Array Std.U8 16#usize)
    (h : a.val = b.val.take 16) : (cellOf b).1 = blk a := by
  have e : vec a = take (bytesOf b.val) 0 16 := vec_bytes a b.val 0 (by simp) (by simp [h])
  rw [blk_vec, e]
  rfl

theorem first_chunk_spec {T : Type} (N : Std.Usize) (s : Slice T) (h : N.val ≤ s.length) :
    core.slice.Slice.first_chunk N s ⦃ r => ∃ a : Std.Array T N, r = some a ∧
      a.val = s.val.take N.val ⦄ := by
  unfold core.slice.Slice.first_chunk
  rw [dif_pos h]
  simp only [WP.spec_ok]
  exact ⟨_, rfl, by simp⟩

theorem first_block_spec (body : Std.Array Std.U8 509#usize) :
    cgo.first_block body ⦃ r => blk r = (cellOf body).1 ⦄ := by
  unfold cgo.first_block
  step*
  step with first_chunk_spec 16#usize s (by simp [Slice.length, s_post]) as ⟨o, a, ho, ha⟩
  rw [ho]
  simp only [core.option.OptionShared0T.copied, bind_ok, core.option.Option.unwrap_or, WP.spec_ok]
  rw [cellOf_fst body a (by simp [ha, s_post, Std.Array.val_to_slice])]

theorem first_chunk_mut_spec {T : Type} (N : Std.Usize) (s : Slice T) (h : N.val ≤ s.length) :
    core.slice.Slice.first_chunk_mut N s ⦃ r => (∃ a, r.1 = some a) ∧
      ∀ a : Std.Array T N, (r.2 (some a)).val = a.val ++ s.val.drop N.val ⦄ := by
  unfold core.slice.Slice.first_chunk_mut
  rw [dif_pos h]
  simp only [WP.spec_ok]
  exact ⟨⟨_, rfl⟩, fun a => by simp⟩

theorem set_first_block_spec (body : Std.Array Std.U8 509#usize) (block : Std.Array Std.U8 16#usize) :
    cgo.set_first_block body block ⦃ r => cellOf r = (blk block, (cellOf body).2) ⦄ := by
  unfold cgo.set_first_block
  step*
  step with first_chunk_mut_spec 16#usize s (by simp [Slice.length, s_post]) as ⟨o, back, a, ha, hback⟩
  rw [ha]
  refine (WP.spec_ok _).mpr ?_
  show cellOf (to_slice_mut_back (back (some block))) = _
  have hv : (to_slice_mut_back (back (some block))).val = block.val ++ body.val.drop 16 := by
    rw [to_slice_mut_back_post, Std.Array.from_slice_val _ _ (by simp [hback, s_post]), hback,
      s_post]
  have hd : (body.val.drop 16).length = 493 := by simp
  rw [cellOf_join _ block (Std.Array.make 493#usize (body.val.drop 16) hd) (by simp [hv])]
  have hb := cellOf_join body (Std.Array.make 16#usize (body.val.take 16) (by simp))
    (Std.Array.make 493#usize (body.val.drop 16) hd) (by simp)
  rw [hb]

theorem blk_inj (a b : Std.Array Std.U8 16#usize) : blk a = blk b ↔ a = b := by
  constructor
  · intro h
    apply Std.Array.ext
    apply List.ext_getElem (by simp)
    intro j h1 h2
    have := congrArg (fun v : Block => v[j]'(by simpa using h1)) h
    simp only [blk_getElem _ _ (by simpa using h1)] at this
    apply UScalar.eq_of_val_eq
    have e := congrArg UInt8.toNat this
    simpa [toU8] using e
  · rintro rfl; rfl

/-- `st` is a direction's state `h`: its UIV+ key, nonce and previous tag. -/
def StOk (P : Prims) {D : Type} (Dr : Dir D) (st : cgo.CgoState D) (h : Hop) : Prop :=
  UivOk P Dr st.uiv h.k ∧ blk st.nonce = h.n ∧ blk st.tag = h.t'

theorem blk_zero : blk (Std.Array.repeat 16#usize 0#u8) = Vector.replicate 16 0 := by
  apply Vector.ext
  intro j hj
  rw [blk_getElem _ _ hj]
  have h0 : (Std.Array.repeat 16#usize 0#u8).val = List.replicate 16 0#u8 := Std.Array.repeat_val ..
  simp only [h0, List.getElem_replicate, Vector.getElem_replicate]
  rfl

theorem resume_spec (P : Prims) {D : Type} (Dr : Dir D) (seed : Std.Array Std.U8 80#usize)
    (tag : Std.Array Std.U8 16#usize) :
    cgo.CgoState.resume Dr.inst seed tag ⦃ st =>
      StOk P Dr st { Hop.ofSeed (vec seed) with t' := blk tag } ⦄ := by
  unfold cgo.CgoState.resume
  step with split_seed_spec seed as ⟨keys, nonce, hk, hn⟩
  step with uiv_new_spec P Dr keys as ⟨u, hu⟩
  have ek : vec keys = part (vec seed) 0 64 (by simp) := vec_part keys seed 0 (by simp) (by simp [hk])
  have en : blk nonce = part (vec seed) 64 16 (by simp) :=
    blk_part nonce seed 64 (by simp) (by simp [hn])
  refine ⟨?_, ?_, rfl⟩
  · simp only [Hop.ofSeed]
    rw [← ek]; exact hu
  · simp only [Hop.ofSeed]
    exact en

theorem state_new_spec (P : Prims) {D : Type} (Dr : Dir D) (seed : Std.Array Std.U8 80#usize) :
    cgo.CgoState.new Dr.inst seed ⦃ st => StOk P Dr st (Hop.ofSeed (vec seed)) ⦄ := by
  unfold cgo.CgoState.new
  step with resume_spec P Dr seed _ as ⟨st, hst⟩
  rw [blk_zero] at hst
  exact hst

/-- The client's layer `l` is the forward and backward hop states `σ`. -/
def LayerOk (P : Prims) (l : cgo.CgoLayer) (σ : Hop × Hop) : Prop :=
  StOk P (decDir P) l.forward σ.1 ∧ StOk P (decDir P) l.backward σ.2

/-- The relay's layer `l` is the forward and backward hop states `σ`. -/
def RelayOk (P : Prims) (l : cgo.CgoRelayLayer) (σ : Hop × Hop) : Prop :=
  StOk P (encDir P) l.forward σ.1 ∧ StOk P (encDir P) l.backward σ.2

theorem material_parts (m : Std.Array Std.U8 180#usize) (f b : Std.Array Std.U8 80#usize)
    (kh : Std.Array Std.U8 20#usize) (hf : f.val = m.val.take 80)
    (hb : b.val = (m.val.drop 80).take 80) (hk : kh.val = m.val.drop 160) :
    Hop.ofSeed (vec f) = (ofMaterial (vec m)).1 ∧ Hop.ofSeed (vec b) = (ofMaterial (vec m)).2.1 ∧
      vec kh = (ofMaterial (vec m)).2.2 := by
  have ef : vec f = part (vec m) 0 80 (by simp) := vec_part f m 0 (by simp) (by simp [hf])
  have eb : vec b = part (vec m) 80 80 (by simp) := vec_part b m 80 (by simp) (by simp [hb])
  have hl : (m.val.drop 160).length = 20 := by simp
  have ek : vec kh = part (vec m) 160 20 (by simp) :=
    vec_part kh m 160 (by simp) (by rw [hk, List.take_of_length_le (by simp)])
  exact ⟨by rw [ef]; rfl, by rw [eb]; rfl, by rw [ek]; rfl⟩

theorem layer_new_spec (P : Prims) (m : Std.Array Std.U8 180#usize) :
    cgo.CgoLayer.new m ⦃ r => LayerOk P r.1 ((ofMaterial (vec m)).1, (ofMaterial (vec m)).2.1) ∧
      vec r.2 = (ofMaterial (vec m)).2.2 ⦄ := by
  unfold cgo.CgoLayer.new
  obtain ⟨g, hg⟩ := P.guard
  simp only [hg, bind_ok]
  step with split_material_spec m as ⟨f, b, kh, hf, hb, hk⟩
  step with state_new_spec P (decDir P) f as ⟨sf, hsf⟩
  step with state_new_spec P (decDir P) b as ⟨sb, hsb⟩
  obtain ⟨e1, e2, e3⟩ := material_parts m f b kh hf hb hk
  refine ⟨⟨?_, ?_⟩, e3⟩
  · rw [← e1]; exact hsf
  · rw [← e2]; exact hsb

theorem relay_layer_new_spec (P : Prims) (m : Std.Array Std.U8 180#usize) :
    cgo.CgoRelayLayer.new m ⦃ r =>
      RelayOk P r.1 ((ofMaterial (vec m)).1, (ofMaterial (vec m)).2.1) ∧
      vec r.2 = (ofMaterial (vec m)).2.2 ⦄ := by
  unfold cgo.CgoRelayLayer.new
  obtain ⟨g, hg⟩ := P.guard
  simp only [hg, bind_ok]
  step with split_material_spec m as ⟨f, b, kh, hf, hb, hk⟩
  step with state_new_spec P (encDir P) f as ⟨sf, hsf⟩
  step with state_new_spec P (encDir P) b as ⟨sb, hsb⟩
  obtain ⟨e1, e2, e3⟩ := material_parts m f b kh hf hb hk
  refine ⟨⟨?_, ?_⟩, e3⟩
  · rw [← e1]; exact hsf
  · rw [← e2]; exact hsb

/-! ## The client's layer -/

theorem encOpDest_eq (h : Hop) (ad : UInt8) (M : ByteArray) :
    encOpDest h ad M = (⟨(updateUiv h.k h.n).1, (updateUiv h.k h.n).2, h.n⟩,
      decUiv h.k (tweak h.t' ad) (h.n, M)) := rfl

theorem encOpMid_eq (h : Hop) (ad : UInt8) (c : Cell) :
    encOpMid h ad c = (⟨h.k, h.n, c.1⟩, decUiv h.k (tweak h.t' ad) c) := rfl

theorem encrypt_outbound_held_spec (P : Prims) (l : cgo.CgoLayer) (σ : Hop × Hop)
    (hl : LayerOk P l σ) (ad : Std.U8) (body : Std.Array Std.U8 509#usize) :
    cgo.CgoLayer.encrypt_outbound_held l ad body ⦃ r =>
      cellOf r.2 = (encOpMid σ.1 (toU8 ad) (cellOf body)).2 ∧
      LayerOk P r.1 ((encOpMid σ.1 (toU8 ad) (cellOf body)).1, σ.2) ⦄ := by
  obtain ⟨⟨hu, hn, ht⟩, hb⟩ := hl
  unfold cgo.CgoLayer.encrypt_outbound_held
  step with first_block_spec body as ⟨next, hnext⟩
  step with uiv_decrypt_spec P l.forward.uiv σ.1.k hu l.forward.tag ad body as ⟨u, body1, hu1, hc⟩
  refine ⟨?_, ⟨hu1, hn, hnext⟩, hb⟩
  rw [hc, ht]
  rfl

theorem originate_held_spec (P : Prims) (l : cgo.CgoLayer) (σ : Hop × Hop)
    (hl : LayerOk P l σ) (ad : Std.U8) (body : Std.Array Std.U8 509#usize) :
    cgo.CgoLayer.originate_held l ad body ⦃ r =>
      cellOf r.2.2 = (encOpDest σ.1 (toU8 ad) (cellOf body).2).2 ∧
      blk r.1 = (encOpDest σ.1 (toU8 ad) (cellOf body).2).2.1 ∧
      LayerOk P r.2.1 ((encOpDest σ.1 (toU8 ad) (cellOf body).2).1, σ.2) ⦄ := by
  have hl' := hl
  obtain ⟨⟨hu, hn, ht⟩, hb⟩ := hl'
  unfold cgo.CgoLayer.originate_held
  step with set_first_block_spec body l.forward.nonce as ⟨body1, hb1⟩
  step with encrypt_outbound_held_spec P l σ hl ad body1 as ⟨l1, body2, hc2, hl1⟩
  obtain ⟨⟨hu1, hn1, ht1⟩, hb1'⟩ := hl1
  step with uiv_update_spec P (decDir P) l1.forward.uiv _ hu1 l1.forward.nonce as ⟨u, a, hu2, ha⟩
  step with first_block_spec body2 as ⟨a1, ha1⟩
  rw [encOpDest_eq]
  rw [encOpMid_eq, hb1, hn] at hc2 hb1' hu1 hn1 ht1
  simp only at hc2 hb1' hu1 hn1 ht1
  rw [hn1] at hu2 ha
  refine ⟨hc2, by rw [ha1, hc2], ⟨hu2, ha, ?_⟩, hb1'⟩
  exact ht1

theorem decrypt_inbound_held_spec (P : Prims) (l : cgo.CgoLayer) (σ : Hop × Hop)
    (hl : LayerOk P l σ) (ad : Std.U8) (body : Std.Array Std.U8 509#usize) :
    cgo.CgoLayer.decrypt_inbound_held l ad body ⦃ r =>
      cellOf r.2.2 = decUiv σ.2.k (tweak σ.2.t' (toU8 ad)) (cellOf body) ∧
      LayerOk P r.2.1 (σ.1, (decOpHop σ.2 (toU8 ad) (cellOf body)).1) ∧
      r.1.map blk = (match (decOpHop σ.2 (toU8 ad) (cellOf body)).2 with
        | .mine t _ => some t
        | .passed _ => none) ⦄ := by
  obtain ⟨hf, ⟨hu, hn, ht⟩⟩ := hl
  unfold cgo.CgoLayer.decrypt_inbound_held
  step with first_block_spec body as ⟨arrived, harr⟩
  step with uiv_decrypt_spec P l.backward.uiv σ.2.k hu l.backward.tag ad body as ⟨u, body1, hu1, hc⟩
  step with first_block_spec body1 as ⟨a, ha⟩
  obtain ⟨c, hc1, hc2⟩ := P.ct_eq a l.backward.nonce
  simp only [hc1, hc2, bind_ok]
  rw [ht] at hc
  have hdec : (decUiv σ.2.k (tweak σ.2.t' (toU8 ad)) (cellOf body)).1 = blk a := by
    rw [ha, hc]
  by_cases heq : a = l.backward.nonce
  · simp only [heq, decide_true, if_true]
    have hrec : (decUiv σ.2.k (tweak σ.2.t' (toU8 ad)) (cellOf body)).1 = σ.2.n := by
      rw [hdec, heq, hn]
    step with uiv_update_spec P (decDir P) u σ.2.k hu1 arrived as ⟨u1, a1, hu2, ha1⟩
    refine ⟨by rw [hc], ⟨hf, ?_⟩, ?_⟩
    · simp only [decOpHop, hrec, if_true]
      rw [← harr]
      exact ⟨hu2, ha1, rfl⟩
    · simp only [decOpHop, hrec, if_true, Option.map_some, harr]
  · simp only [heq, decide_false, Bool.false_eq_true, if_false]
    have hrec : ¬ (decUiv σ.2.k (tweak σ.2.t' (toU8 ad)) (cellOf body)).1 = σ.2.n := by
      rw [hdec, ← hn, blk_inj]; exact heq
    refine (WP.spec_ok _).mpr ⟨by rw [hc], ⟨hf, ?_⟩, ?_⟩
    · simp only [decOpHop, hrec, if_false]
      exact ⟨hu1, hn, harr⟩
    · simp only [decOpHop, hrec, if_false, Option.map_none]

theorem originate_spec (P : Prims) (l : cgo.CgoLayer) (σ : Hop × Hop)
    (hl : LayerOk P l σ) (ad : Std.U8) (body : Std.Array Std.U8 509#usize) :
    cgo.CgoLayer.originate l ad body ⦃ r =>
      cellOf r.2.2 = (encOpDest σ.1 (toU8 ad) (cellOf body).2).2 ∧
      blk r.1 = (encOpDest σ.1 (toU8 ad) (cellOf body).2).2.1 ∧
      LayerOk P r.2.1 ((encOpDest σ.1 (toU8 ad) (cellOf body).2).1, σ.2) ⦄ := by
  unfold cgo.CgoLayer.originate
  obtain ⟨g, hg⟩ := P.guard
  simp only [hg, bind_ok]
  exact originate_held_spec P l σ hl ad body

theorem encrypt_spec (P : Prims) (l : cgo.CgoLayer) (σ : Hop × Hop)
    (hl : LayerOk P l σ) (ad : Std.U8) (body : Std.Array Std.U8 509#usize) :
    cgo.CgoLayer.encrypt_outbound l ad body ⦃ r =>
      cellOf r.2 = (encOpMid σ.1 (toU8 ad) (cellOf body)).2 ∧
      LayerOk P r.1 ((encOpMid σ.1 (toU8 ad) (cellOf body)).1, σ.2) ⦄ := by
  unfold cgo.CgoLayer.encrypt_outbound
  obtain ⟨g, hg⟩ := P.guard
  simp only [hg, bind_ok]
  exact encrypt_outbound_held_spec P l σ hl ad body

theorem decrypt_spec (P : Prims) (l : cgo.CgoLayer) (σ : Hop × Hop)
    (hl : LayerOk P l σ) (ad : Std.U8) (body : Std.Array Std.U8 509#usize) :
    cgo.CgoLayer.decrypt_inbound l ad body ⦃ r =>
      cellOf r.2.2 = decUiv σ.2.k (tweak σ.2.t' (toU8 ad)) (cellOf body) ∧
      LayerOk P r.2.1 (σ.1, (decOpHop σ.2 (toU8 ad) (cellOf body)).1) ∧
      r.1.map blk = (match (decOpHop σ.2 (toU8 ad) (cellOf body)).2 with
        | .mine t _ => some t
        | .passed _ => none) ⦄ := by
  unfold cgo.CgoLayer.decrypt_inbound
  obtain ⟨g, hg⟩ := P.guard
  simp only [hg, bind_ok]
  exact decrypt_inbound_held_spec P l σ hl ad body

/-! ## The relay's layer -/

theorem encOr_eq (h : Hop) (ad : UInt8) (M : ByteArray) :
    encOr h ad M = (⟨(updateUiv h.k (encUiv h.k (tweak h.t' ad) (h.n, M)).1).1,
      (updateUiv h.k (encUiv h.k (tweak h.t' ad) (h.n, M)).1).2,
      (encUiv h.k (tweak h.t' ad) (h.n, M)).1⟩, encUiv h.k (tweak h.t' ad) (h.n, M)) := rfl

theorem procOr_eq (h : Hop) (ad : UInt8) (c : Cell) :
    procOr h ad c = (⟨h.k, h.n, (encUiv h.k (tweak h.t' ad) c).1⟩,
      encUiv h.k (tweak h.t' ad) c) := rfl

theorem relay_decrypt_spec (P : Prims) (l : cgo.CgoRelayLayer) (σ : Hop × Hop)
    (hl : RelayOk P l σ) (ad : Std.U8) (body : Std.Array Std.U8 509#usize) :
    cgo.CgoRelayLayer.decrypt_outbound l ad body ⦃ r =>
      cellOf r.2.2 = encUiv σ.1.k (tweak σ.1.t' (toU8 ad)) (cellOf body) ∧
      RelayOk P r.2.1 ((decOr σ.1 (toU8 ad) (cellOf body)).1, σ.2) ∧
      r.1.map blk = (match (decOr σ.1 (toU8 ad) (cellOf body)).2 with
        | .mine t _ => some t
        | .passed _ => none) ⦄ := by
  obtain ⟨⟨hu, hn, ht⟩, hb⟩ := hl
  unfold cgo.CgoRelayLayer.decrypt_outbound
  obtain ⟨g, hg⟩ := P.guard
  simp only [hg, bind_ok]
  step with first_block_spec body as ⟨arrived, harr⟩
  step with uiv_encrypt_spec P l.forward.uiv σ.1.k hu l.forward.tag ad body as ⟨u, body1, hu1, hc⟩
  step with first_block_spec body1 as ⟨a, ha⟩
  obtain ⟨c, hc1, hc2⟩ := P.ct_eq a l.forward.nonce
  simp only [hc1, hc2, bind_ok]
  rw [ht] at hc
  have henc : (encUiv σ.1.k (tweak σ.1.t' (toU8 ad)) (cellOf body)).1 = blk a := by
    rw [ha, hc]
  by_cases heq : a = l.forward.nonce
  · simp only [heq, decide_true, if_true]
    have hrec : (encUiv σ.1.k (tweak σ.1.t' (toU8 ad)) (cellOf body)).1 = σ.1.n := by
      rw [henc, heq, hn]
    step with uiv_update_spec P (encDir P) u σ.1.k hu1 l.forward.nonce as ⟨u1, a1, hu2, ha1⟩
    rw [hn] at hu2 ha1
    refine ⟨by rw [hc], ⟨?_, hb⟩, ?_⟩
    · simp only [decOr, hrec, if_true]
      exact ⟨hu2, ha1, hn⟩
    · simp only [decOr, hrec, if_true, Option.map_some, harr]
  · simp only [heq, decide_false, Bool.false_eq_true, if_false]
    have hrec : ¬ (encUiv σ.1.k (tweak σ.1.t' (toU8 ad)) (cellOf body)).1 = σ.1.n := by
      rw [henc, ← hn, blk_inj]; exact heq
    refine (WP.spec_ok _).mpr ⟨by rw [hc], ⟨?_, hb⟩, ?_⟩
    · simp only [decOr, hrec, if_false]
      exact ⟨hu1, hn, henc.symm⟩
    · simp only [decOr, hrec, if_false, Option.map_none]

theorem relay_encrypt_spec (P : Prims) (l : cgo.CgoRelayLayer) (σ : Hop × Hop)
    (hl : RelayOk P l σ) (ad : Std.U8) (body : Std.Array Std.U8 509#usize) :
    cgo.CgoRelayLayer.encrypt_inbound l ad body ⦃ r =>
      cellOf r.2 = (procOr σ.2 (toU8 ad) (cellOf body)).2 ∧
      RelayOk P r.1 (σ.1, (procOr σ.2 (toU8 ad) (cellOf body)).1) ⦄ := by
  obtain ⟨hf, ⟨hu, hn, ht⟩⟩ := hl
  unfold cgo.CgoRelayLayer.encrypt_inbound
  obtain ⟨g, hg⟩ := P.guard
  simp only [hg, bind_ok]
  step with uiv_encrypt_spec P l.backward.uiv σ.2.k hu l.backward.tag ad body as ⟨u, body1, hu1, hc⟩
  step with first_block_spec body1 as ⟨a, ha⟩
  rw [ht] at hc
  rw [procOr_eq]
  exact ⟨hc, hf, hu1, hn, by rw [ha, hc]⟩

theorem relay_originate_spec (P : Prims) (l : cgo.CgoRelayLayer) (σ : Hop × Hop)
    (hl : RelayOk P l σ) (ad : Std.U8) (body : Std.Array Std.U8 509#usize) :
    cgo.CgoRelayLayer.originate l ad body ⦃ r =>
      cellOf r.2.2 = (encOr σ.2 (toU8 ad) (cellOf body).2).2 ∧
      blk r.1 = (encOr σ.2 (toU8 ad) (cellOf body).2).2.1 ∧
      RelayOk P r.2.1 (σ.1, (encOr σ.2 (toU8 ad) (cellOf body).2).1) ⦄ := by
  have hl' := hl
  obtain ⟨hf, ⟨hu, hn, ht⟩⟩ := hl'
  unfold cgo.CgoRelayLayer.originate
  obtain ⟨g, hg⟩ := P.guard
  simp only [hg, bind_ok]
  step with set_first_block_spec body l.backward.nonce as ⟨body1, hb1⟩
  step with relay_encrypt_spec P l σ hl ad body1 as ⟨l1, body2, hc2, hl1⟩
  obtain ⟨hf1, ⟨hu1, hn1, ht1⟩⟩ := hl1
  step with first_block_spec body2 as ⟨a, ha⟩
  step with uiv_update_spec P (encDir P) l1.backward.uiv _ hu1 a as ⟨u, a1, hu2, ha1⟩
  rw [encOr_eq]
  rw [procOr_eq, hb1, hn] at hc2 hf1 hu1 hn1 ht1
  simp only at hc2 hf1 hu1 hn1 ht1
  rw [ha, hc2] at hu2 ha1
  exact ⟨hc2, by rw [← ht1], hf1, hu2, ha1, ht1⟩

end AnonRpcTor.Cgo
