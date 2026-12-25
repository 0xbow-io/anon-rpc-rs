/-
`ClientCrypt::encrypt` and `decrypt` (`src/crypt.rs`) over a client of mixed tor1 and CGO
layers, against `Spec.Tor1Mixed`'s `wrapM` and `peelM`, for any tor1 layer that meets
`Tor1Iface` and any CGO layer that meets `CgoIface`. `CgoIface`'s fields are the shapes of the
CGO layer theorems (`Proofs/Cgo*.lean`: `originate_held_spec`, `encrypt_outbound_held_spec`,
`decrypt_inbound_held_spec` over `CgoState`), taken here as a structure parameter.

- `MRel I J c hops`: the client holds `hops`: its tor1 vector is the tor1 hops in order, its CGO
  vector the CGO hops in order, and `cgo_hops` has bit `i` set exactly when hop `i` is a CGO hop.
- `encrypt_loop3_spec` (and `encrypt_loop1_eq`): the loop from `inner` down to 0 with CGO hops,
  whose two indices count the CGO and tor1 hops below `inner`, is `midDown`.
-/
import AnonRpcTor.Proofs.Tor1Stack
import AnonRpcTor.Spec.Tor1Mixed

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.Tor1Stack

open AnonRpcTor.Spec AnonRpcTor.Spec.Tor1 AnonRpcTor.Proofs

/-- What the stack needs of one CGO layer, over a spec state `S`. -/
structure CgoIface (S : Type) where
  R : cgo.CgoLayer → S → Prop
  ops : CgoOps S
  orig : ∀ l s (ad : Std.U8) (body : Std.Array Std.U8 509#usize), R l s →
    cgo.CgoLayer.originate_held l ad body ⦃ r =>
      nats r.1.val = (ops.orig s ad.val (nats body.val)).1 ∧
      nats r.2.2.val = (ops.orig s ad.val (nats body.val)).2.1 ∧
      R r.2.1 (ops.orig s ad.val (nats body.val)).2.2 ⦄
  mid : ∀ l s (ad : Std.U8) (body : Std.Array Std.U8 509#usize), R l s →
    cgo.CgoLayer.encrypt_outbound_held l ad body ⦃ r =>
      nats r.2.val = (ops.mid s ad.val (nats body.val)).1 ∧
      R r.1 (ops.mid s ad.val (nats body.val)).2 ⦄
  dec : ∀ l s (ad : Std.U8) (body : Std.Array Std.U8 509#usize), R l s →
    cgo.CgoLayer.decrypt_inbound_held l ad body ⦃ r =>
      nats r.2.2.val = (ops.dec s ad.val (nats body.val)).2.1 ∧
      r.1.map (fun t => nats t.val) = (ops.dec s ad.val (nats body.val)).1 ∧
      R r.2.1 (ops.dec s ad.val (nats body.val)).2.2 ⦄

variable {S : Type}

theorem encrypt_loop3_unfold (v : alloc.vec.Vec crypt.Tor1Layer) (v1 : alloc.vec.Vec cgo.CgoLayer)
    (ad : Std.U8) (body : Std.Array Std.U8 509#usize) (cgo_hops : Std.U8)
    (inner cgo_index tor1_index : Std.Usize) :
    crypt.ClientCrypt.encrypt_loop3 v v1 ad body cgo_hops inner cgo_index tor1_index = (do
      let r ← crypt.ClientCrypt.encrypt_loop3.body ad cgo_hops v v1 body inner cgo_index tor1_index
      match r with
      | ControlFlow.cont (a, b, c, d, e, f) => crypt.ClientCrypt.encrypt_loop3 a b ad c cgo_hops d e f
      | ControlFlow.done y => ok y) := by
  unfold crypt.ClientCrypt.encrypt_loop3
  rw [loop]
  simp only []
  congr 1
  funext r
  cases r with
  | cont x => obtain ⟨a, b, c, d, e, f⟩ := x; rfl
  | done => rfl

/-- The loop of `encrypt` after the virtual hop is the same loop. -/
theorem encrypt_loop1_eq : crypt.ClientCrypt.encrypt_loop1 = crypt.ClientCrypt.encrypt_loop3 := by
  funext v v1 ad b c i ci ti
  unfold crypt.ClientCrypt.encrypt_loop1 crypt.ClientCrypt.encrypt_loop3
    crypt.ClientCrypt.encrypt_loop1.body crypt.ClientCrypt.encrypt_loop3.body
  rfl

theorem u8_and_one_eq_one (i : Std.U8) : (i &&& 1#u8) = 1#u8 ↔ i.val % 2 = 1 := by
  have hz : (i &&& 1#u8).val = i.val % 2 := by
    simp [Nat.and_one_is_mod]
  constructor
  · intro h; rw [← hz, h]; rfl
  · intro h; apply UScalar.eq_of_val_eq; rw [hz, h]; rfl

/-- Bit `n` of a `u8`, as the code reads it. -/
theorem u8_bit (x : Std.U8) (n : Std.Usize) (hn : n.val < 8) :
    ∃ i : Std.U8, x >>> n = ok i ∧ ((i &&& 1#u8) = 1#u8 ↔ x.val.testBit n.val = true) := by
  obtain ⟨i, hi, hv, -⟩ := exists_ok_of_spec' (U8.ShiftRight_spec x n (by simpa using hn))
  refine ⟨i, hi, ?_⟩
  rw [u8_and_one_eq_one, hv, Nat.testBit, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (x.val >>> n.val) with h | h <;> simp [h]

/-- A client holds a mixed stack: its tor1 vector the tor1 hops in order, its CGO vector the CGO
hops in order. -/
def VRel (I : Tor1Iface) (J : CgoIface S) (v : alloc.vec.Vec crypt.Tor1Layer)
    (v1 : alloc.vec.Vec cgo.CgoLayer) (hops : List (MLayer S)) : Prop :=
  Rel I.R v.val (tor1s hops) ∧ Rel J.R v1.val (cgos hops)

/-- The loop of `encrypt` with CGO hops, from `inner` down to 0: `midDown`. -/
theorem encrypt_loop3_spec (I : Tor1Iface) (J : CgoIface S) (ad cgo_hops : Std.U8) (n : Nat) :
    ∀ (v : alloc.vec.Vec crypt.Tor1Layer) (v1 : alloc.vec.Vec cgo.CgoLayer)
      (body : Std.Array Std.U8 509#usize) (inner ci ti : Std.Usize) (hops : List (MLayer S)),
      inner.val = n → n ≤ hops.length → hops.length ≤ 8 → cgo_hops.val = maskOf hops →
      VRel I J v v1 hops → ci.val = (cgos (hops.take n)).length →
      ti.val = (tor1s (hops.take n)).length →
    ∃ v' v1' body', crypt.ClientCrypt.encrypt_loop3 v v1 ad body cgo_hops inner ci ti =
        ok (v', v1', body') ∧
      nats body'.val = (midDown J.ops ad.val hops n (nats body.val)).1 ∧
      VRel I J v' v1' (midDown J.ops ad.val hops n (nats body.val)).2 := by
  induction n with
  | zero =>
    intro v v1 body inner ci ti hops hi _ _ _ hR _ _
    refine ⟨v, v1, body, ?_, by simp [midDown], by simpa [midDown] using hR⟩
    rw [encrypt_loop3_unfold]
    unfold crypt.ClientCrypt.encrypt_loop3.body
    have : ¬ (inner > 0#usize) := by scalar_tac
    simp [this]
  | succ n ih =>
    intro v v1 body inner ci ti hops hi hn h8 hm hR hci hti
    have hlt : n < hops.length := by omega
    have hpos : inner > 0#usize := by scalar_tac
    obtain ⟨i1, hi1, hi1v⟩ := usize_sub_one inner n hi
    obtain ⟨b, hb, hbit⟩ := u8_bit cgo_hops i1 (by omega)
    rw [hi1v, hm, maskOf_testBit, List.getElem?_eq_getElem hlt] at hbit
    simp only [Option.map_some, Option.getD_some] at hbit
    have htk := List.take_succ_eq_append_getElem hlt
    cases hh : hops[n] with
    | cgo s =>
      have hb1 : (b &&& 1#u8) = 1#u8 := hbit.mpr (by rw [hh]; rfl)
      have hj : hops[n]? = some (.cgo s) := by rw [List.getElem?_eq_getElem hlt, hh]
      have hcl : ci.val = (cgos (hops.take n)).length + 1 := by
        rw [hci, htk, cgos_append, hh]; simp [cgos]
      obtain ⟨ci1, hci1, hci1v⟩ := usize_sub_one ci _ hcl
      have hg := cgos_getElem hj
      have hml : (cgos (hops.take n)).length < (cgos hops).length := by
        rcases List.getElem?_eq_some_iff.mp hg with ⟨h1, _⟩; exact h1
      have hmv : (cgos (hops.take n)).length < v1.val.length := by rw [hR.2.1]; exact hml
      have hs : (cgos hops)[(cgos (hops.take n)).length] = s := by
        rw [List.getElem?_eq_some_iff] at hg; exact hg.2
      obtain ⟨⟨l', b1⟩, hmid, h1, h2⟩ := exists_ok_of_spec'
        (J.mid v1.val[(cgos (hops.take n)).length] s ad body
          (by have := hR.2.2 _ hmv hml; rwa [hs] at this))
      have e2 : (v1.slice.val)[ci1.val]? = some v1.val[(cgos (hops.take n)).length] := by
        rw [hci1v]; simp [alloc.vec.Vec.val] at hmv ⊢
      have hbody : crypt.ClientCrypt.encrypt_loop3.body ad cgo_hops v v1 body inner ci ti =
          ok (.cont (v, alloc.vec.Vec.mk (v1.slice.set_opt ci1 (some l')), b1, i1, ci1, ti)) := by
        unfold crypt.ClientCrypt.encrypt_loop3.body
        simp [hpos, hi1, hb, lift, hb1, hci1, alloc.vec.Vec.deref_mut, core.slice.Slice.get_mut, e2,
          hmid]
      let hops' := hops.set n (.cgo (J.ops.mid s ad.val (nats body.val)).2)
      have hR' : VRel I J v (alloc.vec.Vec.mk (v1.slice.set_opt ci1 (some l'))) hops' := by
        refine ⟨by rw [tor1s_set_cgo hj]; exact hR.1, ?_⟩
        rw [cgos_set_cgo hj]
        simpa [hci1v] using hR.2.set _ h2
      have htk' : hops'.take n = hops.take n := List.take_set_of_le (le_refl n)
      obtain ⟨v', v1', body', hl, hb', hR''⟩ := ih v _ b1 i1 ci1 ti hops' hi1v (by simp [hops']; omega)
        (by simpa [hops'] using h8)
        (by rw [hm, maskOf_set]; intro x hx; rw [hj] at hx; cases hx; rfl) hR'
        (by rw [htk', hci1v]) (by rw [htk', hti, htk, tor1s_append, hh]; simp [tor1s])
      have hmd : midDown J.ops ad.val hops (n + 1) (nats body.val) =
          midDown J.ops ad.val hops' n (J.ops.mid s ad.val (nats body.val)).1 := by
        rw [midDown, hj]; rfl
      refine ⟨v', v1', body', ?_, ?_, ?_⟩
      · rw [encrypt_loop3_unfold, hbody, bind_ok]; exact hl
      · rw [hmd, hb', h1]
      · rw [hmd, ← h1]; exact hR''
    | tor1 L =>
      have hb1 : ¬ (b &&& 1#u8) = 1#u8 := fun h => by
        have := hbit.mp h; rw [hh] at this; exact Bool.false_ne_true this
      have hj : hops[n]? = some (.tor1 L) := by rw [List.getElem?_eq_getElem hlt, hh]
      have htl : ti.val = (tor1s (hops.take n)).length + 1 := by
        rw [hti, htk, tor1s_append, hh]; simp [tor1s]
      obtain ⟨ti1, hti1, hti1v⟩ := usize_sub_one ti _ htl
      have hg := tor1s_getElem hj
      have hml : (tor1s (hops.take n)).length < (tor1s hops).length := by
        rcases List.getElem?_eq_some_iff.mp hg with ⟨h1, _⟩; exact h1
      have hmv : (tor1s (hops.take n)).length < v.val.length := by rw [hR.1.1]; exact hml
      have hs : (tor1s hops)[(tor1s (hops.take n)).length] = L := by
        rw [List.getElem?_eq_some_iff] at hg; exact hg.2
      obtain ⟨⟨c, s2⟩, hap, h1, h2⟩ := exists_ok_of_spec'
        (I.fwd v.val[(tor1s (hops.take n)).length] L body.to_slice
          (by have := hR.1.2 _ hmv hml; rwa [hs] at this) (by simp [Array.to_slice]))
      have e2 : (v.slice.val)[ti1.val]? = some v.val[(tor1s (hops.take n)).length] := by
        rw [hti1v]; simp [alloc.vec.Vec.val] at hmv ⊢
      let l' := { v.val[(tor1s (hops.take n)).length] with
        forward := { v.val[(tor1s (hops.take n)).length].forward with cipher := c } }
      have hbody : crypt.ClientCrypt.encrypt_loop3.body ad cgo_hops v v1 body inner ci ti =
          ok (.cont (alloc.vec.Vec.mk (v.slice.set_opt ti1 (some l')), v1,
            Array.from_slice body s2, i1, ci, ti1)) := by
        unfold crypt.ClientCrypt.encrypt_loop3.body
        simp [hpos, hi1, hb, lift, hb1, hti1, alloc.vec.Vec.deref_mut, core.slice.Slice.get_mut,
          e2, Array.to_slice_mut, hap, l']
      let L' : Layer := { L with forward := L.forward.adv cellLen }
      let hops' := hops.set n (.tor1 L')
      have hR' : VRel I J (alloc.vec.Vec.mk (v.slice.set_opt ti1 (some l'))) v1 hops' := by
        refine ⟨?_, by rw [cgos_set_tor1 hj]; exact hR.2⟩
        rw [tor1s_set_tor1 hj]
        simpa [hti1v] using hR.1.set _ h2
      have htk' : hops'.take n = hops.take n := List.take_set_of_le (le_refl n)
      have hbn : nats (Array.from_slice body s2).val = (L.forward.stream.apply (nats body.val)).1 := by
        rw [from_slice_nats _ _ (by rw [h1]; simp)]
        simpa [Array.to_slice] using h1
      obtain ⟨v', v1', body', hl, hb', hR''⟩ := ih _ v1 (Array.from_slice body s2) i1 ci ti1 hops'
        hi1v (by simp [hops']; omega) (by simpa [hops'] using h8)
        (by rw [hm, maskOf_set]; intro x hx; rw [hj] at hx; cases hx; rfl) hR'
        (by rw [htk', hci, htk, cgos_append, hh]; simp [cgos]) (by rw [htk', hti1v])
      have hmd : midDown J.ops ad.val hops (n + 1) (nats body.val) =
          midDown J.ops ad.val hops' n (L.forward.stream.apply (nats body.val)).1 := by
        rw [midDown, hj]
        simp only [MLayer.midStep, hops', L', Hop.adv, stream_apply_snd, nats_body_length]
      refine ⟨v', v1', body', ?_, ?_, ?_⟩
      · rw [encrypt_loop3_unfold, hbody, bind_ok]; exact hl
      · rw [hmd, hb', hbn]
      · rw [hmd, ← hbn]; exact hR''

/-- The spec's view of a tag the code returns. -/
def tagOf : crypt.SendmeTag → MTag
  | .Digest d => .digest (nats d.val)
  | .Cgo a => .cgo (nats a.val)

/-- Where hop `j` sits in the code's two vectors. -/
def indexOf (hops : List (MLayer S)) (j : Nat) (h : MLayer S) : Nat :=
  if h.isCgo then (cgos (hops.take j)).length else (tor1s (hops.take j)).length

theorem take_lengths (hops : List (MLayer S)) (j : Nat) :
    (tor1s (hops.take j)).length + (cgos (hops.take j)).length = min j hops.length := by
  induction hops generalizing j with
  | nil => simp [tor1s, cgos]
  | cons h t ih =>
    cases j with
    | zero => simp [tor1s, cgos]
    | succ j =>
      have := ih j
      cases h <;> simp [tor1s, cgos] <;> omega

theorem cgos_take_of_mask (hops : List (MLayer S)) (h : maskOf hops = 0) (j : Nat) :
    cgos (hops.take j) = [] := by
  induction hops generalizing j with
  | nil => simp [cgos]
  | cons x t ih =>
    cases x with
    | cgo s => simp [maskOf, MLayer.isCgo] at h
    | tor1 L =>
      have h' : maskOf t = 0 := by simp [maskOf, MLayer.isCgo] at h; omega
      cases j with
      | zero => simp [cgos]
      | succ j => simp [cgos, ih h' j]

theorem decStep_tor1_eq (ops : CgoOps S) (ad : Nat) (L : Layer) (body : Std.Array Std.U8 509#usize) :
    (MLayer.tor1 L).decStep ops ad (nats body.val) =
      ((recognize L.backward.running (L.backward.stream.apply (nats body.val)).1).1.map .digest,
        (L.backward.stream.apply (nats body.val)).1,
        .tor1 { L with backward := { Hop.adv cellLen L.backward with
          running := (recognize L.backward.running (L.backward.stream.apply (nats body.val)).1).2 } }) := by
  simp [MLayer.decStep, Hop.adv, stream_apply_snd]

/-- One step of `decrypt`'s loop at hop `j`: the hop's inbound step, `decStep`. -/
theorem unwrap_at_spec (I : Tor1Iface) (J : CgoIface S) (self : crypt.ClientCrypt) (ad : Std.U8)
    (body : Std.Array Std.U8 509#usize) (hops : List (MLayer S)) (j : Nat) (h : MLayer S)
    (hR : VRel I J self.tor1 self.cgo hops) (hj : hops[j]? = some h) (index : Std.Usize)
    (hi : index.val = indexOf hops j h) :
    ∃ o self' body', crypt.ClientCrypt.unwrap_at self h.isCgo index ad body = ok (o, self', body') ∧
      nats body'.val = (h.decStep J.ops ad.val (nats body.val)).2.1 ∧
      o.map tagOf = (h.decStep J.ops ad.val (nats body.val)).1 ∧
      self'.cgo_hops = self.cgo_hops ∧ self'.virtual_hop = self.virtual_hop ∧
      VRel I J self'.tor1 self'.cgo (hops.set j (h.decStep J.ops ad.val (nats body.val)).2.2) := by
  cases h with
  | cgo s =>
    simp only [indexOf, MLayer.isCgo, ↓reduceIte] at hi
    have hg := cgos_getElem hj
    have hml : (cgos (hops.take j)).length < (cgos hops).length := by
      rcases List.getElem?_eq_some_iff.mp hg with ⟨h1, _⟩; exact h1
    have hmv : (cgos (hops.take j)).length < self.cgo.val.length := by rw [hR.2.1]; exact hml
    have hs : (cgos hops)[(cgos (hops.take j)).length] = s := by
      rw [List.getElem?_eq_some_iff] at hg; exact hg.2
    obtain ⟨⟨o, l', b1⟩, hdec, h1, h2, h3⟩ := exists_ok_of_spec'
      (J.dec self.cgo.val[(cgos (hops.take j)).length] s ad body
        (by have := hR.2.2 _ hmv hml; rwa [hs] at this))
    have e2 : (self.cgo.slice.val)[index.val]? = some self.cgo.val[(cgos (hops.take j)).length] := by
      rw [hi]; simp [alloc.vec.Vec.val] at hmv ⊢
    refine ⟨o.map .Cgo, { self with cgo := alloc.vec.Vec.mk (self.cgo.slice.set_opt index (some l')) },
      b1, ?_, h1, ?_, rfl, rfl, ?_⟩
    · unfold crypt.ClientCrypt.unwrap_at
      cases o <;> simp [MLayer.isCgo, lift, alloc.vec.Vec.deref_mut, core.slice.Slice.get_mut, e2, hdec]
    · rw [Option.map_map]
      simp only [MLayer.decStep, ← h2, Option.map_map]
      rfl
    · simp only [MLayer.decStep]
      refine ⟨by rw [tor1s_set_cgo hj]; exact hR.1, ?_⟩
      rw [cgos_set_cgo hj]
      simpa [hi] using hR.2.set _ h3
  | tor1 L =>
    simp only [indexOf, MLayer.isCgo, Bool.false_eq_true, ↓reduceIte] at hi
    have hg := tor1s_getElem hj
    have hml : (tor1s (hops.take j)).length < (tor1s hops).length := by
      rcases List.getElem?_eq_some_iff.mp hg with ⟨h1, _⟩; exact h1
    have hmv : (tor1s (hops.take j)).length < self.tor1.val.length := by rw [hR.1.1]; exact hml
    have hs : (tor1s hops)[(tor1s (hops.take j)).length] = L := by
      rw [List.getElem?_eq_some_iff] at hg; exact hg.2
    obtain ⟨⟨o, l', b1⟩, hun, h1, h2, h3⟩ := exists_ok_of_spec'
      (I.unwrap self.tor1.val[(tor1s (hops.take j)).length] L body
        (by have := hR.1.2 _ hmv hml; rwa [hs] at this))
    have e2 : (self.tor1.slice.val)[index.val]? = some self.tor1.val[(tor1s (hops.take j)).length] := by
      rw [hi]; simp [alloc.vec.Vec.val] at hmv ⊢
    refine ⟨o.map .Digest, { self with tor1 := alloc.vec.Vec.mk (self.tor1.slice.set_opt index (some l')) },
      b1, ?_, ?_, ?_, rfl, rfl, ?_⟩
    · unfold crypt.ClientCrypt.unwrap_at
      cases o <;> simp [MLayer.isCgo, lift, alloc.vec.Vec.deref_mut, core.slice.Slice.get_mut, e2, hun]
    · rw [decStep_tor1_eq]; exact h1
    · rw [decStep_tor1_eq]
      simp only [← h2, Option.map_map]
      rfl
    · rw [decStep_tor1_eq]
      refine ⟨?_, by rw [cgos_set_tor1 hj]; exact hR.2⟩
      rw [tor1s_set_tor1 hj]
      simpa [hi] using hR.1.set _ h3

theorem is_cgo_eq (c : crypt.ClientCrypt) (hop : Std.Usize) (h : hop.val < 8) :
    crypt.ClientCrypt.is_cgo c hop = ok (c.cgo_hops.val.testBit hop.val) := by
  unfold crypt.ClientCrypt.is_cgo
  have hl : hop < crypt.HOPS_MAX := by simp [crypt.HOPS_MAX]; scalar_tac
  obtain ⟨b, hb, hbit⟩ := u8_bit c.cgo_hops hop h
  simp only [hl, ↓reduceIte, hb, bind_ok, lift]
  congr 1
  exact Bool.eq_iff_iff.mpr (by simpa using hbit)

theorem usize_succ_pred (x : Std.Usize) (h : x.val < 8) :
    ∃ y : Std.Usize, x + 1#usize = ok y ∧ y.val = x.val + 1 ∧ y - 1#usize = ok x := by
  obtain ⟨y, hy, hv⟩ := usize_add_one x h
  obtain ⟨z, hz, hzv⟩ := usize_sub_one y x.val hv
  have : z = x := UScalar.eq_of_val_eq hzv
  exact ⟨y, hy, hv, this ▸ hz⟩

theorem hop_isCgo (hops : List (MLayer S)) (j : Nat) (h : MLayer S) (hj : hops[j]? = some h) :
    (maskOf hops).testBit j = h.isCgo := by
  rw [maskOf_testBit, hj]; rfl

/-- The first part of the loop body of `decrypt` at hop `hop`: which vector and index it
decrypts with, and the counts it carries on. -/
theorem decrypt_body_eq (I : Tor1Iface) (J : CgoIface S) (ad : Std.U8) (self : crypt.ClientCrypt)
    (body : Std.Array Std.U8 509#usize) (relay_hops ci ti hop : Std.Usize) (hops : List (MLayer S))
    (h : MLayer S) (hj : hops[hop.val]? = some h) (hm : self.cgo_hops.val = maskOf hops)
    (hr : relay_hops.val = hops.length) (h8 : hops.length ≤ 8)
    (hinv : self.cgo_hops ≠ 0#u8 →
      ci.val = (cgos (hops.take hop.val)).length ∧ ti.val = (tor1s (hops.take hop.val)).length) :
    ∃ ci' ti' idx : Std.Usize, idx.val = indexOf hops hop.val h ∧
      (self.cgo_hops ≠ 0#u8 → ci'.val = (cgos (hops.take (hop.val + 1))).length ∧
        ti'.val = (tor1s (hops.take (hop.val + 1))).length) ∧
      crypt.ClientCrypt.decrypt_loop.body ad relay_hops self body ci ti hop none = (do
        let (tag1, self1, body1) ← crypt.ClientCrypt.unwrap_at self h.isCgo idx ad body
        if tag1.isSome then ok (ControlFlow.done (self1, body1, hop, tag1))
        else do
          let hop1 ← hop + 1#usize
          ok (ControlFlow.cont (self1, body1, ci', ti', hop1, tag1))) := by
  have hlt : hop.val < hops.length := by
    rcases List.getElem?_eq_some_iff.mp hj with ⟨h1, _⟩; exact h1
  have hpos : hop < relay_hops := by scalar_tac
  have hbit := hop_isCgo hops hop.val h hj
  have htk := List.take_succ_eq_append_getElem hlt
  have hhj : hops[hop.val] = h := by rw [List.getElem?_eq_some_iff] at hj; exact hj.2
  by_cases hc0 : self.cgo_hops = 0#u8
  · have hm0 : maskOf hops = 0 := by rw [← hm, hc0]; rfl
    have hcg : h.isCgo = false := by rw [← hbit, hm0]; simp
    refine ⟨ci, ti, hop, ?_, fun h' => absurd hc0 h', ?_⟩
    · have := take_lengths hops hop.val
      rw [cgos_take_of_mask hops hm0, List.length_nil, Nat.add_zero] at this
      simp only [indexOf, hcg, Bool.false_eq_true, ↓reduceIte, this]
      omega
    · unfold crypt.ClientCrypt.decrypt_loop.body
      simp [hpos, hc0, hcg, core.option.Option.is_some]
      rfl
  · obtain ⟨hci, hti⟩ := hinv hc0
    have his := is_cgo_eq self hop (by omega)
    rw [hm, hbit] at his
    cases hb : h.isCgo with
    | true =>
      obtain ⟨ci2, hc2, hc2v, hc2s⟩ := usize_succ_pred ci (by
        have := take_lengths hops hop.val; omega)
      refine ⟨ci2, ti, ci, by simp [indexOf, hb, hci], fun _ => ⟨?_, ?_⟩, ?_⟩
      · rw [hc2v, hci, htk, cgos_append, hhj]; cases h <;> simp_all [cgos, MLayer.isCgo]
      · rw [hti, htk, tor1s_append, hhj]; cases h <;> simp_all [tor1s, MLayer.isCgo]
      · unfold crypt.ClientCrypt.decrypt_loop.body
        simp [hpos, hc0, his, hb, hc2, hc2s, core.option.Option.is_some]
        rfl
    | false =>
      obtain ⟨ti2, ht2, ht2v, ht2s⟩ := usize_succ_pred ti (by
        have := take_lengths hops hop.val; omega)
      refine ⟨ci, ti2, ti, by simp [indexOf, hb, hti], fun _ => ⟨?_, ?_⟩, ?_⟩
      · rw [hci, htk, cgos_append, hhj]; cases h <;> simp_all [cgos, MLayer.isCgo]
      · rw [ht2v, hti, htk, tor1s_append, hhj]; cases h <;> simp_all [tor1s, MLayer.isCgo]
      · unfold crypt.ClientCrypt.decrypt_loop.body
        simp [hpos, hc0, his, hb, ht2, ht2s, core.option.Option.is_some]
        rfl

theorem cgos_single (x : MLayer S) : (cgos [x]).length = if x.isCgo then 1 else 0 := by
  cases x <;> rfl

theorem tor1s_single (x : MLayer S) : (tor1s [x]).length = if x.isCgo then 0 else 1 := by
  cases x <;> rfl

/-- The loop of `decrypt` over a mixed stack, from hop `hop` on: `peelM` of the hops from `hop`
on, the hop it finds counted from `hop`. -/
theorem decrypt_loopM_spec (I : Tor1Iface) (J : CgoIface S) (ad : Std.U8) (k : Nat) :
    ∀ (self : crypt.ClientCrypt) (body : Std.Array Std.U8 509#usize)
      (relay_hops ci ti hop : Std.Usize) (hops : List (MLayer S)),
      VRel I J self.tor1 self.cgo hops → self.cgo_hops.val = maskOf hops →
      relay_hops.val = hops.length → hops.length ≤ 8 → hop.val + k = hops.length →
      (self.cgo_hops ≠ 0#u8 →
        ci.val = (cgos (hops.take hop.val)).length ∧ ti.val = (tor1s (hops.take hop.val)).length) →
    ∃ self' body' hop' tag',
      crypt.ClientCrypt.decrypt_loop self ad body relay_hops ci ti hop none =
        ok (self', body', hop', tag') ∧
      nats body'.val = (peelM J.ops ad.val (hops.drop hop.val) (nats body.val)).2.1 ∧
      (match (peelM J.ops ad.val (hops.drop hop.val) (nats body.val)).1 with
        | none => hop'.val = hops.length ∧ tag' = none
        | some (i, t) => hop'.val = hop.val + i ∧ tag'.map tagOf = some t) ∧
      self'.cgo_hops = self.cgo_hops ∧ self'.virtual_hop = self.virtual_hop ∧
      VRel I J self'.tor1 self'.cgo
        (hops.take hop.val ++ (peelM J.ops ad.val (hops.drop hop.val) (nats body.val)).2.2) := by
  induction k with
  | zero =>
    intro self body relay_hops ci ti hop hops hR hm hr h8 hk _
    have he : hop.val = hops.length := by omega
    refine ⟨self, body, hop, none, ?_, ?_, ?_, rfl, rfl, ?_⟩
    · rw [decrypt_loop_unfold]
      unfold crypt.ClientCrypt.decrypt_loop.body
      have : ¬ (hop < relay_hops) := by scalar_tac
      simp [this]
    · simp [he, peelM]
    · simp [he, peelM]
    · simpa [he, peelM] using hR
  | succ k ih =>
    intro self body relay_hops ci ti hop hops hR hm hr h8 hk hinv
    have hlt : hop.val < hops.length := by omega
    have hj : hops[hop.val]? = some hops[hop.val] := List.getElem?_eq_getElem hlt
    set h := hops[hop.val] with hh
    obtain ⟨ci', ti', idx, hidx, hinv', hbody⟩ :=
      decrypt_body_eq I J ad self body relay_hops ci ti hop hops h hj hm hr h8 hinv
    obtain ⟨o, self1, b1, hun, h1, h2, hc1, hv1, hR1⟩ :=
      unwrap_at_spec I J self ad body hops hop.val h hR hj idx hidx
    set d := h.decStep J.ops ad.val (nats body.val) with hd
    have hdrop : hops.drop hop.val = h :: hops.drop (hop.val + 1) := by
      rw [List.drop_eq_getElem_cons hlt]
    have hset : hops.set hop.val d.2.2 = hops.take hop.val ++ d.2.2 :: hops.drop (hop.val + 1) := by
      rw [List.set_eq_take_append_cons_drop]; simp [hlt]
    cases hdo : d.1 with
    | some t =>
      obtain ⟨g, rfl, hg⟩ : ∃ g, o = some g ∧ tagOf g = t := by
        cases o with
        | none => rw [hdo] at h2; cases h2
        | some g => rw [hdo] at h2; exact ⟨g, rfl, Option.some.inj h2⟩
      have hpeel : peelM J.ops ad.val (hops.drop hop.val) (nats body.val) =
          (some (0, t), d.2.1, d.2.2 :: hops.drop (hop.val + 1)) := by
        rw [hdrop, peelM_cons, ← hd, hdo]
      refine ⟨self1, b1, hop, some g, ?_, ?_, ?_, hc1, hv1, ?_⟩
      · rw [decrypt_loop_unfold, hbody, hun]; simp
      · rw [hpeel, h1]
      · rw [hpeel]; simp [hg]
      · rw [hpeel, ← hset]; exact hR1
    | none =>
      have ho : o = none := by
        cases o with
        | none => rfl
        | some g => rw [hdo] at h2; cases h2
      subst ho
      obtain ⟨hop1, hh1, hh1v⟩ := usize_add_one hop (by omega)
      let hops' := hops.set hop.val d.2.2
      have hlen' : hops'.length = hops.length := by simp [hops']
      have hm' : self1.cgo_hops.val = maskOf hops' := by
        rw [hc1, hm, maskOf_set]
        intro x hx; rw [hj] at hx; cases hx; rw [hd, decStep_isCgo]
      have htk' : hops'.take (hop.val + 1) = hops.take hop.val ++ [d.2.2] := by
        rw [List.take_succ_eq_append_getElem (by rw [hlen']; exact hlt)]
        simp [hops', List.take_set_of_le]
      have hinv1 : self1.cgo_hops ≠ 0#u8 →
          ci'.val = (cgos (hops'.take hop1.val)).length ∧
          ti'.val = (tor1s (hops'.take hop1.val)).length := by
        intro hne
        rw [hc1] at hne
        obtain ⟨a, b⟩ := hinv' hne
        rw [hh1v, htk']
        rw [List.take_succ_eq_append_getElem hlt] at a b
        simp only [cgos_append, tor1s_append, List.length_append] at a b ⊢
        have e1 : (cgos [d.2.2]).length = (cgos [h]).length := by
          rw [cgos_single, cgos_single, hd, decStep_isCgo]
        have e2 : (tor1s [d.2.2]).length = (tor1s [h]).length := by
          rw [tor1s_single, tor1s_single, hd, decStep_isCgo]
        rw [← hh] at a b
        exact ⟨by rw [a, e1], by rw [b, e2]⟩
      obtain ⟨s', b', h', g', hl, hb', hmt, hcs, hvs, hR'⟩ :=
        ih self1 b1 relay_hops ci' ti' hop1 hops' hR1 hm' (by rw [hlen']; exact hr)
          (by rw [hlen']; exact h8) (by rw [hlen', hh1v]; omega) hinv1
      have hdrop1 : hops'.drop hop1.val = hops.drop (hop.val + 1) := by
        rw [hh1v]; simp only [hops']; rw [List.drop_set_of_lt]; omega
      have hpeel : peelM J.ops ad.val (hops.drop hop.val) (nats body.val) =
          ((peelM J.ops ad.val (hops.drop (hop.val + 1)) d.2.1).1.map (fun p => (p.1 + 1, p.2)),
            (peelM J.ops ad.val (hops.drop (hop.val + 1)) d.2.1).2.1,
            d.2.2 :: (peelM J.ops ad.val (hops.drop (hop.val + 1)) d.2.1).2.2) := by
        rw [hdrop, peelM_cons, ← hd, hdo]
      rw [hdrop1] at hb' hmt hR'
      rw [← h1] at hpeel
      refine ⟨s', b', h', g', ?_, ?_, ?_, by rw [hcs, hc1], by rw [hvs, hv1], ?_⟩
      · rw [decrypt_loop_unfold, hbody, hun]; simp [hh1]; exact hl
      · rw [hpeel, hb']
      · rw [hpeel]
        revert hmt
        cases (peelM J.ops ad.val (hops.drop (hop.val + 1)) (nats b1.val)).1 with
        | none => simp [hlen']
        | some p =>
          obtain ⟨i, t⟩ := p
          simp only [Option.map_some]
          rintro ⟨hi, hd'⟩
          exact ⟨by rw [hi, hh1v]; omega, hd'⟩
      · rw [hpeel]
        have : hops'.take hop1.val ++ (peelM J.ops ad.val (hops.drop (hop.val + 1)) (nats b1.val)).2.2 =
            hops.take hop.val ++ d.2.2 :: (peelM J.ops ad.val (hops.drop (hop.val + 1)) (nats b1.val)).2.2 := by
          rw [hh1v, htk']; simp
        rw [← this]; exact hR'

/-! ## Counting the CGO hops below a hop -/

/-- The set bits among the low `w` bits of `m`: what `u32::count_ones` returns for `w = 32`. -/
def ones : Nat → Nat → Nat
  | _, 0 => 0
  | m, w + 1 => m % 2 + ones (m / 2) w

theorem ones_zero (w : Nat) : ones 0 w = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [ones, ih]

theorem ones_countP (w m : Nat) : ones m w = (List.range w).countP fun i => m.testBit i := by
  induction w generalizing m with
  | zero => rfl
  | succ w ih =>
    rw [ones, ih, List.range_succ_eq_map, List.countP_cons, List.countP_map]
    have e : ((fun i => m.testBit i) ∘ Nat.succ) = fun i => (m / 2).testBit i := by
      funext i; simp [Function.comp, Nat.testBit_succ]
    rw [e, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h] <;> omega

/-- `u32::count_ones` (`External/Relay.lean`) counts the set bits among the 32 of its argument. -/
theorem count_ones_spec (x : Std.U32) :
    ∃ y : Std.U32, core.num.U32.count_ones x = ok y ∧ y.val = ones x.val 32 := by
  refine ⟨_, rfl, ?_⟩
  have hl : ((List.range 32).countP fun i => x.val.testBit i) ≤ 32 :=
    (List.countP_le_length).trans (by simp)
  rw [ones_countP]
  show (BitVec.ofNat 32 _).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem ones_mod (m j w : Nat) (h : j ≤ w) : ones (m % 2 ^ j) w = ones m j := by
  induction j generalizing m w with
  | zero => rw [Nat.pow_zero, Nat.mod_one, ones_zero]; rfl
  | succ j ih =>
    obtain ⟨w, rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
    simp only [ones]
    have h1 : m % 2 ^ (j + 1) % 2 = m % 2 := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_mod]
    have h2 : m % 2 ^ (j + 1) / 2 = m / 2 % 2 ^ j := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]
    rw [h1, h2, ih _ _ (by omega)]

theorem cgos_take_ones (hops : List (MLayer S)) (j : Nat) :
    (cgos (hops.take j)).length = ones (maskOf hops) j := by
  induction hops generalizing j with
  | nil => simp [cgos, maskOf, ones_zero]
  | cons h t ih =>
    cases j with
    | zero => simp [cgos, ones]
    | succ j =>
      have e1 : maskOf (h :: t) % 2 = if h.isCgo then 1 else 0 := by
        simp only [maskOf]; split <;> omega
      have e2 : maskOf (h :: t) / 2 = maskOf t := by
        simp only [maskOf]; split <;> omega
      rw [ones, e1, e2, ← ih j]
      cases h <;> simp [cgos, MLayer.isCgo] <;> omega

/-- `cgo_below`: the number of CGO hops below `hop`, given `u32::count_ones`. -/
theorem cgo_below_eq (c : crypt.ClientCrypt) (hop : Std.Usize) (hops : List (MLayer S))
    (hm : c.cgo_hops.val = maskOf hops) (h8 : hops.length ≤ 8) :
    ∃ n : Std.Usize, crypt.ClientCrypt.cgo_below c hop = ok n ∧
      n.val = (cgos (hops.take hop.val)).length := by
  unfold crypt.ClientCrypt.cgo_below
  set mn := core.cmp.impls.OrdUsize.min hop crypt.HOPS_MAX with hmn
  have hmv : mn.val = min hop.val 8 := by
    simp [hmn, core.cmp.impls.OrdUsize.min, crypt.HOPS_MAX]; split <;> scalar_tac
  obtain ⟨x, hx, hxv⟩ := exists_ok_of_spec' (U32.ShiftLeft_spec 1#u32 mn (by omega))
  have hp : 2 ^ mn.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
  have hp1 : 1 ≤ 2 ^ mn.val := Nat.one_le_two_pow
  have hxe : x.val = 2 ^ mn.val := by
    have h1 := hxv.1
    have hs : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
    have hsh : (1#u32).val <<< mn.val = 2 ^ mn.val := by simp [Nat.shiftLeft_eq]
    rw [hsh, hs, Nat.mod_eq_of_lt (by omega)] at h1
    exact h1
  obtain ⟨y, hy, hyv⟩ := exists_ok_of_spec' (U32.sub_spec (x := x) (y := 1#u32) (by scalar_tac))
  obtain ⟨z, hz, hzv⟩ := count_ones_spec (core.convert.num.FromU32U8.from c.cgo_hops &&& y)
  simp only [lift, bind_ok, hx, hy, hz]
  refine ⟨_, rfl, ?_⟩
  have hbelow : (core.convert.num.FromU32U8.from c.cgo_hops &&& y).val = maskOf hops % 2 ^ mn.val := by
    have : y.val = 2 ^ mn.val - 1 := by simp at hyv; omega
    rw [UScalar.val_and, core.convert.num.FromU32U8.from_val_eq, this, hm,
      Nat.and_two_pow_sub_one_eq_mod]
  have hzl : z.val < 2 ^ 32 := by have := z.hBounds; simpa [U32.size, U32.numBits] using this
  rw [hbelow, ones_mod _ _ _ (by omega)] at hzv
  have hc : (UScalar.cast .Usize z).val = z.val := by
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by omega) (by
      simp [UScalarTy.numBits])
    omega
  rw [hc, hzv, cgos_take_ones]
  by_cases hh : hop.val ≤ 8
  · rw [hmv, Nat.min_eq_left hh]
  · rw [hmv, Nat.min_eq_right (by omega), ← cgos_take_ones, ← cgos_take_ones,
      List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

theorem vrel_length (I : Tor1Iface) (J : CgoIface S) (c : crypt.ClientCrypt) (hops : List (MLayer S))
    (hR : VRel I J c.tor1 c.cgo hops) : c.tor1.val.length + c.cgo.val.length = hops.length := by
  have := take_lengths hops hops.length
  rw [List.take_of_length_le (le_refl _), Nat.min_self] at this
  rw [hR.1.1, hR.2.1, this]

theorem origStep_tor1_eq (I : Tor1Iface) (ops : CgoOps S) (ad : Nat) (L : Layer)
    (hw : L.forward.running.Wide) (body : Std.Array Std.U8 509#usize) :
    (MLayer.tor1 L).origStep ops ad (nats body.val) =
      (.digest (sealBody L.forward.running (nats body.val)).1,
        (L.forward.stream.apply (sealBody L.forward.running (nats body.val)).2.1).1,
        .tor1 { L with forward := { Hop.adv cellLen L.forward with
          running := (sealBody L.forward.running (nats body.val)).2.2 } }) := by
  simp only [MLayer.origStep, Hop.adv, stream_apply_snd, sealed_length _ hw body]

/-- `originate_at` at a hop the client has: the hop originates (`origStep`). -/
theorem originate_at_spec (I : Tor1Iface) (J : CgoIface S) (self : crypt.ClientCrypt) (hop : Std.Usize)
    (ad : Std.U8) (body : Std.Array Std.U8 509#usize) (hops : List (MLayer S)) (h : MLayer S)
    (hR : VRel I J self.tor1 self.cgo hops) (hm : self.cgo_hops.val = maskOf hops)
    (h8 : hops.length ≤ 8) (hj : hops[hop.val]? = some h) :
    ∃ g self' body', crypt.ClientCrypt.originate_at self hop ad body = ok (some g, self', body') ∧
      tagOf g = (h.origStep J.ops ad.val (nats body.val)).1 ∧
      nats body'.val = (h.origStep J.ops ad.val (nats body.val)).2.1 ∧
      self'.cgo_hops = self.cgo_hops ∧ self'.virtual_hop = self.virtual_hop ∧
      VRel I J self'.tor1 self'.cgo (hops.set hop.val (h.origStep J.ops ad.val (nats body.val)).2.2) := by
  have hlt : hop.val < hops.length := by
    rcases List.getElem?_eq_some_iff.mp hj with ⟨h1, _⟩; exact h1
  have hlen := vrel_length I J self hops hR
  obtain ⟨n, hn, hnv⟩ := relay_hops_eq self (by omega)
  have hnh : ¬ (hop.val ≥ n.val) := by omega
  obtain ⟨cb, hcb, hcbv⟩ := cgo_below_eq self hop hops hm h8
  have his := is_cgo_eq self hop (by omega)
  rw [hm, hop_isCgo hops hop.val h hj] at his
  have htl := take_lengths hops hop.val
  rw [Nat.min_eq_left (by omega)] at htl
  cases h with
  | cgo s =>
    have hg := cgos_getElem hj
    have hml : (cgos (hops.take hop.val)).length < (cgos hops).length := by
      rcases List.getElem?_eq_some_iff.mp hg with ⟨h1, _⟩; exact h1
    have hmv : (cgos (hops.take hop.val)).length < self.cgo.val.length := by rw [hR.2.1]; exact hml
    have hs : (cgos hops)[(cgos (hops.take hop.val)).length] = s := by
      rw [List.getElem?_eq_some_iff] at hg; exact hg.2
    obtain ⟨⟨a, l', b1⟩, ho, h1, h2, h3⟩ := exists_ok_of_spec'
      (J.orig self.cgo.val[(cgos (hops.take hop.val)).length] s ad body
        (by have := hR.2.2 _ hmv hml; rwa [hs] at this))
    have e2 : (self.cgo.slice.val)[cb.val]? = some self.cgo.val[(cgos (hops.take hop.val)).length] := by
      rw [hcbv]; simp [alloc.vec.Vec.val] at hmv ⊢
    refine ⟨.Cgo a, { self with cgo := alloc.vec.Vec.mk (self.cgo.slice.set_opt cb (some l')) }, b1,
      ?_, ?_, h2, rfl, rfl, ?_⟩
    · unfold crypt.ClientCrypt.originate_at
      simp [hn, hnh, hcb, his, MLayer.isCgo, lift, alloc.vec.Vec.deref_mut,
        core.slice.Slice.get_mut, e2, ho]
    · simp only [tagOf, MLayer.origStep, h1]
    · simp only [MLayer.origStep]
      refine ⟨by rw [tor1s_set_cgo hj]; exact hR.1, ?_⟩
      rw [cgos_set_cgo hj]
      simpa [hcbv] using hR.2.set _ h3
  | tor1 L =>
    have hg := tor1s_getElem hj
    have hml : (tor1s (hops.take hop.val)).length < (tor1s hops).length := by
      rcases List.getElem?_eq_some_iff.mp hg with ⟨h1, _⟩; exact h1
    have hmv : (tor1s (hops.take hop.val)).length < self.tor1.val.length := by rw [hR.1.1]; exact hml
    have hs : (tor1s hops)[(tor1s (hops.take hop.val)).length] = L := by
      rw [List.getElem?_eq_some_iff] at hg; exact hg.2
    have hRL : I.R self.tor1.val[(tor1s (hops.take hop.val)).length] L := by
      have := hR.1.2 _ hmv hml; rwa [hs] at this
    obtain ⟨⟨a, l', b1⟩, ho, h1, h2, h3⟩ := exists_ok_of_spec'
      (I.originate self.tor1.val[(tor1s (hops.take hop.val)).length] L body hRL)
    obtain ⟨ti, hti, htiv⟩ : ∃ ti : Std.Usize, hop - cb = ok ti ∧
        ti.val = (tor1s (hops.take hop.val)).length := by
      obtain ⟨z, hz, hzv⟩ := exists_ok_of_spec' (Usize.sub_spec (x := hop) (y := cb) (by omega))
      exact ⟨z, hz, by omega⟩
    have e2 : (self.tor1.slice.val)[ti.val]? = some self.tor1.val[(tor1s (hops.take hop.val)).length] := by
      rw [htiv]; simp [alloc.vec.Vec.val] at hmv ⊢
    refine ⟨.Digest a, { self with tor1 := alloc.vec.Vec.mk (self.tor1.slice.set_opt ti (some l')) }, b1,
      ?_, ?_, ?_, rfl, rfl, ?_⟩
    · unfold crypt.ClientCrypt.originate_at
      simp [hn, hnh, hcb, his, MLayer.isCgo, lift, alloc.vec.Vec.deref_mut,
        core.slice.Slice.get_mut, hti, e2, ho]
    · rw [origStep_tor1_eq I _ _ _ (I.wide _ _ hRL)]; simp only [tagOf, h1]
    · rw [origStep_tor1_eq I _ _ _ (I.wide _ _ hRL)]; exact h2
    · rw [origStep_tor1_eq I _ _ _ (I.wide _ _ hRL)]
      refine ⟨?_, by rw [cgos_set_tor1 hj]; exact hR.2⟩
      rw [tor1s_set_tor1 hj]
      simpa [htiv] using hR.1.set _ h3

theorem tor1s_allTor1 (Ls : List Layer) : tor1s (allTor1 (S := S) Ls) = Ls := by
  induction Ls with
  | nil => rfl
  | cons L Ls ih => simp [allTor1, tor1s] at ih ⊢; exact ih

theorem cgos_allTor1 (Ls : List Layer) : cgos (allTor1 (S := S) Ls) = [] := by
  induction Ls with
  | nil => rfl
  | cons L Ls ih => simp [allTor1, cgos] at ih ⊢; exact ih

theorem zip_forward (Ls Ls' : List Layer) (hs : List Hop) (hf : Ls'.map (·.forward) = hs)
    (hb : Ls'.map (·.backward) = Ls.map (·.backward)) :
    Ls' = List.zipWith (fun L h => { L with forward := h }) Ls hs := by
  subst hf
  induction Ls' generalizing Ls with
  | nil => cases Ls <;> simp_all
  | cons x xs ih =>
    cases Ls with
    | nil => simp at hb
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at hb
      simp only [List.map_cons, List.zipWith_cons_cons, ← ih ys hb.2, List.cons.injEq, and_true]
      cases x; cases y; simp_all

theorem zip_backward (Ls Ls' : List Layer) (hs : List Hop) (hb : Ls'.map (·.backward) = hs)
    (hf : Ls'.map (·.forward) = Ls.map (·.forward)) :
    Ls' = List.zipWith (fun L h => { L with backward := h }) Ls hs := by
  subst hb
  induction Ls' generalizing Ls with
  | nil => cases Ls <;> simp_all
  | cons x xs ih =>
    cases Ls with
    | nil => simp at hf
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at hf
      simp only [List.map_cons, List.zipWith_cons_cons, ← ih ys hf.2, List.cons.injEq, and_true]
      cases x; cases y; simp_all

/-- `ClientCrypt::encrypt` on a client of mixed tor1 and CGO hops and no virtual hop is the
origination of `Spec.Tor1Mixed` (`wrapM`): for a hop it has, the hop's tag, the cell as the hop
originates it and each hop before it adds its layer, and every state advanced as `wrapM` says;
`NoSuchHop` and no change for a hop it doesn't have. -/
theorem encrypt_spec (I : Tor1Iface) (J : CgoIface S) (c : crypt.ClientCrypt) (hop : Std.Usize)
    (ad : Std.U8) (body : Std.Array Std.U8 509#usize) (hops : List (MLayer S))
    (hR : VRel I J c.tor1 c.cgo hops) (hm : c.cgo_hops.val = maskOf hops) (h8 : hops.length ≤ 8)
    (hv : c.virtual_hop = none) :
    ∃ r c' body', crypt.ClientCrypt.encrypt c hop ad body = ok (r, c', body') ∧
      match wrapM J.ops ad.val hops hop.val (nats body.val) with
      | none => r = .Err .NoSuchHop ∧ c' = c ∧ body' = body
      | some (t, out, hops') =>
        (∃ g, r = .Ok g ∧ tagOf g = t) ∧ nats body'.val = out ∧
          c'.cgo_hops = c.cgo_hops ∧ c'.virtual_hop = c.virtual_hop ∧ VRel I J c'.tor1 c'.cgo hops' := by
  by_cases hc0 : c.cgo_hops = 0#u8
  · have hm0 : maskOf hops = 0 := by rw [← hm, hc0]; rfl
    have he := maskOf_eq_zero hops hm0
    set Ls := tor1s hops with hLs
    have hcg : c.cgo.val = [] := by
      have := hR.2.1; rw [he, cgos_allTor1] at this; exact List.eq_nil_of_length_eq_zero this
    obtain ⟨r, c', b', he', hw⟩ := encrypt_tor1_spec I c hop ad body Ls hc0 hcg hv hR.1
      (by rw [he] at h8; simpa [allTor1] using h8)
    refine ⟨r, c', b', he', ?_⟩
    rw [he, wrapM_tor1]
    revert hw
    cases wrap (Ls.map (·.forward)) hop.val (nats body.val) with
    | none => exact id
    | some p =>
      obtain ⟨t, out, hs'⟩ := p
      rintro ⟨⟨d, rfl, hd⟩, hb, hcg', hch, hvh, Ls', hR', hf, hbk⟩
      refine ⟨⟨_, rfl, by simp [tagOf, hd]⟩, hb, hch, hvh, ?_, ?_⟩
      · rw [tor1s_allTor1, ← zip_forward Ls Ls' hs' hf hbk]; exact hR'
      · rw [cgos_allTor1, hcg', hcg]; exact ⟨rfl, fun i h1 => by simp at h1⟩
  · have hlen := vrel_length I J c hops hR
    obtain ⟨n, hn, hnv⟩ := relay_hops_eq c (by omega)
    rw [wrapM_eq]
    by_cases hh : hop.val < hops.length
    · have hj : hops[hop.val]? = some hops[hop.val] := List.getElem?_eq_getElem hh
      rw [hj]
      set h := hops[hop.val] with hhd
      set o := h.origStep J.ops ad.val (nats body.val) with hod
      obtain ⟨g, c1, b1, ho, h1, h2, hc1, hv1, hR1⟩ :=
        originate_at_spec I J c hop ad body hops h hR hm h8 hj
      set hops1 := hops.set hop.val o.2.2 with hh1
      have hl1 : hops1.length = hops.length := by simp [hh1]
      have hm1 : c1.cgo_hops.val = maskOf hops1 := by
        rw [hc1, hm, hh1, maskOf_set]
        intro x hx; rw [hj] at hx; cases hx; rw [hod, origStep_isCgo]
      have htk1 : hops1.take hop.val = hops.take hop.val := List.take_set_of_le (le_refl _)
      obtain ⟨ci, hci, hciv⟩ := cgo_below_eq c1 hop hops1 hm1 (by omega)
      have htl := take_lengths hops1 hop.val
      rw [Nat.min_eq_left (by omega)] at htl
      obtain ⟨ti, hti, htiv⟩ : ∃ ti : Std.Usize, hop - ci = ok ti ∧
          ti.val = (tor1s (hops1.take hop.val)).length := by
        obtain ⟨z, hz, hzv⟩ := exists_ok_of_spec' (Usize.sub_spec (x := hop) (y := ci) (by omega))
        exact ⟨z, hz, by omega⟩
      obtain ⟨v, v1, b2, hl, hb2, hR2⟩ := encrypt_loop3_spec I J ad c1.cgo_hops hop.val c1.tor1
        c1.cgo b1 hop ci ti hops1 rfl (by omega) (by omega) hm1 hR1 hciv htiv
      refine ⟨.Ok g, { c1 with tor1 := v, cgo := v1 }, b2, ?_, ⟨g, rfl, h1⟩, ?_, hc1, hv1, by rw [← h2]; exact hR2⟩
      · unfold crypt.ClientCrypt.encrypt
        have hc1' : ¬ c1.cgo_hops = 0#u8 := by rw [hc1]; exact hc0
        simp [guard_set_bind, hn, ho, hc1', hci, hti, hl]
      · rw [hb2, h2]
    · have hk : hops[hop.val]? = none := by simp; omega
      rw [hk]
      have ho := originate_at_none c hop ad body (by omega) (by omega)
      refine ⟨.Err .NoSuchHop, c, body, ?_, rfl, rfl, rfl⟩
      unfold crypt.ClientCrypt.encrypt
      simp [guard_set_bind, hn, ho, hv, core.option.Option.as_mut]
      rw [← hv]

/-- `ClientCrypt::decrypt` on a client of mixed tor1 and CGO hops and no virtual hop is the
reception of `Spec.Tor1Mixed` (`peelM`): the hops decrypt the cell in order, the first that
recognizes it is returned with its tag, the body is as the last hop to decrypt it left it, and
every state advances as `peelM` says. -/
theorem decrypt_spec (I : Tor1Iface) (J : CgoIface S) (c : crypt.ClientCrypt) (ad : Std.U8)
    (body : Std.Array Std.U8 509#usize) (hops : List (MLayer S))
    (hR : VRel I J c.tor1 c.cgo hops) (hm : c.cgo_hops.val = maskOf hops) (h8 : hops.length ≤ 8)
    (hv : c.virtual_hop = none) :
    ∃ r c' body', crypt.ClientCrypt.decrypt c ad body = ok (r, c', body') ∧
      nats body'.val = (peelM J.ops ad.val hops (nats body.val)).2.1 ∧
      (match (peelM J.ops ad.val hops (nats body.val)).1 with
        | none => r = none
        | some (i, t) => ∃ h g, r = some (h, g) ∧ h.val = i ∧ tagOf g = t) ∧
      c'.cgo_hops = c.cgo_hops ∧ c'.virtual_hop = c.virtual_hop ∧
      VRel I J c'.tor1 c'.cgo (peelM J.ops ad.val hops (nats body.val)).2.2 := by
  have hlen := vrel_length I J c hops hR
  obtain ⟨n, hn, hnv⟩ := relay_hops_eq c (by omega)
  obtain ⟨s', b', h', g', hl, hb', hmt, hcs, hvs, hR'⟩ :=
    decrypt_loopM_spec I J ad hops.length c body n 0#usize 0#usize 0#usize hops hR hm (by omega) h8
      (by simp) (fun _ => by simp [cgos, tor1s])
  have h0 : (0#usize : Std.Usize).val = 0 := by simp
  simp only [h0, List.drop_zero, List.take_zero, List.nil_append, Nat.zero_add] at hb' hmt hR'
  have hv' : s'.virtual_hop = none := hvs.trans hv
  have hu : crypt.ClientCrypt.decrypt c ad body = (match g' with
      | none => ok (none, { s' with virtual_hop := none }, b')
      | some t => ok (some (h', t), s', b')) := by
    unfold crypt.ClientCrypt.decrypt
    cases g' <;> simp [guard_set_bind, hn, hl, hv', core.option.Option.as_mut]
  cases hp : (peelM J.ops ad.val hops (nats body.val)).1 with
  | none =>
    rw [hp] at hmt
    obtain ⟨-, rfl⟩ := hmt
    exact ⟨none, { s' with virtual_hop := none }, b', by rw [hu], hb', rfl, hcs, hv.symm, hR'⟩
  | some p =>
    obtain ⟨i, t⟩ := p
    rw [hp] at hmt
    obtain ⟨hi, hgt⟩ := hmt
    cases g' with
    | none => simp at hgt
    | some g =>
      exact ⟨some (h', g), s', b', by rw [hu], hb', ⟨h', g, rfl, by simpa using hi, by simpa using hgt⟩,
        hcs, hvs, hR'⟩

end AnonRpcTor.Proofs.Tor1Stack
