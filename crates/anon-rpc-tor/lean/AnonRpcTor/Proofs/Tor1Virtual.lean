/-
`ClientCrypt::encrypt` and `ClientCrypt::decrypt` (`src/crypt.rs`) on clients of tor1 layers with
an onion-service layer as the virtual hop, against `Spec.Tor1Virtual` (tor-spec's "Routing relay
cells", rend-spec-v3's hs-ntor layer as the hop past the last relay):

- `encrypt_virtual_spec`, `decrypt_virtual_spec`: over any tor1 layer interface and any
  onion-service layer interface, with every layer at its state, no CGO hop and a virtual hop at
  its state, `encrypt` is `wrapV` and `decrypt` is `peelV`, and the layers end at the states they
  give.
- `encrypt_spec`, `decrypt_spec`: the same over the crate's SHA-1, AES-128-CTR, SHA3-256 and
  AES-256-CTR (`Tor1Client.tor1Iface`, `HsSha3.hsIface`). The premises are the states' invariants
  and `HsSha3.XorInto`, the named premise for `onion::crypt::xor_into`, which Aeneas does not
  extract.
-/
import AnonRpcTor.Proofs.Tor1Client
import AnonRpcTor.Proofs.HsLayerSha3
import AnonRpcTor.Spec.Tor1Virtual

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.Tor1Virtual

open AnonRpcTor.Spec AnonRpcTor.Spec.Tor1 AnonRpcTor.Proofs AnonRpcTor.Proofs.Tor1Stack

theorem nats_length (body : Std.Array Std.U8 509#usize) : (nats body.val).length = cellLen := by
  simp [nats]

/-- `ClientCrypt::encrypt` on a client of tor1 layers with no CGO hop and the virtual hop `vh`:
a cell for a relay hop is `Tor1.wrap` and leaves the virtual hop alone; a cell for the hop past
the relays is sealed and encrypted by the virtual hop, then encrypted by every relay hop
(`wrapV`); `NoSuchHop` and no change for a hop past that. -/
theorem encrypt_virtual_spec (I : Tor1Iface) (J : HsLayer.HsIface) (c : crypt.ClientCrypt)
    (hop : Std.Usize) (ad : Std.U8) (body : Std.Array Std.U8 509#usize) (Ls : List Tor1.Layer)
    (V : Tor1.Layer) (vh : onion.crypt.HsLayer) (hc : c.cgo_hops = 0#u8) (hcg : c.cgo.val = [])
    (hv : c.virtual_hop = some vh) (hV : HsLayer.HsR J vh V) (hR : Rel I.R c.tor1.val Ls)
    (h8 : Ls.length ≤ 8) :
    ∃ r c' body', crypt.ClientCrypt.encrypt c hop ad body = ok (r, c', body') ∧
      match wrapV (Ls.map (·.forward)) V hop.val (nats body.val) with
      | none => r = .Err .NoSuchHop ∧ c' = c ∧ body' = body
      | some (t, out, hs', V') =>
        (∃ d, r = .Ok (.Digest d) ∧ nats d.val = t) ∧ nats body'.val = out ∧
          c'.cgo = c.cgo ∧ c'.cgo_hops = c.cgo_hops ∧
          (∃ vh', c'.virtual_hop = some vh' ∧ HsLayer.HsR J vh' V') ∧
          ∃ Ls', Rel I.R c'.tor1.val Ls' ∧ Ls'.map (·.forward) = hs' ∧
            Ls'.map (·.backward) = Ls.map (·.backward) := by
  have h8' : c.tor1.val.length + c.cgo.val.length ≤ 8 := by rw [hcg, hR.1]; simpa using h8
  obtain ⟨n, hn, hnv⟩ := relay_hops_eq c h8'
  simp only [hcg, List.length_nil, Nat.add_zero, hR.1] at hnv
  by_cases hh : hop.val < Ls.length
  · have hk : (Ls.map (·.forward))[hop.val]? = some Ls[hop.val].forward := by simp [hh]
    obtain ⟨d, l', b1, ho, h1, h2, h3⟩ := originate_at_tor1 I c hop ad body Ls hc hcg hR h8 hh
    set L := Ls[hop.val] with hL
    set sb := sealBody L.forward.running (nats body.val) with hsb
    have hw : wrapV (Ls.map (·.forward)) V hop.val (nats body.val) =
        some (sb.1, downThrough (Ls.map (·.forward)) (hop.val + 1) sb.2.1,
          advancedTo (Ls.map (·.forward)) hop.val sb.2.1.length sb.2.2, V) := by
      simp only [wrapV, wrap_eq, hk, List.getElem_map, ← hL, ← hsb]
    rw [hw]
    set X : Tor1.Layer := { L with forward := { Hop.adv cellLen L.forward with running := sb.2.2 } }
    have hR1 : Rel I.R (c.tor1.val.set hop.val l') (Ls.set hop.val X) := hR.set hop.val h3
    obtain ⟨v, b2, hl, hb2, Ls', hR', hf, hbk⟩ := encrypt_loop2_spec I hop.val
      (alloc.vec.Vec.mk (c.tor1.slice.set_opt hop (some l'))) b1 hop (Ls.set hop.val X) rfl
      (by simpa using hR1) (by simp; omega)
    refine ⟨.Ok (.Digest d), { c with tor1 := v }, b2, ?_, ⟨d, rfl, h1⟩, ?_, rfl, rfl,
      ⟨vh, hv, hV⟩, Ls', hR', ?_, ?_⟩
    · unfold crypt.ClientCrypt.encrypt
      simp [guard_set_bind, hn, ho, hc, hl]
    · have hn' : hop.val < (Ls.map (·.forward)).length := by simpa using hh
      rw [hb2, map_set_forward _ _ hh, downThrough_set _ _ _ (le_refl _), h2,
        downThrough_succ _ _ hn']
      simp only [List.getElem_map, ← hL, ← hsb]
    · have hn' : hop.val < (Ls.map (·.forward)).length := by simpa using hh
      rw [hf, map_set_forward _ _ hh, advancedTo_eq _ _ _ hn',
        sealed_length _ (I.wide _ _ (hR.2 _ (by rw [hR.1]; exact hh) hh)) body]
      simp only [List.getElem_map, ← hL, ← hsb]
    · rw [hbk, map_set_backward_of_forward _ _ hh]
  · have hk : wrap (Ls.map (·.forward)) hop.val (nats body.val) = none := by
      rw [wrap_eq]
      have : (Ls.map (·.forward))[hop.val]? = none := by simp; omega
      rw [this]
    have ho := originate_at_none c hop ad body h8' (by rw [hcg, hR.1]; simp; omega)
    by_cases he : hop.val = Ls.length
    · have hhn : hop = n := UScalar.eq_of_val_eq (by rw [he, hnv])
      obtain ⟨tag, l1, b1, hs, l', b2, haf, ht, hb, hV'⟩ :=
        HsLayer.set_digest_forward_spec J vh V hV body
      obtain ⟨v, b3, hl, hb3, Ls', hR', hf, hbk⟩ :=
        encrypt_loop2_spec I Ls.length c.tor1 b2 n Ls hnv hR (le_refl _)
      have hw : wrapV (Ls.map (·.forward)) V hop.val (nats body.val) =
          some ((HsLayer.originate V (nats body.val)).1,
            downThrough (Ls.map (·.forward)) Ls.length (HsLayer.originate V (nats body.val)).2.1,
            advFirst cellLen Ls.length (Ls.map (·.forward)), (HsLayer.originate V (nats body.val)).2.2) := by
        have hbl : body.val.length = cellLen := by simp
        simp only [wrapV, hk, List.length_map]
        simp only [he, ↓reduceIte, List.length_map, nats, hbl]
      rw [hw]
      refine ⟨.Ok (.Digest tag), { c with tor1 := v, virtual_hop := some l' }, b3, ?_, ⟨tag, rfl, ht⟩,
        ?_, rfl, rfl, ⟨l', rfl, hV'⟩, Ls', hR', hf, hbk⟩
      · subst hhn
        unfold crypt.ClientCrypt.encrypt
        simp [guard_set_bind, hn, ho, hv, core.option.Option.as_mut, hs, haf, hc,
          encrypt_loop0_eq, hl]
      · rw [hb3, hb]
    · have hw : wrapV (Ls.map (·.forward)) V hop.val (nats body.val) = none := by
        simp only [wrapV, hk, List.length_map]
        simp only [he, ↓reduceIte]
      rw [hw]
      have hne : ¬ hop = n := fun e => he (by rw [e, hnv])
      refine ⟨.Err .NoSuchHop, c, body, ?_, rfl, rfl, rfl⟩
      unfold crypt.ClientCrypt.encrypt
      simp [guard_set_bind, hn, ho, hv, core.option.Option.as_mut, hne]
      rw [← hv]

/-- `ClientCrypt::decrypt` on a client of tor1 layers with no CGO hop and the virtual hop `vh`:
the relay hops decrypt the cell in order and the first that recognizes it is returned
(`Tor1.peel`); when none does, the virtual hop decrypts what they left and a cell it recognizes
is from the hop past the relays (`peelV`). -/
theorem decrypt_virtual_spec (I : Tor1Iface) (J : HsLayer.HsIface) (c : crypt.ClientCrypt)
    (ad : Std.U8) (body : Std.Array Std.U8 509#usize) (Ls : List Tor1.Layer) (V : Tor1.Layer)
    (vh : onion.crypt.HsLayer) (hc : c.cgo_hops = 0#u8) (hcg : c.cgo.val = [])
    (hv : c.virtual_hop = some vh) (hV : HsLayer.HsR J vh V) (hR : Rel I.R c.tor1.val Ls)
    (h8 : Ls.length ≤ 8) :
    ∃ r c' body', crypt.ClientCrypt.decrypt c ad body = ok (r, c', body') ∧
      nats body'.val = (peelV (Ls.map (·.backward)) V (nats body.val)).2.1 ∧
      (match (peelV (Ls.map (·.backward)) V (nats body.val)).1 with
        | none => r = none
        | some (i, t) => ∃ h d, r = some (h, .Digest d) ∧ h.val = i ∧ nats d.val = t) ∧
      c'.cgo = c.cgo ∧ c'.cgo_hops = c.cgo_hops ∧
      (∃ vh', c'.virtual_hop = some vh' ∧
        HsLayer.HsR J vh' (peelV (Ls.map (·.backward)) V (nats body.val)).2.2.2) ∧
      ∃ Ls', Rel I.R c'.tor1.val Ls' ∧ Ls'.map (·.forward) = Ls.map (·.forward) ∧
        Ls'.map (·.backward) = (peelV (Ls.map (·.backward)) V (nats body.val)).2.2.1 := by
  have h8' : c.tor1.val.length + c.cgo.val.length ≤ 8 := by rw [hcg, hR.1]; simpa using h8
  obtain ⟨n, hn, hnv⟩ := relay_hops_eq c h8'
  simp only [hcg, List.length_nil, Nat.add_zero, hR.1] at hnv
  obtain ⟨s', b', h', g', hl, hb', hm, hcg', hch, hvh, Ls', hR', hf, hbk⟩ :=
    decrypt_loop_spec I ad Ls.length c body n 0#usize 0#usize 0#usize Ls hc hR hnv h8 (by simp)
  have h0 : (0#usize : Std.Usize).val = 0 := by simp
  simp only [h0, List.drop_zero, List.take_zero, List.nil_append, Nat.zero_add] at hb' hm hbk
  have hv' : s'.virtual_hop = some vh := hvh.trans hv
  rcases hpe : peel (Ls.map (·.backward)) (nats body.val) with ⟨o0, b1, hs'⟩
  rw [hpe] at hb' hm hbk
  simp only at hb' hm hbk
  cases o0 with
  | some p =>
    obtain ⟨i, t⟩ := p
    obtain ⟨hi, d, rfl, hd⟩ := hm
    have hu : crypt.ClientCrypt.decrypt c ad body = ok (some (h', .Digest d), s', b') := by
      unfold crypt.ClientCrypt.decrypt
      simp [guard_set_bind, hn, hl]
    simp only [peelV, hpe]
    exact ⟨some (h', .Digest d), s', b', hu, hb', ⟨h', d, rfl, by simpa using hi, hd⟩,
      hcg', hch, ⟨vh, hv', hV⟩, Ls', hR', hf, hbk⟩
  | none =>
    obtain ⟨-, rfl⟩ := hm
    obtain ⟨l1, b2, hab, o, l', hrc, ho, hb2, hV'⟩ := HsLayer.backward_recognize_spec J vh V hV b'
    rw [hb'] at ho hb2 hV'
    simp only [peelV, hpe]
    cases o with
    | none =>
      have hu : crypt.ClientCrypt.decrypt c ad body =
          ok (none, { s' with virtual_hop := some l' }, b2) := by
        unfold crypt.ClientCrypt.decrypt
        simp [guard_set_bind, hn, hl, hv', core.option.Option.as_mut, hab, hrc]
      have ho' : (HsLayer.decrypt V b1).1 = none := by rw [← ho]; rfl
      simp only [ho', Option.map_none]
      exact ⟨none, { s' with virtual_hop := some l' }, b2, hu, hb2, rfl, hcg', hch,
        ⟨l', rfl, hV'⟩, Ls', hR', hf, hbk⟩
    | some t =>
      have hu : crypt.ClientCrypt.decrypt c ad body =
          ok (some (n, .Digest t), { s' with virtual_hop := some l' }, b2) := by
        unfold crypt.ClientCrypt.decrypt
        simp [guard_set_bind, hn, hl, hv', core.option.Option.as_mut, hab, hrc]
      have ho' : (HsLayer.decrypt V b1).1 = some (nats t.val) := by rw [← ho]; rfl
      simp only [ho', Option.map_some]
      exact ⟨some (n, .Digest t), { s' with virtual_hop := some l' }, b2, hu, hb2,
        ⟨n, t, rfl, by simpa using hnv, rfl⟩, hcg', hch, ⟨l', rfl, hV'⟩, Ls', hR', hf, hbk⟩

/-- `ClientCrypt::encrypt` with the virtual hop over the crate's SHA-1, AES-128-CTR, SHA3-256 and
AES-256-CTR: `wrapV`. -/
theorem encrypt_spec (hx : HsSha3.XorInto) (c : crypt.ClientCrypt) (hop : Std.Usize) (ad : Std.U8)
    (body : Std.Array Std.U8 509#usize) (Ls : List Tor1.Layer) (V : Tor1.Layer)
    (vh : onion.crypt.HsLayer) (hc : c.cgo_hops = 0#u8) (hcg : c.cgo.val = [])
    (hv : c.virtual_hop = some vh) (hV : HsLayer.HsR (HsSha3.hsIface hx) vh V)
    (hR : Rel LayerAt c.tor1.val Ls) (h8 : Ls.length ≤ 8) :
    ∃ r c' body', crypt.ClientCrypt.encrypt c hop ad body = ok (r, c', body') ∧
      match wrapV (Ls.map (·.forward)) V hop.val (nats body.val) with
      | none => r = .Err .NoSuchHop ∧ c' = c ∧ body' = body
      | some (t, out, hs', V') =>
        (∃ d, r = .Ok (.Digest d) ∧ nats d.val = t) ∧ nats body'.val = out ∧
          c'.cgo = c.cgo ∧ c'.cgo_hops = c.cgo_hops ∧
          (∃ vh', c'.virtual_hop = some vh' ∧ HsLayer.HsR (HsSha3.hsIface hx) vh' V') ∧
          ∃ Ls', Rel LayerAt c'.tor1.val Ls' ∧ Ls'.map (·.forward) = hs' ∧
            Ls'.map (·.backward) = Ls.map (·.backward) :=
  encrypt_virtual_spec Tor1Client.tor1Iface (HsSha3.hsIface hx) c hop ad body Ls V vh hc hcg hv hV hR h8

/-- `ClientCrypt::decrypt` with the virtual hop over the crate's SHA-1, AES-128-CTR, SHA3-256 and
AES-256-CTR: `peelV`. -/
theorem decrypt_spec (hx : HsSha3.XorInto) (c : crypt.ClientCrypt) (ad : Std.U8)
    (body : Std.Array Std.U8 509#usize) (Ls : List Tor1.Layer) (V : Tor1.Layer)
    (vh : onion.crypt.HsLayer) (hc : c.cgo_hops = 0#u8) (hcg : c.cgo.val = [])
    (hv : c.virtual_hop = some vh) (hV : HsLayer.HsR (HsSha3.hsIface hx) vh V)
    (hR : Rel LayerAt c.tor1.val Ls) (h8 : Ls.length ≤ 8) :
    ∃ r c' body', crypt.ClientCrypt.decrypt c ad body = ok (r, c', body') ∧
      nats body'.val = (peelV (Ls.map (·.backward)) V (nats body.val)).2.1 ∧
      (match (peelV (Ls.map (·.backward)) V (nats body.val)).1 with
        | none => r = none
        | some (i, t) => ∃ h d, r = some (h, .Digest d) ∧ h.val = i ∧ nats d.val = t) ∧
      c'.cgo = c.cgo ∧ c'.cgo_hops = c.cgo_hops ∧
      (∃ vh', c'.virtual_hop = some vh' ∧
        HsLayer.HsR (HsSha3.hsIface hx) vh' (peelV (Ls.map (·.backward)) V (nats body.val)).2.2.2) ∧
      ∃ Ls', Rel LayerAt c'.tor1.val Ls' ∧ Ls'.map (·.forward) = Ls.map (·.forward) ∧
        Ls'.map (·.backward) = (peelV (Ls.map (·.backward)) V (nats body.val)).2.2.1 :=
  decrypt_virtual_spec Tor1Client.tor1Iface (HsSha3.hsIface hx) c ad body Ls V vh hc hcg hv hV hR h8

end AnonRpcTor.Proofs.Tor1Virtual
