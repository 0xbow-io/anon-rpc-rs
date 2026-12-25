/-
`ClientCrypt::encrypt` and `ClientCrypt::decrypt` (`src/crypt.rs`) on clients of tor1 layers,
against tor-spec's relay cell crypto ("Relay cells", "Routing relay cells": originating and
receiving), over the crate's own SHA-1 (sha1's `Absorbed`, `update_spec`, `finalize_spec`) and
AES-128-CTR (aes-gcm's `CtrHost.CtrState`, `apply_spec`):

- `tor1Iface`: the layer interface of `Proofs/Tor1Loops.lean` holds with `LayerAt`, each
  direction's cipher at its stream and hasher at its running digest (`Proofs/Crypt.lean`).
- `encrypt_spec`, `decrypt_spec`: with every layer at its state (`Rel LayerAt`), no CGO hop and
  no virtual hop, `encrypt` is `Tor1.wrap` on the forward states and `decrypt` is `Tor1.peel` on
  the backward states, and the layers end at the states `wrap` and `peel` give. The states'
  invariants are the only premises: FIPS 180-4's SHA-1 and SP 800-38A's AES-128 counter mode are
  the libraries' theorems, not assumptions.
-/
import AnonRpcTor.Proofs.Crypt
import AnonRpcTor.Proofs.Tor1Mixed

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.Tor1Client

open AnonRpcTor.Spec AnonRpcTor.Spec.Tor1 AnonRpcTor.Proofs AnonRpcTor.Proofs.Tor1Stack

theorem nats_to_slice (b : Std.Array Std.U8 509#usize) : nats b.to_slice.val = nats b.val := by
  simp [Std.Array.to_slice]

theorem stream_adv (S : Tor1.Stream) (b : List Nat) (hb : b.length = cellLen) :
    (S.apply b).2 = { S with pos := S.pos + cellLen } := by
  simp [Tor1.Stream.apply, hb]

/-- The forward cipher adds its keystream to a cell and moves past it. -/
theorem fwd_spec (l : crypt.Tor1Layer) (L : Tor1.Layer) (s : Slice Std.U8) (hR : LayerAt l L)
    (hs : s.length = cellLen) :
    aes_gcm.ctr.Ctr.apply l.forward.cipher s ⦃ r =>
      nats r.2.val = (L.forward.stream.apply (nats s.val)).1 ∧
      LayerAt { l with forward := { l.forward with cipher := r.1 } }
        { L with forward := L.forward.adv cellLen } ⦄ := by
  apply WP.spec_mono (stream_apply_spec _ _ hR.1.1 s)
  rintro ⟨c, out⟩ ⟨h1, h2⟩
  refine ⟨h1, ⟨?_, hR.1.2⟩, hR.2⟩
  rw [stream_adv _ _ (by simpa using hs)] at h2
  exact h2

/-- `Tor1Layer::originate` seals the cell with the forward running digest and encrypts it. -/
theorem originate_spec (l : crypt.Tor1Layer) (L : Tor1.Layer) (body : Std.Array Std.U8 509#usize)
    (hR : LayerAt l L) :
    crypt.Tor1Layer.originate l body ⦃ r =>
      nats r.1.val = (sealBody L.forward.running (nats body.val)).1 ∧
      nats r.2.2.val =
        (L.forward.stream.apply (sealBody L.forward.running (nats body.val)).2.1).1 ∧
      LayerAt r.2.1 { L with forward :=
        { Hop.adv cellLen L.forward with running := (sealBody L.forward.running (nats body.val)).2.2 } } ⦄ := by
  obtain ⟨⟨tag, d, b1⟩, hs, h1, h2, h3, hc⟩ :=
    exists_ok_of_spec (set_digest_spec l.forward L.forward.running hR.1.2 body)
  simp only at h1 h2 h3 hc
  have hS : StreamAt d.cipher L.forward.stream := hc ▸ hR.1.1
  obtain ⟨⟨c, s1⟩, hap, h4, h5⟩ := exists_ok_of_spec (stream_apply_spec _ _ hS b1.to_slice)
  simp only at h4 h5
  have hl : (nats b1.to_slice.val).length = cellLen := by simp [Std.Array.to_slice]
  have e : crypt.Tor1Layer.originate l body =
      ok (tag, { l with forward := { d with cipher := c } }, Std.Array.from_slice b1 s1) := by
    unfold crypt.Tor1Layer.originate
    simp [hs, hap, lift, Std.Array.to_slice_mut]
  rw [e]
  apply (WP.spec_ok _).mpr
  refine ⟨h1, ?_, ⟨?_, h3⟩, hR.2⟩
  · rw [from_slice_nats _ _ (by rw [h4, Tor1.Stream.apply]; simpa [Tor1.xorFrom_length] using hl),
      h4, nats_to_slice, h2]
  · rw [stream_adv _ _ hl] at h5
    exact h5

/-- `Tor1Layer::unwrap` decrypts the cell with the backward cipher and checks recognition. -/
theorem unwrap_spec (l : crypt.Tor1Layer) (L : Tor1.Layer) (body : Std.Array Std.U8 509#usize)
    (hR : LayerAt l L) :
    crypt.Tor1Layer.unwrap l body ⦃ r =>
      nats r.2.2.val = (L.backward.stream.apply (nats body.val)).1 ∧
      r.1.map (fun t => nats t.val) =
        (recognize L.backward.running (L.backward.stream.apply (nats body.val)).1).1 ∧
      LayerAt r.2.1 { L with backward :=
        { Hop.adv cellLen L.backward with
          running := (recognize L.backward.running (L.backward.stream.apply (nats body.val)).1).2 } } ⦄ := by
  obtain ⟨⟨c, s1⟩, hap, h4, h5⟩ := exists_ok_of_spec (stream_apply_spec _ _ hR.2.1 body.to_slice)
  simp only at h4 h5
  have hl : (nats body.to_slice.val).length = cellLen := by simp [Std.Array.to_slice]
  have hb1 : nats (Std.Array.from_slice body s1).val = (L.backward.stream.apply (nats body.val)).1 := by
    rw [from_slice_nats _ _ (by rw [h4, Tor1.Stream.apply]; simpa [Tor1.xorFrom_length] using hl),
      h4, nats_to_slice]
  set b1 := Std.Array.from_slice body s1 with hb1d
  obtain ⟨⟨o, d⟩, hr, h6, h7, h8⟩ := exists_ok_of_spec
    (recognize_spec { l.backward with cipher := c } L.backward.running hR.2.2 b1)
  simp only at h6 h7 h8
  have e : crypt.Tor1Layer.unwrap l body = ok (o, { l with backward := d }, b1) := by
    unfold crypt.Tor1Layer.unwrap
    simp [hap, lift, Std.Array.to_slice_mut, ← hb1d, hr]
  rw [e]
  apply (WP.spec_ok _).mpr
  rw [hb1] at h6 h7
  refine ⟨hb1, h6, hR.1, ?_, h7⟩
  rw [nats_to_slice] at h5 hl
  rw [stream_adv _ _ hl] at h5
  rw [h8]
  exact h5

/-- The tor1 layer interface over the crate's SHA-1 and AES-128-CTR. -/
def tor1Iface : Tor1Iface where
  R := LayerAt
  fwd := fun l L s hR hs => fwd_spec l L s hR hs
  wide := fun _ _ hR => digestAt_wide hR.1.2
  originate := fun l L body hR => originate_spec l L body hR
  unwrap := fun l L body hR => unwrap_spec l L body hR

/-- `ClientCrypt::encrypt` on a client of tor1 layers at their states, with no CGO hop and no
virtual hop, is tor-spec's origination (`Tor1.wrap`) on the forward states. -/
theorem encrypt_spec (c : crypt.ClientCrypt) (hop : Std.Usize) (ad : Std.U8)
    (body : Std.Array Std.U8 509#usize) (Ls : List Tor1.Layer) (hc : c.cgo_hops = 0#u8)
    (hcg : c.cgo.val = []) (hv : c.virtual_hop = none) (hR : Rel LayerAt c.tor1.val Ls)
    (h8 : Ls.length ≤ 8) :
    ∃ r c' body', crypt.ClientCrypt.encrypt c hop ad body = ok (r, c', body') ∧
      match wrap (Ls.map (·.forward)) hop.val (nats body.val) with
      | none => r = .Err .NoSuchHop ∧ c' = c ∧ body' = body
      | some (t, out, hs') =>
        (∃ d, r = .Ok (.Digest d) ∧ nats d.val = t) ∧ nats body'.val = out ∧
          c'.cgo = c.cgo ∧ c'.cgo_hops = c.cgo_hops ∧ c'.virtual_hop = c.virtual_hop ∧
          ∃ Ls', Rel LayerAt c'.tor1.val Ls' ∧ Ls'.map (·.forward) = hs' ∧
            Ls'.map (·.backward) = Ls.map (·.backward) :=
  encrypt_tor1_spec tor1Iface c hop ad body Ls hc hcg hv hR h8

/-- `ClientCrypt::decrypt` on a client of tor1 layers at their states, with no CGO hop and no
virtual hop, is tor-spec's reception (`Tor1.peel`) on the backward states. -/
theorem decrypt_spec (c : crypt.ClientCrypt) (ad : Std.U8)
    (body : Std.Array Std.U8 509#usize) (Ls : List Tor1.Layer) (hc : c.cgo_hops = 0#u8)
    (hcg : c.cgo.val = []) (hv : c.virtual_hop = none) (hR : Rel LayerAt c.tor1.val Ls)
    (h8 : Ls.length ≤ 8) :
    ∃ r c' body', crypt.ClientCrypt.decrypt c ad body = ok (r, c', body') ∧
      nats body'.val = (peel (Ls.map (·.backward)) (nats body.val)).2.1 ∧
      (match (peel (Ls.map (·.backward)) (nats body.val)).1 with
        | none => r = none
        | some (i, t) => ∃ h d, r = some (h, .Digest d) ∧ h.val = i ∧ nats d.val = t) ∧
      c'.cgo = c.cgo ∧ c'.cgo_hops = c.cgo_hops ∧ c'.virtual_hop = c.virtual_hop ∧
      ∃ Ls', Rel LayerAt c'.tor1.val Ls' ∧ Ls'.map (·.forward) = Ls.map (·.forward) ∧
        Ls'.map (·.backward) = (peel (Ls.map (·.backward)) (nats body.val)).2.2 :=
  decrypt_tor1_spec tor1Iface c ad body Ls hc hcg hv hR h8

end AnonRpcTor.Proofs.Tor1Client
