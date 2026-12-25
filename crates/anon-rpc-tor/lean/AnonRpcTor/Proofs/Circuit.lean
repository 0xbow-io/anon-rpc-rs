/-
# Circuit: setup, sealing and receiving

`Circuit::finish` keys the new hop from the handshake's key material: a CGO ntor-v3 handshake
pushes the CGO layer `ofMaterial` makes of the first 180 octets of its SHAKE-256 stream, and the
other handshakes push the tor1 layer `layerOf` splits from 92 octets. `send_on` returns the SENDME
tag `encrypt` returned, and `on_relay` reports the hop and tag `decrypt` returned.
-/
import AnonRpcTor.Proofs.CgoSetup
import AnonRpcTor.Proofs.Octets
import AnonRpcTor.Proofs.OnionDesc
import AnonRpcTor.Proofs.Crypt
import AnonRpcTor.Proofs.NtorKdf
import AnonRpcTor.Proofs.FastFinish

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Circuit

open Aead.Spec AnonRpcTor.Spec.Cgo AnonRpcTor.Proofs AnonRpcTor.Cgo
open AnonRpcTor.Spec.Tor1 (MLayer maskOf wrapM peelM)
open AnonRpcTor.Proofs.Tor1Stack (Tor1Iface VRel tagOf)
open AnonRpcTor.Proofs.OnionDesc (Sq)

/-- `send_on` seals a relay cell: it encodes the message in the hop's format, encrypts it to the
hop, and frames it; the SENDME tag it returns is the one `encrypt` returned. -/
theorem send_on_eq (self : circuit.Circuit) (link_command : cell.Command) (hop : Std.Usize)
    (command : relay.RelayCommand) (stream_id : Std.U16) (data : Slice Std.U8) (drbg : rng.Drbg)
    (out : alloc.vec.Vec Std.U8) (f : relay.RelayFormat) (body : Std.Array Std.U8 509#usize)
    (drbg' : rng.Drbg) (g : crypt.SendmeTag) (cc : crypt.ClientCrypt)
    (body' : Std.Array Std.U8 509#usize)
    (hf : crypt.ClientCrypt.format self.crypt hop = ok (some f))
    (he : relay.RelayFormat.encode f command stream_id data drbg = ok (.Ok body, drbg'))
    (hc : crypt.ClientCrypt.encrypt self.crypt hop
      (UScalar.cast .U8 (read_discriminant link_command)) body = ok (.Ok g, cc, body')) :
    circuit.Circuit.send_on self link_command hop command stream_id data drbg out =
      (do
        let out' ← cell.encode_fixed self.id link_command (Std.Array.to_slice body') out
        ok (.Ok g, { self with crypt := cc }, drbg', out')) := by
  unfold circuit.Circuit.send_on
  simp [hf, he, hc, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, lift]

/-- `on_relay` on a relay cell that some hop recognizes, of a command other than EXTENDED2 and
TRUNCATED, reports the hop and the SENDME tag that `decrypt` returned. -/
theorem on_relay_relay (self : circuit.Circuit) (body : Slice Std.U8) (n : Std.Usize)
    (a a1 : Std.Array Std.U8 509#usize) (h : Std.Usize) (t : crypt.SendmeTag)
    (cc : crypt.ClientCrypt) (f : relay.RelayFormat) (rc : relay.RelayCell) (c : relay.RelayCommand)
    (hn : crypt.ClientCrypt.hops self.crypt = ok n) (hn0 : n ≠ 0#usize)
    (hb : 509 ≤ body.length) (ha : a.val = body.val.take 509)
    (hd : crypt.ClientCrypt.decrypt self.crypt 3#u8 a = ok (some (h, t), cc, a1))
    (hf : crypt.ClientCrypt.format cc h = ok (some f))
    (hdec : relay.RelayFormat.decode f a1 = ok (.Ok rc))
    (hcmd : relay.RelayCell.impl.command rc = ok (.Ok c))
    (hc1 : c ≠ .Extended2) (hc2 : c ≠ .Truncated) :
    circuit.Circuit.on_relay self body =
      ok (.Ok (.Relay h t f), { self with crypt := cc, body := a1 }) := by
  have hl : (List.slice 0 509 body.val).length = 509 := by
    simp [List.slice]; omega
  have hcopy : ∀ (x v : Slice Std.U8), x.val.length = 509 → v.val.length = 509 →
      core.slice.Slice.copy_from_slice core.marker.CopyU8 x v = ok v := by
    intro x v hx hv
    simp only [core.slice.Slice.copy_from_slice, Slice.len]
    have e : x.len = v.len := by apply UScalar.eq_of_val_eq; simp [Slice.length] at *; omega
    simp [e]
  have hfrom : ∀ (v : Slice Std.U8) (hv : v.val = List.slice 0 509 body.val),
      self.body.from_slice v = a := by
    intro v hv
    have hvl : v.val.length = (509#usize).val := by rw [hv, hl]; rfl
    unfold Std.Array.from_slice
    rw [dite_eq_left hvl]
    apply Std.Array.ext
    simp [Std.Array.from_val, hv, ha, List.slice]
  have e509 : ((509#usize : Std.Usize) : Nat) = 509 := rfl
  have h3 : (3#u8 + 0#u8 : Result Std.U8) = ok 3#u8 := by rfl
  have hc3 : UScalar.cast UScalarTy.U8 (3#u8) = 3#u8 := rfl
  apply AnonRpcTor.Proofs.eq_ok_of_spec
  unfold circuit.Circuit.on_relay
  simp only [hn, hn0, ite_false, bind_ok]
  step as ⟨s0, back, hs0, hback⟩
  subst hback
  have hs0l : s0.val.length = 509 := by rw [hs0]; simp
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
    cell.CELL_BODY_LEN, e509, hb, ite_true, bind_ok, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch]
  rw [hcopy s0 _ hs0l (by simpa using hl)]
  simp only [bind_ok]
  rw [hfrom _ (by simp)]
  simp only [h3, lift, hc3, hd, bind_ok, uncurry_apply_pair, hf, hdec, hcmd]
  cases c <;> first | exact absurd rfl hc1 | exact absurd rfl hc2 | simp

/-- On a well-formed mixed stack, `send_on` seals the cell `wrapM` makes of the encoded message:
the SENDME tag it returns is `wrapM`'s, and the cell it frames carries `wrapM`'s octets. -/
theorem send_on_mixed (P : Prims) (I : Tor1Iface) (self : circuit.Circuit)
    (link_command : cell.Command) (hop : Std.Usize) (command : relay.RelayCommand)
    (stream_id : Std.U16) (data : Slice Std.U8) (drbg : rng.Drbg) (out : alloc.vec.Vec Std.U8)
    (f : relay.RelayFormat) (body : Std.Array Std.U8 509#usize) (drbg' : rng.Drbg)
    (hops : List (MLayer (Spec.Cgo.Hop × Spec.Cgo.Hop))) (t : AnonRpcTor.Spec.Tor1.MTag)
    (o : List Nat)
    (hops' : List (MLayer (Spec.Cgo.Hop × Spec.Cgo.Hop)))
    (hR : VRel I (cgoIface P) self.crypt.tor1 self.crypt.cgo hops)
    (hm : self.crypt.cgo_hops.val = maskOf hops) (h8 : hops.length ≤ 8)
    (hv : self.crypt.virtual_hop = none)
    (hf : crypt.ClientCrypt.format self.crypt hop = ok (some f))
    (he : relay.RelayFormat.encode f command stream_id data drbg = ok (.Ok body, drbg'))
    (hw : wrapM ops (UScalar.cast .U8 (read_discriminant link_command)).val hops hop.val
      (nats body.val) = some (t, o, hops')) :
    ∃ (g : crypt.SendmeTag) (cc : crypt.ClientCrypt) (body' : Std.Array Std.U8 509#usize),
      tagOf g = t ∧ nats body'.val = o ∧
      VRel I (cgoIface P) cc.tor1 cc.cgo hops' ∧
      circuit.Circuit.send_on self link_command hop command stream_id data drbg out =
        (do
          let out' ← cell.encode_fixed self.id link_command (Std.Array.to_slice body') out
          ok (.Ok g, { self with crypt := cc }, drbg', out')) := by
  obtain ⟨r, cc, body', hc, hrest⟩ := client_encrypt_mixed P I self.crypt hop
    (UScalar.cast .U8 (read_discriminant link_command)) body hops hR hm h8 hv
  rw [hw] at hrest
  obtain ⟨⟨g, rfl, hg⟩, ho, _, _, hV⟩ := hrest
  exact ⟨g, cc, body', hg, ho, hV, send_on_eq self link_command hop command stream_id data drbg out
    f body drbg' g cc body' hf he hc⟩

/-- On a well-formed mixed stack, a cell that `peelM` recognizes at hop `i` with tag `t` reaches
`on_relay` as a relay message from hop `i` carrying `t`, whenever its command is neither
EXTENDED2 nor TRUNCATED. -/
theorem on_relay_mixed (P : Prims) (I : Tor1Iface) (self : circuit.Circuit) (body : Slice Std.U8)
    (n : Std.Usize) (a : Std.Array Std.U8 509#usize)
    (hops : List (MLayer (Spec.Cgo.Hop × Spec.Cgo.Hop))) (i : Nat) (t : AnonRpcTor.Spec.Tor1.MTag)
    (hR : VRel I (cgoIface P) self.crypt.tor1 self.crypt.cgo hops)
    (hm : self.crypt.cgo_hops.val = maskOf hops) (h8 : hops.length ≤ 8)
    (hv : self.crypt.virtual_hop = none)
    (hn : crypt.ClientCrypt.hops self.crypt = ok n) (hn0 : n ≠ 0#usize)
    (hb : 509 ≤ body.length) (ha : a.val = body.val.take 509)
    (hp : (peelM ops (3#u8 : Std.U8).val hops (nats a.val)).1 = some (i, t)) :
    ∃ h g cc a1, h.val = i ∧ tagOf g = t ∧
      nats a1.val = (peelM ops (3#u8 : Std.U8).val hops (nats a.val)).2.1 ∧
      VRel I (cgoIface P) cc.tor1 cc.cgo (peelM ops (3#u8 : Std.U8).val hops (nats a.val)).2.2 ∧
      ∀ (f : relay.RelayFormat) (rc : relay.RelayCell) (c : relay.RelayCommand),
        crypt.ClientCrypt.format cc h = ok (some f) →
        relay.RelayFormat.decode f a1 = ok (.Ok rc) →
        relay.RelayCell.impl.command rc = ok (.Ok c) → c ≠ .Extended2 → c ≠ .Truncated →
        circuit.Circuit.on_relay self body =
          ok (.Ok (.Relay h g f), { self with crypt := cc, body := a1 }) := by
  obtain ⟨r, cc, a1, hd, hbody, hr, _, _, hV⟩ :=
    client_decrypt_mixed P I self.crypt 3#u8 a hops hR hm h8 hv
  rw [hp] at hr
  obtain ⟨h, g, rfl, hh, hg⟩ := hr
  exact ⟨h, g, cc, a1, hh, hg, hbody, hV, fun f rc c hf hdec hcmd hc1 hc2 =>
    on_relay_relay self body n a a1 h g cc f rc c hn hn0 hb ha hd hf hdec hcmd hc1 hc2⟩

/-- `finish` of a CGO ntor-v3 handshake keys the hop from the first 180 octets of the handshake's
SHAKE-256 stream: it pushes the CGO layer `ofMaterial` makes of them. -/
theorem finish_cgo (P : Prims) (I : Tor1Iface) (self : circuit.Circuit) (reply : Slice Std.U8)
    (client : handshake.Ntor3Client) (st : keccak_kmac.sponge.Squeezing 136#usize)
    (msg : alloc.vec.Vec Std.U8) (m : List Nat)
    (hops : List (MLayer (Spec.Cgo.Hop × Spec.Cgo.Hop)))
    (hp : self.pending = some (.Ntor3 client .Cgo))
    (hf : handshake.Ntor3Client.finish client reply handshake.NTOR3_CIRCUIT_VERIFICATION
      (alloc.vec.Vec.new Std.U8) = ok (.Ok st, msg))
    (hx : circuit.extensions_well_formed (alloc.vec.Vec.deref msg) = ok true)
    (hsq : Sq st m 0)
    (hR : VRel I (cgoIface P) self.crypt.tor1 self.crypt.cgo hops)
    (hm : self.crypt.cgo_hops.val = maskOf hops) (h8 : hops.length < 8)
    (hv : self.crypt.virtual_hop = none) :
    circuit.Circuit.finish self reply ⦃ r => r.1 = .Ok msg ∧
      r.2 = { self with crypt := r.2.crypt, pending := none } ∧
      ∃ w : Std.Array Std.U8 180#usize, nats w.val = AnonRpcTor.Spec.OnionDesc.shake256 m 180 ∧
        VRel I (cgoIface P) r.2.crypt.tor1 r.2.crypt.cgo
          (hops ++ [.cgo ((ofMaterial (vec w)).1, (ofMaterial (vec w)).2.1)]) ∧
        r.2.crypt.cgo_hops.val =
          maskOf (hops ++ [.cgo ((ofMaterial (vec w)).1, (ofMaterial (vec w)).2.1)]) ∧
        r.2.crypt.virtual_hop = none ⦄ := by
  unfold circuit.Circuit.finish
  rw [hp]
  simp only [core.option.Option.take, uncurry_apply_pair, hf, hx, ite_true, lift,
    Std.Array.to_slice_mut, core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  simp only [circuit.Ntor3Request.Insts.CoreCmpPartialEqNtor3Request.eq, bind_ok, decide_true,
    ite_true]
  apply WP.spec_bind (AnonRpcTor.Proofs.OnionDesc.shake_squeeze_spec st m 0 _ hsq)
  rintro ⟨z', s2⟩ ⟨_, hs2⟩
  have h180 : (Std.Array.to_slice (Array.repeat 180#usize 0#u8)).length = 180 := by
    simp only [Slice.length, Std.Array.to_slice, Std.Array.repeat_val, List.length_replicate,
      Slice.from_val]
    rfl
  have hlen : s2.val.length = 180 := by
    have := congrArg List.length hs2
    simp only [nats, List.length_map, List.drop_zero, AnonRpcTor.Proofs.OnionDesc.shake_length]
      at this
    omega
  have hwv : ((Array.repeat 180#usize 0#u8).from_slice s2).val = s2.val := by
    unfold Std.Array.from_slice
    rw [dite_eq_left (by simpa using hlen)]
    simp [Std.Array.from_val]
  apply WP.spec_bind (layer_new_spec P _)
  rintro ⟨l, kh⟩ ⟨hl, _⟩
  simp only [fill_u8_bind]
  apply WP.spec_bind (push_cgo_hop_spec I (cgoIface P) self.crypt l _ hops hR hm h8 hv hl)
  rintro ⟨r2, cc⟩ ⟨hr2, hV, hM, hN⟩
  simp only at hr2 hV hM hN
  subst hr2
  simp only [uncurry_apply_pair, bind_ok, WP.spec_ok]
  refine ⟨trivial, trivial, _, ?_, hV, hM, hN⟩
  rw [hwv, hs2, h180]
  simp

/-- `finish` of an ntor-v3 handshake without CGO keys a tor1 hop from the first 92 octets of the
handshake's SHAKE-256 stream: it pushes the layer tor1's KDF split makes of them.

`cpuHasAes = true` is a fact of this build (aarch64 with the `aes` target feature, where
`available` is the constant `true`); were it false, AES-CTR's `new` would fail the Armv8 key
expansion's assert, as `Cgo.Host.prims` explains. -/
theorem finish_ntor3_tor1 (hcpu : aes_gcm.cpuHasAes = true) (self : circuit.Circuit)
    (reply : Slice Std.U8) (client : handshake.Ntor3Client) (request : circuit.Ntor3Request)
    (st : keccak_kmac.sponge.Squeezing 136#usize) (msg : alloc.vec.Vec Std.U8) (m : List Nat)
    (hp : self.pending = some (.Ntor3 client request)) (hr : request ≠ .Cgo)
    (hf : handshake.Ntor3Client.finish client reply handshake.NTOR3_CIRCUIT_VERIFICATION
      (alloc.vec.Vec.new Std.U8) = ok (.Ok st, msg))
    (hx : circuit.extensions_well_formed (alloc.vec.Vec.deref msg) = ok true)
    (hsq : Sq st m 0) (hc : Wf self.crypt) (h8 : hopsOf self.crypt < 8)
    (hv : self.crypt.virtual_hop = none) :
    circuit.Circuit.finish self reply ⦃ r => r.1 = .Ok msg ∧
      r.2 = { self with crypt := r.2.crypt, pending := none } ∧
      ∃ layer : crypt.Tor1Layer, r.2.crypt.tor1.val = self.crypt.tor1.val ++ [layer] ∧
        LayerAt layer (AnonRpcTor.Spec.Tor1.layerOf sha1Hash ctrKeystream
          (AnonRpcTor.Spec.OnionDesc.shake256 m 92)).1 ∧
        r.2.crypt.cgo = self.crypt.cgo ∧ r.2.crypt.cgo_hops = self.crypt.cgo_hops ∧
        r.2.crypt.virtual_hop = none ∧ Wf r.2.crypt ⦄ := by
  unfold circuit.Circuit.finish
  rw [hp]
  simp only [core.option.Option.take, uncurry_apply_pair, core.option.Option.ok_or, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, hf, hx, ite_true, lift, Std.Array.to_slice_mut]
  have hne : ¬ (request.read_discriminant = circuit.Ntor3Request.Cgo.read_discriminant) := by
    have ec : circuit.Ntor3Request.Cgo.read_discriminant = 2#isize := rfl
    cases request
    · have ep : circuit.Ntor3Request.Plain.read_discriminant = 0#isize := rfl
      rw [ep, ec]; scalar_tac
    · have ep : circuit.Ntor3Request.CongestionControl.read_discriminant = 1#isize := rfl
      rw [ep, ec]; scalar_tac
    · exact absurd rfl hr
  simp only [circuit.Ntor3Request.Insts.CoreCmpPartialEqNtor3Request.eq, bind_ok]
  rw [ite_eq_right_iff.mpr (by intro h; exact absurd (by simpa using h) hne)]
  apply WP.spec_bind (AnonRpcTor.Proofs.OnionDesc.shake_squeeze_spec st m 0 _ hsq)
  rintro ⟨z', s2⟩ ⟨_, hs2⟩
  have h92 : (Std.Array.to_slice (Array.repeat 92#usize 0#u8)).length = 92 := by
    simp only [Slice.length, Std.Array.to_slice, Std.Array.repeat_val, List.length_replicate,
      Slice.from_val]
    rfl
  have hlen : s2.val.length = 92 := by
    have := congrArg List.length hs2
    simp only [nats, List.length_map, List.drop_zero, AnonRpcTor.Proofs.OnionDesc.shake_length]
      at this
    omega
  have hwv : ((Array.repeat 92#usize 0#u8).from_slice s2).val = s2.val := by
    unfold Std.Array.from_slice
    rw [dite_eq_left (by simpa using hlen)]
    simp [Std.Array.from_val]
  apply WP.spec_bind (tor1_layer_new_spec hcpu _)
  rintro ⟨l, _⟩ ⟨hl, _⟩
  simp only [fill_u8_bind]
  apply WP.spec_bind (push_spec self.crypt l hc)
  rintro ⟨r2, cc⟩ hpush
  simp only [h8, ite_true, hv, Option.isSome_none, Bool.false_eq_true, ite_false] at hpush
  obtain ⟨hr2, ht, hcg, hch, _, hvn, hw⟩ := hpush
  subst hr2
  simp only [uncurry_apply_pair, bind_ok, WP.spec_ok]
  refine ⟨trivial, trivial, l, ht, ?_, hcg, hch, hvn, hw⟩
  simp only at hl
  rw [hwv, hs2, h92, List.drop_zero] at hl
  exact hl

/-- `finish` of an ntor handshake keys a tor1 hop from the handshake's 92 octets of key material,
tor-spec's `HKDF-Expand(KEY_SEED, m_expand, 92)`: it pushes the layer tor1's KDF split makes of
them.

`cpuHasAes = true` is a fact of this build (aarch64 with the `aes` target feature, where
`available` is the constant `true`); were it false, AES-CTR's `new` would fail the Armv8 key
expansion's assert, as `Cgo.Host.prims` explains. -/
theorem finish_ntor (hcpu : aes_gcm.cpuHasAes = true) (self : circuit.Circuit)
    (reply : Slice Std.U8) (client : handshake.NtorClient) (k : List UInt8)
    (hp : self.pending = some (.Ntor client))
    (hk : AnonRpcTor.Spec.Ntor.clientFinish (Ntor.oct client.secret.val) (Ntor.oct client.relay.rsa_id.val)
      (Ntor.oct client.relay.onion_key.val) (Ntor.oct client.public.val) (Ntor.oct reply.val)
      92 = .ok k)
    (hc : Wf self.crypt) (h8 : hopsOf self.crypt < 8) (hv : self.crypt.virtual_hop = none) :
    circuit.Circuit.finish self reply ⦃ r => r.1 = .Ok (alloc.vec.Vec.new Std.U8) ∧
      r.2 = { self with crypt := r.2.crypt, pending := none } ∧
      ∃ layer : crypt.Tor1Layer, r.2.crypt.tor1.val = self.crypt.tor1.val ++ [layer] ∧
        LayerAt layer (AnonRpcTor.Spec.Tor1.layerOf sha1Hash ctrKeystream (k.map UInt8.toNat)).1 ∧
        r.2.crypt.cgo = self.crypt.cgo ∧ r.2.crypt.cgo_hops = self.crypt.cgo_hops ∧
        r.2.crypt.virtual_hop = none ∧ Wf r.2.crypt ⦄ := by
  unfold circuit.Circuit.finish
  rw [hp]
  simp only [core.option.Option.take, uncurry_apply_pair, core.option.Option.ok_or, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, lift, Std.Array.to_slice_mut]
  have h92 : (Std.Array.to_slice (Array.repeat 92#usize 0#u8)).length = 92 := by
    simp only [Slice.length, Std.Array.to_slice, Std.Array.repeat_val, List.length_replicate,
      Slice.from_val]
    rfl
  apply WP.spec_bind (AnonRpcTor.Proofs.NtorKdf.finish_spec client reply _)
  rintro ⟨r1, s1⟩ hM
  rw [h92, hk] at hM
  obtain ⟨hr1, hl1, ho⟩ := hM
  subst hr1
  simp only [uncurry_apply_pair, bind_ok]
  have hwv : ((Array.repeat 92#usize 0#u8).from_slice s1).val = s1.val := by
    unfold Std.Array.from_slice
    rw [dite_eq_left (by simp [Slice.length] at hl1 h92 ⊢; omega)]
    simp [Std.Array.from_val]
  apply WP.spec_bind (tor1_layer_new_spec hcpu _)
  rintro ⟨l, _⟩ ⟨hl, _⟩
  simp only [fill_u8_bind]
  apply WP.spec_bind (push_spec self.crypt l hc)
  rintro ⟨r2, cc⟩ hpush
  simp only [h8, ite_true, hv, Option.isSome_none, Bool.false_eq_true, ite_false] at hpush
  obtain ⟨hr2, ht, hcg, hch, _, hvn, hw⟩ := hpush
  subst hr2
  simp only [uncurry_apply_pair, bind_ok, WP.spec_ok]
  refine ⟨trivial, trivial, l, ht, ?_, hcg, hch, hvn, hw⟩
  simp only at hl
  rw [hwv] at hl
  have hn : nats s1.val = k.map UInt8.toNat := by
    rw [← ho]; simp [nats, Ntor.oct, Function.comp_def]
  rw [← hn]; exact hl

/-- `finish` of a CREATE_FAST handshake keys a tor1 hop from tor-spec's CREATE_FAST key material:
when the client's finish gives the 92 octets `k`, it pushes the layer tor1's KDF split makes of
them.

`cpuHasAes = true` is a fact of this build (aarch64 with the `aes` target feature, where
`available` is the constant `true`); were it false, AES-CTR's `new` would fail the Armv8 key
expansion's assert, as `Cgo.Host.prims` explains. -/
theorem finish_fast (hcpu : aes_gcm.cpuHasAes = true) (self : circuit.Circuit)
    (reply : Slice Std.U8) (client : handshake.FastClient) (k : List UInt8)
    (hp : self.pending = some (.Fast client))
    (hk : AnonRpcTor.Spec.Fast.clientFinish (Fast.oct client.entropy.val) (Fast.oct reply.val) 92 =
      .ok k)
    (hc : Wf self.crypt) (h8 : hopsOf self.crypt < 8) (hv : self.crypt.virtual_hop = none) :
    circuit.Circuit.finish self reply ⦃ r => r.1 = .Ok (alloc.vec.Vec.new Std.U8) ∧
      r.2 = { self with crypt := r.2.crypt, pending := none } ∧
      ∃ layer : crypt.Tor1Layer, r.2.crypt.tor1.val = self.crypt.tor1.val ++ [layer] ∧
        LayerAt layer (AnonRpcTor.Spec.Tor1.layerOf sha1Hash ctrKeystream (k.map UInt8.toNat)).1 ∧
        r.2.crypt.cgo = self.crypt.cgo ∧ r.2.crypt.cgo_hops = self.crypt.cgo_hops ∧
        r.2.crypt.virtual_hop = none ∧ Wf r.2.crypt ⦄ := by
  unfold circuit.Circuit.finish
  rw [hp]
  simp only [core.option.Option.take, uncurry_apply_pair, core.option.Option.ok_or, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, lift, Std.Array.to_slice_mut]
  have h92 : (Std.Array.to_slice (Array.repeat 92#usize 0#u8)).length = 92 := by
    simp only [Slice.length, Std.Array.to_slice, Std.Array.repeat_val, List.length_replicate,
      Slice.from_val]
    rfl
  apply WP.spec_bind (AnonRpcTor.Proofs.Fast.finish_spec client reply _ (by rw [h92]; scalar_tac))
  rintro ⟨r1, s1⟩ hM
  rw [h92, hk] at hM
  obtain ⟨hr1, hl1, ho⟩ := hM
  subst hr1
  simp only [uncurry_apply_pair, bind_ok]
  have hwv : ((Array.repeat 92#usize 0#u8).from_slice s1).val = s1.val := by
    unfold Std.Array.from_slice
    rw [dite_eq_left (by simp [Slice.length] at hl1 h92 ⊢; omega)]
    simp [Std.Array.from_val]
  apply WP.spec_bind (tor1_layer_new_spec hcpu _)
  rintro ⟨l, _⟩ ⟨hl, _⟩
  simp only [fill_u8_bind]
  apply WP.spec_bind (push_spec self.crypt l hc)
  rintro ⟨r2, cc⟩ hpush
  simp only [h8, ite_true, hv, Option.isSome_none, Bool.false_eq_true, ite_false] at hpush
  obtain ⟨hr2, ht, hcg, hch, _, hvn, hw⟩ := hpush
  subst hr2
  simp only [uncurry_apply_pair, bind_ok, WP.spec_ok]
  refine ⟨trivial, trivial, l, ht, ?_, hcg, hch, hvn, hw⟩
  simp only at hl
  rw [hwv] at hl
  have hn : nats s1.val = k.map UInt8.toNat := by
    rw [← ho]; simp [nats, Fast.oct, Function.comp_def]
  rw [← hn]; exact hl

end AnonRpcTor.Circuit
