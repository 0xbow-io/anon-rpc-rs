import TlsClient.Proofs.DualHello
import TlsClient.Proofs.HelloOut
import TlsClient.Proofs.Offer12
import TlsClient.Proofs.DualSim

/-!
# The dual client's ClientHello

`versions::dual::encode` writes `dualHelloOf` of the fields `handshake::resume::fields` builds, and
records the TLS 1.3 offer of `helloOf` of the same fields. `offer_sim` relates the two offers:
the dual one is the TLS 1.3 one with the TLS 1.2 suites, TLS 1.2 and extensions 11 and 23 added.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.DualP

open TlsClient.EncodeP TlsClient.SessionP

variable {P V H K E D : Type}

/-- The fields `handshake::resume::fields` builds. -/
structure FieldsOf (env : handshake.Env P V) (o : handshake.OfferData)
    (ks : Slice messages.KeyShareEntry) (cookie : Option (Slice Std.U8))
    (f : messages.ClientHelloFields) : Prop where
  random : f.random = o.random
  sid : f.session_id = o.session_id
  suites : f.cipher_suites.val = o.suites.val.take o.n_suites.val
  server : f.server_name = dnsOf env.server
  groups : f.groups.val = o.groups.val.take o.n_groups.val
  shares : f.key_shares = ks
  schemes : f.signature_schemes = Array.to_slice verify.OFFERED_SCHEMES
  alpn : f.alpn = env.config.alpn
  cookie : f.cookie = cookie

theorem fields_spec (inst : provider.Provider P H K E D) (env : handshake.Env P V)
    (o : handshake.OfferData) (ho : OfferOk o) (ks : Slice messages.KeyShareEntry)
    (cookie : Option (Slice Std.U8)) :
    handshake.resume.fields inst env o ks cookie ⦃ f => FieldsOf env o ks cookie f ⦄ := by
  have h3 : (3#usize).val = 3 := by simp
  have h6 : (6#usize).val = 6 := by simp
  obtain ⟨n1, n2⟩ := ho.suites
  obtain ⟨n3, n4⟩ := ho.groups
  have hdns : client.ServerName.dns env.server = ok (dnsOf env.server) := by
    unfold client.ServerName.dns dnsOf; cases env.server <;> rfl
  have g1 := o.suites.property
  have g2 := o.groups.property
  unfold handshake.resume.fields
  simp only [hdns, bind_ok]
  step as ⟨s, hs⟩
  step with PrfP.get_range_to_spec s o.n_suites (by rw [hs]; simp [Slice.length]; scalar_tac)
    as ⟨op, t, hop, ht1, _⟩
  simp only [hop, core.option.Option.unwrap_or_default, bind_ok]
  step as ⟨s2, hs2⟩
  step with PrfP.get_range_to_spec s2 o.n_groups (by rw [hs2]; simp [Slice.length]; scalar_tac)
    as ⟨op2, t2, hop2, ht2, _⟩
  simp only [hop2, core.option.Option.unwrap_or_default, bind_ok]
  step as ⟨s4, hs4⟩
  exact ⟨rfl, rfl, by rw [ht1, hs]; simp, rfl, by rw [ht2, hs2]; simp, rfl, by rw [hs4], rfl, rfl⟩

/-- The TLS 1.3 hello of the fields. -/
theorem hello_built {env : handshake.Env P V} {o : handshake.OfferData}
    {ks : Slice messages.KeyShareEntry} {cookie : Option (Slice Std.U8)}
    {f : messages.ClientHelloFields} (hf : FieldsOf env o ks cookie f) :
    helloOf f = builtHello env o (ks.val.map shareOf) (cookie.map fun c => bs c.val) := by
  unfold helloOf extensionsOf builtHello
  rw [hf.random, hf.sid, hf.suites, hf.server, hf.groups, hf.shares, hf.schemes, hf.alpn, hf.cookie]
  cases cookie <;> simp <;> cases dnsOf env.server <;> rfl

theorem offer_13 (f : messages.ClientHelloFields) :
    Tls.Spec.Offer.ofClientHello (helloOf f) =
      { legacySessionId := bs f.session_id.val
        cipherSuites := f.cipher_suites.val.map (·.val)
        versions := [0x0304]
        supportedGroups := f.groups.val.map (·.val)
        keyShareGroups := (f.key_shares.val.map shareOf).map (·.group)
        pskCount := 0
        pskModes := []
        extensionTypes := (extensionsOf f).map (·.type) } := by
  unfold helloOf extensionsOf
  cases f.server_name <;> cases f.cookie <;> by_cases ha : f.alpn.val = [] <;>
    simp only [ha, ite_true, ite_false] <;> rfl

theorem offer_dual (f : messages.ClientHelloFields) (s12 : Slice Std.U16) :
    Tls.Spec.Offer.ofClientHello (dualHelloOf f s12) =
      { legacySessionId := bs f.session_id.val
        cipherSuites := f.cipher_suites.val.map (·.val) ++ s12.val.map (·.val) ++ [0x00ff]
        versions := [0x0304, 0x0303]
        supportedGroups := f.groups.val.map (·.val)
        keyShareGroups := (f.key_shares.val.map shareOf).map (·.group)
        pskCount := 0
        pskModes := []
        extensionTypes := (dualExtensionsOf f).map (·.type) } := by
  unfold dualHelloOf dualExtensionsOf
  cases f.server_name <;> cases f.cookie <;> by_cases ha : f.alpn.val = [] <;>
    simp only [ha, ite_true, ite_false] <;> rfl

theorem types_13 (f : messages.ClientHelloFields) (t : Nat) :
    t ∈ (extensionsOf f).map (·.type) ↔
      t ∈ (dualExtensionsOf f).map (·.type) ∧ t ≠ 11 ∧ t ≠ 23 := by
  unfold extensionsOf dualExtensionsOf
  cases f.server_name <;> cases f.cookie <;> by_cases ha : f.alpn.val = [] <;>
    simp only [ha, ite_true, ite_false] <;>
    simp [Tls.Spec.ExtensionValue.type, Tls.Spec.ExtensionType.serverName,
      Tls.Spec.ExtensionType.supportedVersions, Tls.Spec.ExtensionType.supportedGroups,
      Tls.Spec.ExtensionType.keyShare, Tls.Spec.ExtensionType.signatureAlgorithms,
      Tls.Spec.ExtensionType.alpn, Tls.Spec.ExtensionType.cookie] <;> omega

theorem code12_none {x : Nat} (hx : x ∈ Hello12P.codes12 ∨ x = 0x00ff) :
    Tls.Spec.CipherSuite.ofCode? x = none := by
  simp only [Hello12P.codes12, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> rfl

/-- The dual offer is the TLS 1.3 offer with TLS 1.2's suites, version and extensions. -/
theorem offer_sim (f : messages.ClientHelloFields) (s12 : Slice Std.U16)
    (h12 : ∀ x ∈ s12.val, x.val ∈ Hello12P.codes12) :
    OfferSim (Tls.Spec.Offer.ofClientHello (helloOf f))
      (Tls.Spec.Offer.ofClientHello (dualHelloOf f s12)) := by
  rw [offer_13, offer_dual]
  refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro x hx; simp only [List.mem_append]; exact Or.inl (Or.inl hx)
  · intro x hx hn
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx hn
    apply code12_none
    rcases hx with (hx | ⟨y, hy, rfl⟩) | rfl
    · exact absurd hx (by simpa using hn)
    · exact Or.inl (h12 y hy)
    · exact Or.inr rfl
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    unfold Tls.Spec.tls13 at hv
    omega
  · intro t ht; exact ((types_13 f t).mp ht).1
  · intro t ht hn
    by_contra hc
    push_neg at hc
    exact hn ((types_13 f t).mpr ⟨ht, hc⟩)

/-- `offers_spec` for any key share entries with the offer's groups. -/
theorem offers_es {env : handshake.Env P V} {o : handshake.OfferData} (ho : OfferOk o)
    {es : List Tls.Spec.KeyShareEntry}
    (hes : es.map (·.group) = (o.share_groups.val.take o.n_shares.val).map (·.val))
    {cookie : Option ByteArray} {ext : Array Std.U16 7#usize} {n : Std.Usize} (h7 : n.val ≤ 7)
    (he : (ext.val.take n.val).map (·.val) = (builtHello env o es cookie).extensions.map (·.type)) :
    Offers { o with extensions := ext, n_extensions := n } (builtHello env o es cookie) := by
  have h3 : (3#usize).val = 3 := by simp
  have h6 : (6#usize).val = 6 := by simp
  have h7' : (7#usize).val = 7 := by simp
  obtain ⟨n1, n2⟩ := ho.suites
  obtain ⟨n3, n4⟩ := ho.groups
  have n5 := ho.shares
  apply ChecksP.ok_of_spec
  rw [built_offer, hes, ← he]
  unfold handshake.OfferData.offer
  simp only [lift, bind_ok]
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  step as ⟨s3, hs3⟩
  step as ⟨s4, hs4⟩
  unfold ChecksP.offerOf ChecksP.nats
  simp only [hs1, hs2, hs3, hs4, List.slice]
  simp [messages.TLS13, Std.Array.empty, Array.make]

/-- What `versions::dual::encode` gives: the dual ClientHello of the fields, with the TLS 1.3
offer of the same fields recorded. -/
def DualEnc (env : handshake.Env P V) (o : handshake.OfferData) (ks : Slice messages.KeyShareEntry)
    (s12 : Slice Std.U16) (cookie : Option (Slice Std.U8))
    (x : core.result.Result (alloc.vec.Vec Std.U8) error.Error × handshake.OfferData) : Prop :=
  match x.1 with
  | .Ok ch => ∃ f, FieldsOf env o ks cookie f ∧
      Tls.Spec.encodeClientHello (dualHelloOf f s12) = .ok (bs ch.val) ∧
      (∃ ext n, x.2 = { o with extensions := ext, n_extensions := n }) ∧ Offers x.2 (helloOf f)
  | .Err e => e = .Config ∧ ∃ f, FieldsOf env o ks cookie f ∧
      ∀ c, Tls.Spec.encodeClientHello (dualHelloOf f s12) ≠ .ok c

theorem dual_enc_spec (inst : provider.Provider P H K E D) {env : handshake.Env P V}
    (henv : EnvOk env) (o : handshake.OfferData) (ho : OfferOk o)
    (ks : Slice messages.KeyShareEntry)
    (hks : ∀ k ∈ ks.val, 1 ≤ k.key_exchange.val.length ∧ k.key_exchange.val.length ≤ 1665)
    (hk3 : ks.val.length ≤ 3)
    (hkg : (ks.val.map shareOf).map (·.group) = (o.share_groups.val.take o.n_shares.val).map (·.val))
    (s12 : Slice Std.U16) (h12 : s12.length ≤ 6) (cookie : Option (Slice Std.U8))
    (hc : ∀ c, cookie = some c → 1 ≤ c.val.length ∧ c.val.length < 65536) :
    versions.dual.encode inst env o ks s12 cookie ⦃ x => DualEnc env o ks s12 cookie x ⦄ := by
  obtain ⟨n1, n2⟩ := ho.suites
  obtain ⟨n3, n4⟩ := ho.groups
  have h3 : (3#usize).val = 3 := by simp
  have h6 : (6#usize).val = 6 := by simp
  unfold versions.dual.encode
  step with fields_spec inst env o ho ks cookie as ⟨f, hf⟩
  have hsv : (Array.to_slice verify.OFFERED_SCHEMES).val = verify.OFFERED_SCHEMES.val := by simp
  have hsch : verify.OFFERED_SCHEMES.val.length = 12 := by
    rw [verify.OFFERED_SCHEMES.property]; simp
  have l1 : f.cipher_suites.val.length = o.n_suites.val := by
    rw [hf.suites, List.length_take, o.suites.property, h3]; omega
  have l2 : f.groups.val.length = o.n_groups.val := by
    rw [hf.groups, List.length_take, o.groups.property, h6]; omega
  have hfl : Floors f := by
    refine ⟨by omega, ?_, by omega, ?_, ?_, ?_, ?_⟩
    · intro n hn'
      rw [hf.server] at hn'
      unfold dnsOf at hn'
      split at hn'
      · rename_i m hm; cases hn'; exact (henv.serverName n hm).1
      · cases hn'
    · intro x hx; rw [hf.shares] at hx; exact (hks x hx).1
    · rw [hf.schemes, hsv]; omega
    · intro x hx; rw [hf.alpn] at hx; exact (henv.alpn x hx).1
    · intro c hc'; rw [hf.cookie] at hc'; exact (hc c hc').1
  have hroom : roomOf f ≤ 100000 := by
    unfold roomOf
    have r1 := sumLen_le (fun _ : Std.U16 => 2) 2 f.cipher_suites.val (fun _ _ => le_refl _)
    have r2 := sumLen_le (fun _ : Std.U16 => 2) 2 f.groups.val (fun _ _ => le_refl _)
    have r3 := sumLen_le (fun k : messages.KeyShareEntry => 4 + k.key_exchange.length) 1669
      f.key_shares.val (fun x hx => by
        rw [hf.shares] at hx; have := (hks x hx).2; simp only [Slice.length]; omega)
    have r4 := sumLen_le (fun _ : Std.U16 => 2) 2 f.signature_schemes.val (fun _ _ => le_refl _)
    have r5 := sumLen_le (fun s : Slice Std.U8 => 1 + s.length) 256 f.alpn.val
      (fun x hx => by rw [hf.alpn] at hx; have := (henv.alpn x hx).2; simp only [Slice.length]; omega)
    have r6 : optLen f.server_name ≤ 255 := by
      rw [hf.server]
      unfold dnsOf
      cases hsv : env.server with
      | Dns n => exact (henv.serverName n hsv).2
      | Ip n => simp [optLen]
    have r7 : optLen f.cookie ≤ 65535 := by
      rw [hf.cookie]
      cases hck : cookie with
      | none => simp [optLen]
      | some c => have := (hc c hck).2; simp only [optLen, Slice.length]; omega
    have := henv.count
    have k1 : f.key_shares.val.length ≤ 3 := by rw [hf.shares]; exact hk3
    have k2 : f.signature_schemes.val.length = 12 := by rw [hf.schemes, hsv, hsch]
    have k3 : f.alpn.val.length ≤ 8 := by rw [hf.alpn]; exact this
    omega
  step with dual_encode_spec f s12 hfl hroom h12 as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp only [MessageP.branch_err, bind_ok, MessageP.residual_err, WP.spec_ok, DualEnc]
    exact ⟨hr.1, f, hf, hr.2⟩
  | Ok ch =>
    simp only [MessageP.branch_ok, bind_ok]
    unfold handshake.resume.note_extensions
    have hos := offered_spec f
    obtain ⟨a, hoe, hx⟩ := ChecksP.ok_of_spec hos
    obtain ⟨ext, n⟩ := a
    obtain ⟨hx1, hx2⟩ := hx
    rw [hoe]
    simp only [bind_ok, uncurry_apply_pair, WP.spec_ok, DualEnc]
    refine ⟨f, hf, hr, ⟨ext, n, rfl⟩, ?_⟩
    rw [hello_built hf]
    exact offers_es ho (by rw [List.map_map]; rw [List.map_map] at hkg; exact hkg) hx1
      (by rw [← hello_built hf]; exact hx2)

end TlsClient.DualP
