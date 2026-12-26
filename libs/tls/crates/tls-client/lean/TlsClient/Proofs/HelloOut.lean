import TlsClient.Proofs.Back
import TlsClient.Proofs.Copy

/-!
# The ClientHello the client sends (RFC 9846 section 4.2.2)

`encode_hello` writes the specification's encoding of the ClientHello that the configuration, the
offer, the key shares and the cookie describe (`builtHello`), and records that message's offer.
-/

open Aeneas Aeneas.Std Result ControlFlow
open tls_client

namespace TlsClient.SessionP

open TlsClient.CodecP TlsClient.RecordP TlsClient.MessageP TlsClient.EncodeP TlsClient.ChecksP
  TlsClient.AgreeP

variable {P V H K E D : Type}

/-- The DNS name that "server_name" carries, if the server is named by one. -/
def dnsOf : client.ServerName → Option (Slice Std.U8)
  | .Dns n => some n
  | .Ip _ => none

/-- Section 4.2.2's ClientHello for this configuration, offer, key shares and cookie. -/
def builtHello (env : handshake.Env P V) (offer : handshake.OfferData)
    (shares : List Tls.Spec.KeyShareEntry) (cookie : Option ByteArray) : Tls.Spec.ClientHello :=
  { random := bs offer.random.val
    legacySessionId := bs offer.session_id.val
    cipherSuites := (offer.suites.val.take offer.n_suites.val).map (·.val)
    legacyCompressionMethods := Tls.Spec.u8 0
    extensions :=
      (match dnsOf env.server with
        | none => []
        | some s => [.serverNameList [⟨0, bs s.val⟩]]) ++
      [.supportedVersionsClient [0x0304],
        .supportedGroups ((offer.groups.val.take offer.n_groups.val).map (·.val)),
        .keyShareClient shares,
        .signatureAlgorithms (verify.OFFERED_SCHEMES.val.map (·.val))] ++
      (if env.config.alpn.val = [] then [] else [.alpn (env.config.alpn.val.map fun s => bs s.val)]) ++
      (match cookie with
        | none => []
        | some c => [.cookie c]) }

/-- The offer's lists lie within their arrays, and neither the suites nor the groups are empty. -/
structure OfferOk (o : handshake.OfferData) : Prop where
  suites : 1 ≤ o.n_suites.val ∧ o.n_suites.val ≤ 3
  groups : 1 ≤ o.n_groups.val ∧ o.n_groups.val ≤ 6
  shares : o.n_shares.val ≤ 3

/-- What `Client::new` checks of the configuration and the server's name. -/
structure EnvOk (env : handshake.Env P V) : Prop where
  serverName : ∀ n, env.server = .Dns n → 1 ≤ n.val.length ∧ n.val.length ≤ 255
  count : env.config.alpn.val.length ≤ 8
  alpn : ∀ s ∈ env.config.alpn.val, 1 ≤ s.val.length ∧ s.val.length ≤ 255

/-- The entries for the offer's shared groups and their public values. -/
def entriesOf (o : handshake.OfferData) (pubs : List ByteArray) : List Tls.Spec.KeyShareEntry :=
  List.zipWith (fun (g : Std.U16) p => ⟨g.val, p⟩) (o.share_groups.val.take o.n_shares.val) pubs

theorem entry_spec (pu : handshake.Publics) (hl : LensOk pu) (o : handshake.OfferData)
    (i : Std.Usize) (hi : i.val < 3) :
    handshake.Publics.entry pu o i ⦃ k => k.group = o.share_groups.val[i.val]! ∧
      k.key_exchange.val = (pu.bytes.val[i.val]!).val.take (pu.lens.val[i.val]!).val ∧
      k.key_exchange.val.length ≤ 1665 ⦄ := by
  have h3 : (3#usize).val = 3 := by simp
  have h1665 : (1665#usize).val = 1665 := by simp
  have g1 := o.share_groups.property
  have g2 := pu.bytes.property
  have g3 := pu.lens.property
  have hli := hl i.val hi
  unfold handshake.Publics.entry
  step as ⟨i1, hi1⟩
  step as ⟨a, ha⟩
  step as ⟨i2, hi2⟩
  rw [getElem!_pos _ _ (by omega)] at hli
  have hal : a.val.length = 1665 := by rw [a.property]; exact h1665
  step as ⟨s, hs⟩
  rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)]
  rw [← hi1, ← ha, ← hi2]
  have hs' : s.val = a.val.take i2.val := by rw [hs]; simp [List.slice]
  refine ⟨rfl, hs', ?_⟩
  rw [hs', List.length_take]; omega

theorem sumLen_le {T : Type} (len : T → Nat) (b : Nat) : ∀ (l : List T), (∀ x ∈ l, len x ≤ b) →
    sumLen len l ≤ b * l.length
  | [], _ => by simp [sumLen]
  | x :: xs, h => by
    have h1 := h x (by simp)
    have h2 := sumLen_le len b xs (fun y hy => h y (by simp [hy]))
    simp only [sumLen, List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢
    rw [Nat.mul_succ]; omega

/-- The first `n` of the three entries are the offer's, with the public values. -/
theorem entries_eq {o : handshake.OfferData} {pu : handshake.Publics} {pubs : List ByteArray}
    (hp : PubsAt pu pubs) (hn : pubs.length = o.n_shares.val) {k : Nat → messages.KeyShareEntry}
    (hk : ∀ i, i < 3 → (k i).group = o.share_groups.val[i]! ∧
      (k i).key_exchange.val = (pu.bytes.val[i]!).val.take (pu.lens.val[i]!).val) :
    (([k 0, k 1, k 2] : List _).take o.n_shares.val).map shareOf = entriesOf o pubs ∧
      (([k 0, k 1, k 2] : List _).take o.n_shares.val).map (fun k => bs k.key_exchange.val) = pubs := by
  have h3 : (3#usize).val = 3 := by simp
  have g1 := o.share_groups.property
  have hl := hp.2.1
  have e : ∀ i, i < pubs.length → ([k 0, k 1, k 2] : List _)[i]? = some (k i) := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  have hpub : ∀ i (hi : i < pubs.length), bs (k i).key_exchange.val = pubs[i] := by
    intro i hi
    rw [(hk i (by omega)).2, (hp.2.2 i hi).2]
  constructor
  · apply List.ext_getElem?
    intro i
    by_cases hi : i < pubs.length
    · rw [List.getElem?_map, List.getElem?_take_of_lt (by omega), e i hi]
      unfold entriesOf
      rw [List.getElem?_zipWith, List.getElem?_take_of_lt (by omega),
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi]
      simp only [Option.map_some, shareOf, hpub i hi, (hk i (by omega)).1]
      rw [getElem!_pos _ _ (by omega)]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp [entriesOf]; omega)]
  · apply List.ext_getElem?
    intro i
    by_cases hi : i < pubs.length
    · rw [List.getElem?_map, List.getElem?_take_of_lt (by omega), e i hi,
        List.getElem?_eq_getElem hi]
      simp only [Option.map_some, hpub i hi]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-- Where the key shares' values sit in a sent ClientHello. -/
def SharesIn (ch : List Std.U8) (at_ : Nat) (pubs : List ByteArray) : Prop :=
  ∃ ks : List messages.KeyShareEntry, ks.map (fun k => bs k.key_exchange.val) = pubs ∧
    (∀ k ∈ ks, k.key_exchange.val.length ≤ 1665) ∧
    ∃ q s post, encAll shareE ks = .ok s ∧ bs ch = q ++ s ++ post ∧ q.size = at_

/-- The offer recorded in `o` is `hello`'s. -/
def Offers (o : handshake.OfferData) (hello : Tls.Spec.ClientHello) : Prop :=
  ∃ c, handshake.OfferData.offer o = ok c ∧ offerOf c = Tls.Spec.Offer.ofClientHello hello

theorem entries_groups {o : handshake.OfferData} {pubs : List ByteArray}
    (hn : pubs.length = o.n_shares.val) (h3 : o.n_shares.val ≤ 3) :
    (entriesOf o pubs).map (·.group) =
      (o.share_groups.val.take o.n_shares.val).map (·.val) := by
  have h := o.share_groups.property
  have h3' : (3#usize).val = 3 := by simp
  unfold entriesOf
  rw [List.map_zipWith]
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_zipWith, List.getElem?_map]
  by_cases hi : i < pubs.length
  · rw [List.getElem?_eq_getElem hi, List.getElem?_take_of_lt (by omega),
      List.getElem?_eq_getElem (by omega)]
    rfl
  · rw [List.getElem?_eq_none (show pubs.length ≤ i by omega),
      List.getElem?_eq_none (by simp; omega)]
    rfl

/-- The offer of the ClientHello built. -/
theorem built_offer (env : handshake.Env P V) (o : handshake.OfferData)
    (es : List Tls.Spec.KeyShareEntry) (cookie : Option ByteArray) :
    Tls.Spec.Offer.ofClientHello (builtHello env o es cookie) =
      { legacySessionId := bs o.session_id.val
        cipherSuites := (o.suites.val.take o.n_suites.val).map (·.val)
        versions := [0x0304]
        supportedGroups := (o.groups.val.take o.n_groups.val).map (·.val)
        keyShareGroups := es.map (·.group)
        pskCount := 0
        pskModes := []
        extensionTypes := (builtHello env o es cookie).extensions.map (·.type) } := by
  unfold builtHello
  cases dnsOf env.server <;> cases cookie <;> by_cases ha : env.config.alpn.val = [] <;>
    simp only [ha, ite_true, ite_false] <;> rfl

theorem offers_spec {env : handshake.Env P V} {o : handshake.OfferData} (ho : OfferOk o)
    {pubs : List ByteArray} (hn : pubs.length = o.n_shares.val) {cookie : Option ByteArray}
    {ext : Array Std.U16 7#usize} {n : Std.Usize} (h7 : n.val ≤ 7)
    (he : (ext.val.take n.val).map (·.val) =
      (builtHello env o (entriesOf o pubs) cookie).extensions.map (·.type)) :
    Offers { o with extensions := ext, n_extensions := n }
      (builtHello env o (entriesOf o pubs) cookie) := by
  have h3 : (3#usize).val = 3 := by simp
  have h6 : (6#usize).val = 6 := by simp
  have h7' : (7#usize).val = 7 := by simp
  obtain ⟨n1, n2⟩ := ho.suites
  obtain ⟨n3, n4⟩ := ho.groups
  have n5 := ho.shares
  apply ok_of_spec
  rw [built_offer, entries_groups hn n5, ← he]
  unfold handshake.OfferData.offer
  simp only [lift, bind_ok]
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  step as ⟨s3, hs3⟩
  step as ⟨s4, hs4⟩
  unfold offerOf nats
  simp only [hs1, hs2, hs3, hs4, List.slice]
  simp [messages.TLS13, Std.Array.empty, Array.make]

theorem encode_hello_spec {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D} {env : handshake.Env P V} (henv : EnvOk env)
    (o : handshake.OfferData) (ho : OfferOk o) (pu : handshake.Publics) {pubs : List ByteArray}
    (hp : PubsAt pu pubs) (hn : pubs.length = o.n_shares.val) (hne : ∀ p ∈ pubs, 1 ≤ p.size)
    (cookie : Option (Slice Std.U8))
    (hc : ∀ c, cookie = some c → 1 ≤ c.val.length ∧ c.val.length < 65536) :
    handshake.encode_hello inst vinst env o pu cookie ⦃ x => match x.1 with
      | .Ok (ch, at_) =>
          Tls.Spec.encodeClientHello (builtHello env o (entriesOf o pubs)
            (cookie.map fun c => bs c.val)) = .ok (bs ch.val) ∧
          (∃ ext n, x.2 = { o with extensions := ext, n_extensions := n }) ∧
          Offers x.2 (builtHello env o (entriesOf o pubs) (cookie.map fun c => bs c.val)) ∧
          SharesIn ch.val at_.val pubs
      | .Err e => e = .Config ∧ ∀ c, Tls.Spec.encodeClientHello (builtHello env o (entriesOf o pubs)
          (cookie.map fun c => bs c.val)) ≠ .ok c ⦄ := by
  have h3 : (3#usize).val = 3 := by simp
  have h6 : (6#usize).val = 6 := by simp
  have z0 : (0#usize).val = 0 := by simp
  have z1 : (1#usize).val = 1 := by simp
  have z2 : (2#usize).val = 2 := by simp
  obtain ⟨n1, n2⟩ := ho.suites
  obtain ⟨n3, n4⟩ := ho.groups
  have n5 := ho.shares
  unfold handshake.encode_hello
  step with entry_spec pu hp.1 o 0#usize (by omega) as ⟨k0, a0, b0, c0⟩
  step with entry_spec pu hp.1 o 1#usize (by omega) as ⟨k1, a1, b1, c1⟩
  step with entry_spec pu hp.1 o 2#usize (by omega) as ⟨k2, a2, b2, c2⟩
  step as ⟨s, hs⟩
  have hdns : client.ServerName.dns env.server = ok (dnsOf env.server) := by
    unfold client.ServerName.dns dnsOf; cases env.server <;> rfl
  rw [hdns]; simp only [bind_ok]
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  simp only [lift, bind_ok]
  generalize hf : messages.ClientHelloFields.mk o.random o.session_id s (dnsOf env.server) s1 s2
    (Array.to_slice verify.OFFERED_SCHEMES) env.config.alpn cookie = f
  have g1 : s.val = o.suites.val.take o.n_suites.val := by rw [hs]; simp [List.slice]
  have g2 : s1.val = o.groups.val.take o.n_groups.val := by rw [hs1]; simp [List.slice]
  have g3 : s2.val = ([k0, k1, k2] : List _).take o.n_shares.val := by
    rw [hs2]; simp [List.slice, Array.make]
  have l1 : s.val.length = o.n_suites.val := by
    rw [g1, List.length_take, o.suites.property, h3]; omega
  have l2 : s1.val.length = o.n_groups.val := by
    rw [g2, List.length_take, o.groups.property, h6]; omega
  have hsv : (Array.to_slice verify.OFFERED_SCHEMES).val = verify.OFFERED_SCHEMES.val := by simp
  have hsch : verify.OFFERED_SCHEMES.val.length = 12 := by
    rw [verify.OFFERED_SCHEMES.property]; simp
  let k : Nat → messages.KeyShareEntry := fun i => if i = 0 then k0 else if i = 1 then k1 else k2
  obtain ⟨q1, q2⟩ := entries_eq (o := o) hp hn (k := k) (by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact ⟨a0, b0⟩
    · exact ⟨a1, b1⟩
    · exact ⟨a2, b2⟩)
  have q1 : s2.val.map shareOf = entriesOf o pubs := by rw [g3]; exact q1
  have q2 : s2.val.map (fun k => bs k.key_exchange.val) = pubs := by rw [g3]; exact q2
  have hks : ∀ x ∈ s2.val, x.key_exchange.val.length ≤ 1665 := by
    intro x hx
    rw [g3] at hx
    have := List.mem_of_mem_take hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl <;> assumption
  have l3 : s2.val.length = o.n_shares.val := by rw [← hn, ← q2, List.length_map]
  have hhello : helloOf f = builtHello env o (entriesOf o pubs) (cookie.map fun c => bs c.val) := by
    subst hf
    unfold helloOf extensionsOf builtHello
    simp only [g1, g2, q1, hsv]
    cases cookie <;> rfl
  have hfl : Floors f := by
    subst hf
    refine ⟨by show 1 ≤ s.val.length; omega, ?_, by show 1 ≤ s1.val.length; omega, ?_, ?_, ?_, ?_⟩
    · intro n hn'
      have hn' : dnsOf env.server = some n := hn'
      unfold dnsOf at hn'
      split at hn'
      · rename_i m hm; cases hn'; exact (henv.serverName n hm).1
      · cases hn'
    · intro x hx
      have := hne (bs x.key_exchange.val) (by rw [← q2]; exact List.mem_map_of_mem hx)
      simpa using this
    · show 1 ≤ (Array.to_slice verify.OFFERED_SCHEMES).val.length; rw [hsv]; omega
    · intro x hx; exact (henv.alpn x hx).1
    · intro c hc'; exact (hc c hc').1
  have hroom : roomOf f ≤ 100000 := by
    subst hf
    unfold roomOf
    have r1 := sumLen_le (fun _ : Std.U16 => 2) 2 s.val (fun _ _ => le_refl _)
    have r2 := sumLen_le (fun _ : Std.U16 => 2) 2 s1.val (fun _ _ => le_refl _)
    have r3 := sumLen_le (fun k : messages.KeyShareEntry => 4 + k.key_exchange.length) 1669 s2.val
      (fun x hx => by have := hks x hx; simp only [Slice.length]; omega)
    have r4 := sumLen_le (fun _ : Std.U16 => 2) 2 verify.OFFERED_SCHEMES.val (fun _ _ => le_refl _)
    have r5 := sumLen_le (fun s : Slice Std.U8 => 1 + s.length) 256 env.config.alpn.val
      (fun x hx => by have := (henv.alpn x hx).2; simp only [Slice.length]; omega)
    have r6 : optLen (dnsOf env.server) ≤ 255 := by
      unfold dnsOf
      cases hsv : env.server with
      | Dns n => exact (henv.serverName n hsv).2
      | Ip n => simp [optLen]
    have r7 : optLen cookie ≤ 65535 := by
      cases hck : cookie with
      | none => simp [optLen]
      | some c => have := (hc c hck).2; simp only [optLen, Slice.length]; omega
    have := henv.count
    have r4' : sumLen (fun _ : Std.U16 => 2) (Array.to_slice verify.OFFERED_SCHEMES).val ≤
        2 * verify.OFFERED_SCHEMES.val.length := by rw [hsv]; exact r4
    dsimp only
    omega
  step with offered_spec f as ⟨ext, next, hx1, hx2⟩
  step with EncodeP.room_spec f (by have : 100000 ≤ Usize.max := by scalar_tac
                                    omega) as ⟨n, hroomn⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 n as ⟨buf, hbuf⟩
  simp only [alloc.vec.Vec.deref_mut, codec.Writer.new, bind_ok, uncurry_apply_pair]
  have hbl : buf.slice.val = List.replicate n.val 0#u8 := hbuf
  have hWW : WWf { out := buf.slice, len := 0#usize } := by unfold WWf; simp
  obtain ⟨x, hx, hE, hat⟩ := ok_of_spec (encode_client_hello_spec _ f hWW)
  have hback := client_hello_back _ f x hx
  rw [hx]
  obtain ⟨r, w1, b⟩ := x
  simp only [bind_ok, uncurry_apply_pair]
  cases r with
  | Err e =>
    simp only [WP.spec_ok]
    refine ⟨trivial, fun c hc => ?_⟩
    rw [← hhello] at hc
    have hr := hE c (hello_inv hc)
    have hre := room_enough (hello_inv hc)
    have hroom0 : room { out := buf.slice, len := 0#usize } = roomOf f := by
      unfold room; simp [hbl, hroomn]
    omega
  | Ok a =>
    obtain ⟨e, he, hst⟩ := hE
    obtain ⟨m, hm, ham⟩ := hat a rfl
    simp only [codec.Writer.impl.len, alloc.vec.Vec.truncate, bind_ok, WP.spec_ok]
    have hch : bs (w1.out.val.take w1.len.val) = e := by
      have := hst.held
      simp only [wr, z0, List.take_zero, bs_nil, ByteArray.empty_append] at this
      exact this
    have hb : (b w1).out = w1.out := hback w1
    obtain ⟨q, t, post, ht, hqt, hq⟩ := shares_slice he hm
    have hval : (alloc.vec.Vec.from (List.take w1.len.val (b w1).out.val) (by
        have := (b w1).out.property; simp only [List.length_take]; omega)).val =
        w1.out.val.take w1.len.val := by rw [alloc.vec.Vec.from_val, hb]
    refine ⟨?_, ⟨ext, next, rfl⟩, ?_, ?_⟩
    · rw [← hhello, hello_fwd hfl he, ← hch]
      exact congrArg (fun l => Except.ok (bs l)) hval.symm
    · exact offers_spec ho hn hx1 (by rw [← hhello]; exact hx2)
    · refine ⟨s2.val, q2, hks, q, t, post, ?_, ?_, ?_⟩
      · subst hf; exact ht
      · rw [← hqt, ← hch]; exact congrArg bs hval
      · rw [hq, ham]; simp

end TlsClient.SessionP
