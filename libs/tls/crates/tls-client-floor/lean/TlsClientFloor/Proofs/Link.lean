import TlsClientFloor.Proofs.Dual12
import TlsClient.Proofs.LinkHeld

/-!
# The link client over the floor

`LinkClient::new` over `Floor<E>`, with any authenticator that meets the laws `auth_law` and
`auth_law12` state for its server authentication. The floor meets every other law that
tls-client's link theorems take (`link_laws`, `link_laws12`), so `shipped_link` is
`link_connected` for this client: once connected, the session is authenticated by RFC 8446 or by
RFC 5246 under that authentication. Until then the caller has read no application data.

The link client's own authenticator, `LinkVerifier`, records the leaf's digest in a `Cell`, which
Aeneas's pure model can't carry, so it stays out of the extraction and its laws are premises here.
-/

open Aeneas Aeneas.Std Result
open tls_client_floor

namespace TlsClientFloor

open TlsClient TlsClient.SessionP TlsClient.Msgs12P TlsClient.Ccs12P TlsClient.DualP
  TlsClient.LinkP

/-- The specification's configuration for a link client: server authentication `auth`, no
application protocols, and the link ClientHello's signature schemes. -/
def linkSpec {Pk : Type} (auth : Tls.Spec.Authentication Pk) : Tls.Spec.ClientConfig Pk where
  auth := auth
  alpn := []
  signatureAlgorithms := _root_.tls_client.link.hello.SCHEMES.val.map (·.val)

section
variable {E V Pk : Type} {e : Entropy E} {p : Floor E}
  {vinst : _root_.tls_client.verify.Authenticator V (Floor E) hash.Hash record.Key kex.EcdhKey
    kex.KemKey}
  {config : _root_.tls_client.link.LinkConfig V} {server_name : Slice Std.U8}
  {auth : Tls.Spec.Authentication Pk} {rel : x509_verify.signature.PublicKey → Pk → Prop}

/-- Every law the link client's TLS 1.3 path needs, from the floor's primitives and the
authenticator's law. -/
theorem link_laws (hf : EntropyLaw e p.entropy)
    (ha : AuthLaw (floor e) vinst (linkEnvOf p config server_name) auth rel)
    (henv : EnvOk (linkEnvOf p config server_name)) :
    Laws (floor e) vinst HashAbs (linkEnvOf p config server_name) (linkSpec auth) where
  envOk := henv
  hmac := hmac_law e p
  hash := hash_law e p
  key := key_law e p
  gen := gen_law e p hf
  auth := ⟨rel, ha⟩
  alpn := by simp [linkSpec, alpnList, linkEnvOf, linkEnv, linkConfigOf, Std.Array.empty,
    Array.to_slice]
  schemes := by simp [linkSpec, linkEnvOf, linkEnv, Array.to_slice]

/-- Every law the link client's TLS 1.2 path needs, for each 1.2 offer. -/
theorem link_laws12 (hf : EntropyLaw e p.entropy) (hdit : DitHolds)
    (ha12 : Ske12P.AuthLaw12 (floor e) vinst (linkEnvOf p config server_name) auth rel)
    (o : _root_.tls_client.tls12.handshake.Offer12) (f : List Std.U8) :
    Laws12 (floorPrf e) vinst (linkEnvOf p config server_name) HashAbs
      (cfg12Of auth (linkConfigOf config).alpn o f) rel := by
  refine ⟨hdit, hash_law e p, gen_law e p hf, ?_, prf_law e p, key_law12 e p⟩
  exact ha12

/-- `LinkClient::new` over `Floor<E>`: the link client, which keeps the name and has queued the
link ClientHello, or an error of the configuration or of the floor. -/
theorem link_begun (hf : EntropyLaw e p.entropy)
    (ha : AuthLaw (floor e) vinst (linkEnvOf p config server_name) auth rel)
    (ha12 : Ske12P.AuthLaw12 (floor e) vinst (linkEnvOf p config server_name) auth rel)
    (hguard : VersionsP.DitReturns) (hdit : DitHolds) :
    _root_.tls_client.link.LinkClient.new (floorPrf e) vinst p config server_name
      ⦃ r => match r with
        | .Ok x => x.provider = p ∧ x.config = linkConfigOf config ∧
            x.name.val.take x.name_len.val = server_name.val ∧
            LinkBegun (floorPrf e) vinst HashAbs (linkSpec auth) auth rel x
        | .Err err => LocalErr err ⦄ := by
  have law := link_laws (config := config) (server_name := server_name) hf ha
  have law12 := link_laws12 (config := config) (server_name := server_name) hf hdit ha12
  refine WP.spec_mono (link_new_spec (pinst := floorPrf e) (vinst := vinst) (Abs := HashAbs)
    (cfg := linkSpec auth) (auth := auth) (rel := rel) hguard p config server_name law law12
    (gen_law e p hf) hdit) ?_
  intro r hr
  cases r <;> exact hr

end

/-- A link client that the specification's state `st` refines and that doesn't report it is
connected has given the caller no application data: the specification's client receives none
before its handshake (RFC 8446 section 2, RFC 5246 section 7.4.9). -/
theorem link_unconnected {P V H K E D Pk : Type}
    {pinst : _root_.tls_client.prf.PrfProvider P H K E D}
    {vinst : _root_.tls_client.verify.Authenticator V P H K E D}
    {Abs : _root_.tls_client.suite.HashAlg → List Std.U8 → H → Prop}
    {cfg : Tls.Spec.ClientConfig Pk} {cfg12 : Tls.Spec.Tls12.Config12 Pk} {hV hD : Tls.Spec.Hello}
    {x : _root_.tls_client.link.LinkClient P V H K E D} {seen : List Std.U8} {dlv : ByteArray}
    {st : Tls.Spec.Connection ⊕ Tls.Spec.Tls12.Conn12}
    (hv : LinkViewAt pinst Abs cfg cfg12 hV hD x seen dlv st)
    (hc : _root_.tls_client.link.LinkClient.is_connected pinst vinst x ≠ ok true) :
    dlv = ByteArray.empty := by
  have conn : ∀ (s : _root_.tls_client.client.Status),
      _root_.tls_client.link.LinkClient.status pinst vinst x = ok s →
      s = _root_.tls_client.client.Status.Connected →
      _root_.tls_client.link.LinkClient.is_connected pinst vinst x = ok true := by
    intro s h hs
    subst hs
    unfold _root_.tls_client.link.LinkClient.is_connected
    rw [h, bind_ok]
    simp [_root_.tls_client.client.Status.Insts.CoreCmpPartialEqStatus.eq,
      _root_.tls_client.client.Status.read_discriminant]
  cases st with
  | inl c =>
    rcases hv with ⟨-, -, -, -, -, -, -, -, hdl⟩ |
      ⟨conn13, sn, h2, k0, c13, pre, post, b, hph, -, -, hd, -, hsim⟩
    · exact hdl
    have hr : c13.received = ByteArray.empty ∨ ∃ e, c13.session = .connected e := by
      rcases hsim with ⟨hs, hr⟩ | ⟨-, -, -, rfl, hr⟩
      · rcases run_received hr.2 with h | ⟨e, he⟩
        · left; rw [← hs.received]; exact h
        · right
          have hss := hs.session
          rw [he] at hss
          cases h13 : c13.session <;> rw [h13] at hss <;> first | exact hss.elim | exact ⟨_, rfl⟩
      · exact run_received hr
    obtain ⟨y, hy⟩ : ∃ y, c13.received = dlv ++ y := by
      rcases hd.run with ⟨-, -, -, hrec, -⟩ | ⟨-, data, hrec, -⟩
      · exact ⟨ByteArray.empty, by rw [hrec]; simp⟩
      · exact ⟨data, hrec⟩
    rcases hr with h | ⟨e, he⟩
    · exact append_empty (hy.symm.trans h)
    exfalso
    apply hc
    obtain ⟨st0, ws, hl0, -, hh⟩ := hd.between.live
    have hhs := handshaking_spec hh
    rw [he] at hhs
    obtain ⟨cs, rfl⟩ : ∃ cs, st0 = .Connected cs := by
      cases st0 <;> first | exact ⟨_, rfl⟩ | (simp [isConnected, Tls.Spec.Session.handshaking] at hhs)
    apply conn _ _ rfl
    simp only [_root_.tls_client.link.LinkClient.status, hph,
      _root_.tls_client.connection.Connection.status, hl0]
  | inr c =>
    obtain ⟨conn12, sn, o0, l0, b, hph, -, hd, -, hr⟩ := hv
    obtain ⟨y, hy⟩ : ∃ y, c.received = dlv ++ y := by
      rcases hd.run with ⟨-, -, -, hrec, -⟩ | ⟨-, data, hrec, -⟩
      · exact ⟨ByteArray.empty, by rw [hrec]; simp⟩
      · exact ⟨data, hrec⟩
    rcases Auth12P.run_received12 hr.2 with h | ⟨acc, f, hs⟩
    · exact append_empty (hy.symm.trans h)
    exfalso
    apply hc
    obtain ⟨st0, hl0, hrep⟩ := hd.between.live
    rw [hs] at hrep
    obtain ⟨cc, rfl⟩ : ∃ cc, st0 = .Connected cc := by
      cases st0 <;> first | exact ⟨_, rfl⟩ | exact hrep.elim
    apply conn _ _ rfl
    simp only [_root_.tls_client.link.LinkClient.status, hph,
      _root_.tls_client.tls12.connection.Connection12.status, hl0]

/-- **The link client over the floor, end to end.** A link client from `LinkClient::new` over
`Floor<E>`, after any calls, queued first the record of the link ClientHello `hD` (RFC 8446
section 4.1.2 with RFC 5246 section 7.4.1.2's offer). Once `is_connected` returns `true`, the
server's octets `rcv` take the dual specification's client to a connected state `st` that the
client refines (`LinkViewAt`), and either

- `st` is a TLS 1.3 session that RFC 8446 section 4.4 authenticated under `auth` (`Authentic`, at
  `hD` or, under a rule of `Alt13`, at the 1.3 view `hV` of the first hello), or
- `st` is a TLS 1.2 session that RFC 5246 sections 7.4.2, 7.4.3 and 7.4.9 authenticated under
  `auth` (`Authentic12`).

Until then, while `error` reports none, the caller has read no application data. -/
theorem shipped_link {E V Pk : Type} {e : Entropy E} {p : Floor E}
    {vinst : _root_.tls_client.verify.Authenticator V (Floor E) hash.Hash record.Key kex.EcdhKey
      kex.KemKey}
    {config : _root_.tls_client.link.LinkConfig V} {server_name : Slice Std.U8}
    {auth : Tls.Spec.Authentication Pk} {rel : x509_verify.signature.PublicKey → Pk → Prop}
    {v : _root_.tls_client.link.LinkClient (Floor E) V hash.Hash record.Key kex.EcdhKey kex.KemKey}
    {hello rcv dlv : ByteArray} (hf : EntropyLaw e p.entropy)
    (ha : AuthLaw (floor e) vinst (linkEnvOf p config server_name) auth rel)
    (ha12 : Ske12P.AuthLaw12 (floor e) vinst (linkEnvOf p config server_name) auth rel)
    (hguard : VersionsP.DitReturns) (hdit : DitHolds)
    (hv : HeldL (floorPrf e) vinst p config server_name v hello rcv dlv) :
    (_root_.tls_client.link.LinkClient.is_connected (floorPrf e) vinst v = ok true →
      ∃ hV hD cfg12 m seen st, HelloSimX L13 hV hD ∧
        Tls.Spec.encodeClientHello hD.hello = .ok m ∧ hello = Tls.Spec.encodeRecord 22 0x0301 m ∧
        (∃ a o l, cfg12 = cfg12Of auth a o l ∧ bs l = m ∧
          a.val.map (fun s => bs s.val) = (linkSpec auth).alpn) ∧
        rcv = bs seen ∧ LinkViewAt (floorPrf e) HashAbs (linkSpec auth) cfg12 hV hD v seen dlv st ∧
        ((∃ c est, st = .inl c ∧ c.session = .connected est ∧
            (Authentic (linkSpec auth) hD est ∨
              (Alt13 (linkSpec auth) hV seen ∧ Authentic (linkSpec auth) hV est))) ∨
          ∃ c acc f, st = .inr c ∧ c.session = .connected acc f ∧
            Tls.Spec.Tls12.Authentic12 cfg12 acc f)) ∧
    (_root_.tls_client.link.LinkClient.is_connected (floorPrf e) vinst v ≠ ok true →
      _root_.tls_client.link.LinkClient.error (floorPrf e) vinst v = ok none →
        dlv = ByteArray.empty) := by
  have law := link_laws (config := config) (server_name := server_name) hf ha
  have law12 := link_laws12 (config := config) (server_name := server_name) hf hdit ha12
  have glaw := gen_law e p hf
  refine ⟨fun hc => link_connected (pinst := floorPrf e) (vinst := vinst) (Abs := HashAbs)
    (cfg := linkSpec auth) (auth := auth) (rel := rel) hguard law law12 glaw hdit hv hc,
    fun hc hn => ?_⟩
  obtain ⟨hV, hD, cfg12, m, seen, -, -, -, -, -, hok, -⟩ :=
    link_held (pinst := floorPrf e) (vinst := vinst) (Abs := HashAbs) (cfg := linkSpec auth)
      (auth := auth) (rel := rel) hguard law law12 glaw hdit hv
  obtain ⟨-, st, hst⟩ := hok hn
  exact link_unconnected hst hc

end TlsClientFloor
