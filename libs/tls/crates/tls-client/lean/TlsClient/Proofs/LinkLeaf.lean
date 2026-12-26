import TlsClient.Proofs.Authentication
import TlsClient.Proofs.Auth12

/-!
# The link client's server authentication

A Tor link authenticates the relay through the CERTS cell after the handshake (tor-spec, channel
negotiation), so its TLS handshake asks only that the server signed with the key of the
certificate it presented first: no chain, no name. `linkAuth` and `linkAuth12` are that
specification. `leaf_key_spec` says what `link::leaf::leaf_key` computes against it, and
`link_auth_law` and `link_auth_law12` give the laws for `linkAuthenticator`, the authenticator
that `LinkVerifier::authenticate` is.
-/

open Aeneas Aeneas.Std Result
open X509.Spec X509.Spec.Der X509Verify
open tls_client

namespace TlsClient.LinkP

open TlsClient.TrustP TlsClient.CodecP TlsClient.SessionP TlsClient.RecordP TlsClient.ChecksP
  TlsClient.MessageP TlsClient.ScheduleP TlsClient.SuiteP

/-! ## The specification -/

/-- The key of the first certificate a Tor relay presents, or the alert: the certificate decodes,
its extensions decode and none it doesn't know is critical (RFC 5280 section 4.2), and its
subject public key decodes. Nothing about the rest of the chain or the name. -/
def leafAuthenticate : List Bytes → Except Tls.Spec.AlertDescription PublicKey
  | [] => .error .badCertificate
  | ee :: _ =>
    match X509.Spec.Certificate.decode ee with
    | .error _ => .error .badCertificate
    | .ok c =>
      match X509.Spec.Extensions.decode c.tbs with
      | .error e => .error (chainAlert e)
      | .ok x =>
        if x.unknownCritical then .error (chainAlert .unknownCriticalExtension)
        else
          match X509.Spec.PublicKey.decode c.tbs.spki with
          | .error e => .error (chainAlert e)
          | .ok key => .ok key

/-- Server authentication for a Tor link in TLS 1.3: the first certificate's key, and section
4.3.3's signature schemes over it. -/
def linkAuth : Tls.Spec.Authentication PublicKey where
  authenticate chain := leafAuthenticate (chain.map ofByteArray)
  kind := kindOf
  verify key code content signature :=
    signatureValid key code (ofByteArray content) (ofByteArray signature)

/-- Server authentication for a Tor link in TLS 1.2: the first certificate's key, and RFC 5246
section 7.4.3's signatures over it. -/
def linkAuth12 : Tls.Spec.Authentication PublicKey where
  authenticate := linkAuth.authenticate
  kind := kindOf
  verify key code content signature :=
    signatureValid12 key code (ofByteArray content) (ofByteArray signature)

/-! ## `leaf_key` -/

/-- `leaf_key` accepted the first certificate `ee` with `key`: `ee` decodes, its extensions
decode with no unknown critical one, its key is `key`'s, and `digest` holds SHA-256 of `ee` in its
first 32 octets. -/
def LeafOk (ee : ByteArray) (key : x509_verify.signature.PublicKey)
    (digest : Std.Array Std.U8 48#usize) : Prop :=
  ∃ c x key', X509.Spec.Certificate.decode (ofByteArray ee) = .ok c ∧
    X509.Spec.Extensions.decode c.tbs = .ok x ∧ x.unknownCritical = false ∧
    X509.Spec.PublicKey.decode c.tbs.spki = .ok key' ∧ KeyRel key key' ∧
    bs (digest.val.take 32) = (specHash .Sha256).hash ee

/-- Why `leaf_key` refused the first certificate `ee`: the check that failed, with the error and
the alert it sends. -/
def LeafWhy (ee : ByteArray) (err : error.Error) : Prop :=
  (∃ e, X509.Spec.Certificate.decode (ofByteArray ee) = .error (errE e) ∧
    err = .Certificate .BadCertificate e) ∨
  (∃ c e ad, X509.Spec.Certificate.decode (ofByteArray ee) = .ok c ∧
    X509.Spec.Extensions.decode c.tbs = .error (errE e) ∧ err = .Certificate ad e ∧
    specAlert ad = some (chainAlert (errE e))) ∨
  (∃ c x ad, X509.Spec.Certificate.decode (ofByteArray ee) = .ok c ∧
    X509.Spec.Extensions.decode c.tbs = .ok x ∧ x.unknownCritical = true ∧
    err = .Certificate ad .UnknownCriticalExtension ∧
    specAlert ad = some (chainAlert .unknownCriticalExtension)) ∨
  (∃ c x e ad, X509.Spec.Certificate.decode (ofByteArray ee) = .ok c ∧
    X509.Spec.Extensions.decode c.tbs = .ok x ∧ x.unknownCritical = false ∧
    X509.Spec.PublicKey.decode c.tbs.spki = .error (errE e) ∧ err = .Certificate ad e ∧
    specAlert ad = some (chainAlert (errE e)))

variable {P H K E D : Type}

/-- **`link::leaf::leaf_key`**, on a chain whose first certificate is `ee`: on Ok the key of `ee`
with SHA-256 of `ee` in `digest` (`LeafOk`); on Err the check that failed (`LeafWhy`), with
`digest` as it was. -/
theorem leaf_key_spec {inst : provider.Provider P H K E D} {p : P}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} (hlaw : HashLaw inst p Abs)
    {c : messages.Chain} {ee : Tls.Spec.CertificateEntry} {es : List Tls.Spec.CertificateEntry}
    (hc : SpansOk c.body c.spans (ee :: es)) (digest : Std.Array Std.U8 48#usize) :
    link.leaf.leaf_key inst p c digest ⦃ r => match r.1 with
      | .Ok key => LeafOk ee.certData key r.2
      | .Err e => LeafWhy ee.certData e ∧ r.2 = digest ⦄ := by
  obtain ⟨body, s⟩ := c
  have hlen : s.len.val = es.length + 1 := by rw [hc.len]; simp
  unfold link.leaf.leaf_key
  simp only [messages.Chain.is_empty, bind_ok]
  have hne : ¬ (s.len = 0#usize) := fun h => by
    have := congrArg UScalar.val h
    simp at this; omega
  simp only [hne, decide_false, massert, Bool.false_eq_true, not_false_eq_true, ↓reduceIte,
    bind_ok]
  refine WP.spec_bind (cert_spec hc 0#usize (by simp)) ?_
  intro c0 hc0
  have hb : bytes c0.val = ofByteArray ee.certData := by rw [← bytes_bs, hc0]; rfl
  refine WP.spec_bind (certificate_decode_spec c0) ?_
  intro x hx
  rw [hb] at hx
  rcases match_cases hx with ⟨c, b, rfl, hd, rfl, hok⟩ | ⟨e, rfl, hd⟩
  swap
  · simp only [core.result.Result.map_err,
      link.leaf.leaf_key.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]
    refused
    exact ⟨Or.inl ⟨e, by simpa using hd, rfl⟩, trivial⟩
  simp only [core.result.Result.map_err]
  accepted
  refine WP.spec_bind (extensions_decode_spec c.tbs hok.tbs.extensions) ?_
  intro y hy
  rcases match_cases hy with ⟨dx, x, rfl, hx, hrel⟩ | ⟨e, rfl, hx⟩
  swap
  · simp only [link.leaf.leaf_key.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]
    obtain ⟨a, h1, h2⟩ := spec_returns (chain_alert_spec e)
    rw [h1]
    refused
    exact ⟨Or.inr (Or.inl ⟨certOf c, e, a, hd, hx, rfl, h2⟩), trivial⟩
  accepted
  by_cases hu : dx.unknown_critical = true
  · simp only [hu, ↓reduceIte]
    obtain ⟨a, h1, h2⟩ := spec_returns (chain_alert_spec .UnknownCriticalExtension)
    rw [h1]
    simp only [bind_ok, WP.spec_ok]
    exact ⟨Or.inr (Or.inr (Or.inl ⟨certOf c, x, a, hd, hx, by rw [← hrel.unknown, hu], rfl,
      h2⟩)), trivial⟩
  have hu' : dx.unknown_critical = false := by simpa using hu
  simp only [hu', Bool.false_eq_true, ↓reduceIte]
  refine WP.spec_bind (public_key_decode_spec c.tbs.spki hok.tbs.spki) ?_
  intro z hz
  rcases match_cases hz with ⟨k, k', rfl, hk, hrk⟩ | ⟨e, rfl, hk⟩
  swap
  · simp only [core.result.Result.map_err,
      link.leaf.leaf_key.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]
    obtain ⟨a, h1, h2⟩ := spec_returns (chain_alert_spec e)
    rw [h1]
    refused
    exact ⟨Or.inr (Or.inr (Or.inr ⟨certOf c, x, e, a, hd, hx, by rw [← hrel.unknown, hu'], hk,
      rfl, h2⟩)), trivial⟩
  simp only [core.result.Result.map_err]
  accepted
  refine WP.spec_bind (hlaw.new .Sha256) ?_
  intro h0 h0a
  refine WP.spec_bind (hlaw.update .Sha256 [] h0 c0 h0a (by simpa using slice_lt c0)) ?_
  intro h1 h1a
  refine WP.spec_bind (hlaw.current .Sha256 _ h1 digest h1a) ?_
  rintro ⟨n, d1⟩ ⟨hn, hd1⟩
  have hn32 : n = link.leaf.LEAF_DIGEST_LEN := by
    apply UScalar.val_eq_imp
    rw [hn]
    simp [link.leaf.LEAF_DIGEST_LEN, specHash, Sha2.Spec.HashFunction.sha256]
  rw [hn32]
  simp only [Aeneas.Std.uncurry_apply_pair, WP.uncurry'_pair]
  simp only [if_true, bind_ok, WP.spec_ok]
  refine ⟨certOf c, x, k', hd, hx, by rw [← hrel.unknown, hu'], hk, hrk, ?_⟩
  have h32 : (specHash .Sha256).L = 32 := rfl
  rw [← h32, hd1, List.nil_append, hc0]
  rfl

/-! ## The authenticator -/

/-- The authenticator that `LinkVerifier::authenticate` is: `leaf_key` on a zeroed digest, and its
result. The only thing it leaves out is `LinkVerifier`'s `Cell` write of the digest, which
Aeneas's pure model can't carry and which doesn't change the result. Its verifier value `V` is
not read. -/
def linkAuthenticator {V : Type} (inst : provider.Provider P H K E D) :
    verify.Authenticator V P H K E D where
  providerProviderInst := inst
  authenticate _ p chain _ _ := do
    let (r, _) ← link.leaf.leaf_key inst p chain (Std.Array.repeat 48#usize 0#u8)
    ok r

theorem leaf_cons (ee : Tls.Spec.CertificateEntry) (es : List Tls.Spec.CertificateEntry) :
    linkAuth.authenticate ((ee :: es).map (·.certData)) =
      match X509.Spec.Certificate.decode (ofByteArray ee.certData) with
      | .error _ => .error .badCertificate
      | .ok c =>
        match X509.Spec.Extensions.decode c.tbs with
        | .error e => .error (chainAlert e)
        | .ok x =>
          if x.unknownCritical then .error (chainAlert .unknownCriticalExtension)
          else
            match X509.Spec.PublicKey.decode c.tbs.spki with
            | .error e => .error (chainAlert e)
            | .ok key => .ok key := rfl

theorem link_chain {V : Type} {inst : provider.Provider P H K E D}
    {env : handshake.Env P V} {Abs : suite.HashAlg → List Std.U8 → H → Prop}
    (hlaw : HashLaw inst env.p Abs) (c : messages.Chain) (es : List Tls.Spec.CertificateEntry)
    (hc : SpansOk c.body c.spans es) (hne : es ≠ []) :
    (linkAuthenticator (V := V) inst).authenticate env.config.verifier env.p c env.server
      env.config.time ⦃ r => Steps KeyRel (linkAuth.authenticate (es.map (·.certData))) r ⦄ := by
  cases es with
  | nil => exact absurd rfl hne
  | cons ee es =>
  rw [leaf_cons]
  show (do
    let (r, _) ← link.leaf.leaf_key inst env.p c (Std.Array.repeat 48#usize 0#u8)
    ok r) ⦃ _ ⦄
  refine WP.spec_bind (leaf_key_spec hlaw hc _) ?_
  rintro ⟨r, d⟩ hr
  simp only [uncurry_apply_pair, WP.spec_ok]
  cases r with
  | Ok key =>
    obtain ⟨c1, x, key', h1, h2, h3, h4, h5, -⟩ := hr
    simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]
    exact ⟨key', rfl, h5⟩
  | Err err =>
    obtain ⟨hw, -⟩ := hr
    refine Or.inl ?_
    rcases hw with ⟨e, h1, rfl⟩ | ⟨c1, e, ad, h1, h2, rfl, h3⟩ |
      ⟨c1, x, ad, h1, h2, h3, rfl, h4⟩ | ⟨c1, x, e, ad, h1, h2, h3, h4, rfl, h5⟩
    · rw [h1]; exact ⟨_, rfl, rfl⟩
    · rw [h1]; simp only [h2]; exact ⟨_, rfl, h3⟩
    · rw [h1]; simp only [h2, h3, ↓reduceIte]; exact ⟨_, rfl, h4⟩
    · rw [h1]; simp only [h2, h3, h4, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl, h5⟩

/-- **The link client's `AuthLaw`**: `linkAuthenticator` computes `linkAuth`, from the provider's
hash and signature verifier. -/
theorem link_auth_law {V : Type} {inst : provider.Provider P H K E D}
    {env : handshake.Env P V} {Abs : suite.HashAlg → List Std.U8 → H → Prop}
    (hlaw : HashLaw inst env.p Abs) (hs : Sound inst.x509_verifysignatureVerifierInst env.p) :
    AuthLaw inst (linkAuthenticator (V := V) inst) env linkAuth KeyRel where
  kind := by
    rintro (⟨_ | _, _⟩ | _ | ⟨_ | _, _⟩ | ⟨_ | _ | _, _⟩) (_ | _ | _ | _) h <;>
      first
      | exact h.elim
      | (obtain ⟨rfl, -⟩ := h; rfl)
  chain := link_chain hlaw
  verify := by
    intro key key' code scheme content signature hrel hscheme hcl hsl o ho
    show _ ⦃ b => b = signatureValid key' code.val (ofByteArray (bs content.val))
      (ofByteArray (bs signature.val)) ⦄
    rw [bytes_bs, bytes_bs]
    have hmax : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
    have hfit : KeyFor scheme (bytes o.val) ∧ ∀ m sig,
        schemeValid scheme (bytes o.val) m sig = signatureValid key' code.val m sig := by
      have ho : keyOctets key = o := by
        cases key <;> simpa [x509_verify.signature.PublicKey.octets, keyOctets] using ho
      subst ho
      unfold verify.certificate_verify_scheme at hscheme
      split at hscheme
      case h_10 => simp at hscheme
      all_goals
        rcases key with ⟨_ | _, k⟩ | k | ⟨_ | _, k⟩ | ⟨_ | _ | _, k⟩ <;>
          simp only [Result.ok.injEq, Option.some.injEq, reduceCtorEq] at hscheme
      all_goals
        subst hscheme
        cases key' <;> simp only [KeyRel] at hrel
      all_goals
        first
        | (obtain ⟨rfl, rfl, h1, h2⟩ := hrel; exact ⟨⟨h1, h2⟩, fun _ _ => rfl⟩)
        | (obtain ⟨rfl, rfl, h1⟩ := hrel; exact ⟨h1, fun _ _ => rfl⟩)
        | (obtain ⟨rfl, h1⟩ := hrel; exact ⟨h1, fun _ _ => rfl⟩)
        | (obtain ⟨rfl, -, h1, h2⟩ := hrel
           refine ⟨⟨_, h1, h2⟩, fun _ _ => ?_⟩
           simp only [schemeValid, rsaValid, keyOctets, h1]
           rfl)
    refine WP.spec_mono (hs scheme o content signature hfit.1 (by omega)) ?_
    intro b hb
    rw [hb, hfit.2]

/-- **The link client's `AuthLaw12`**: `linkAuthenticator` computes `linkAuth12`, from the
provider's hash and signature verifier. -/
theorem link_auth_law12 {V : Type} {inst : provider.Provider P H K E D}
    {env : handshake.Env P V} {Abs : suite.HashAlg → List Std.U8 → H → Prop}
    (hlaw : HashLaw inst env.p Abs) (hs : Sound inst.x509_verifysignatureVerifierInst env.p) :
    Ske12P.AuthLaw12 inst (linkAuthenticator (V := V) inst) env linkAuth12 KeyRel where
  kind := (link_auth_law hlaw hs).kind
  chain := link_chain hlaw
  verify := by
    intro key key' code scheme content signature hrel hscheme hcl hsl o ho
    show _ ⦃ b => b = signatureValid12 key' code.val (ofByteArray (bs content.val))
      (ofByteArray (bs signature.val)) ⦄
    rw [bytes_bs, bytes_bs]
    have hmax : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
    have hfit : KeyFor scheme (bytes o.val) ∧ ∀ m sig,
        schemeValid scheme (bytes o.val) m sig = signatureValid12 key' code.val m sig := by
      have ho : keyOctets key = o := by
        cases key <;> simpa [x509_verify.signature.PublicKey.octets, keyOctets] using ho
      subst ho
      unfold tls12.server_key_exchange_scheme at hscheme
      split at hscheme
      case h_10 => simp at hscheme
      all_goals
        rcases key with ⟨_ | _, k⟩ | k | ⟨_ | _, k⟩ | ⟨_ | _ | _, k⟩ <;>
          simp only [Result.ok.injEq, Option.some.injEq, reduceCtorEq] at hscheme
      all_goals
        subst hscheme
        cases key' <;> simp only [KeyRel] at hrel
      all_goals
        first
        | (obtain ⟨rfl, rfl, h1, h2⟩ := hrel; exact ⟨⟨h1, h2⟩, fun _ _ => rfl⟩)
        | (obtain ⟨rfl, rfl, h1⟩ := hrel; exact ⟨h1, fun _ _ => rfl⟩)
        | (obtain ⟨rfl, h1⟩ := hrel; exact ⟨h1, fun _ _ => rfl⟩)
        | (obtain ⟨rfl, -, h1, h2⟩ := hrel
           refine ⟨⟨_, h1, h2⟩, fun _ _ => ?_⟩
           simp only [schemeValid, rsaValid, keyOctets, h1]
           rfl)
    refine WP.spec_mono (hs scheme o content signature hfit.1 (by omega)) ?_
    intro b hb
    rw [hb, hfit.2]

end TlsClient.LinkP
