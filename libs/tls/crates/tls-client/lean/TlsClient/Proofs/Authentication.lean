import TlsClient.Proofs.Trust
import TlsClient.Proofs.Client

/-!
# Server authentication from X.509

`authentication` is the specification of server authentication that TLS leaves to RFC 5280 and
RFC 9525: path validation's answer, section 4.4.2.4's alert for each refusal, and section 4.2.3's
signature schemes over the specifications of ECDSA, EdDSA, RSASSA-PSS and ML-DSA. A trust store
that meets `TrustLaw` and a provider whose signature verifier is `Sound` give the client's
`AuthLaw` over it, so `connected_spec` holds with no assumption about certificates.
-/

open Aeneas Aeneas.Std Result
open X509.Spec X509.Spec.Der X509Verify
open tls_client

namespace TlsClient.TrustP

open TlsClient.CodecP TlsClient.SessionP TlsClient.RecordP TlsClient.ChecksP TlsClient.MessageP

/-! ## The specification -/

/-- The alert for each refusal of a certificate chain (RFC 9846 sections 4.5.1.3 and 6.2). -/
def chainAlert : X509.Spec.Error → Tls.Spec.AlertDescription
  | .unknownIssuer => .unknownCa
  | .notYetValid | .expired => .certificateExpired
  | .unsupportedAlgorithm => .unsupportedCertificate
  | _ => .badCertificate

/-- The kind of a certificate's key. An RSASSA-PSS key takes the `rsa_pss_pss` schemes, which the
client doesn't offer. -/
def kindOf : PublicKey → Tls.Spec.KeyKind
  | .ec .p256 _ => .p256
  | .ec .p384 _ => .p384
  | .ed25519 _ => .ed25519
  | .rsa .rsaEncryption _ => .rsa
  | .rsa (.rsassaPss _) _ => .other
  | .mlDsa .mlDsa44 _ => .mldsa44
  | .mlDsa .mlDsa65 _ => .mldsa65
  | .mlDsa .mlDsa87 _ => .mldsa87

/-- A CertificateVerify signature under the scheme of section 4.3.3 or draft-ietf-tls-mldsa-06
section 3 that a key takes. No other pair has a valid signature. -/
def signatureValid (key : PublicKey) (code : Nat) (content signature : Bytes) : Bool :=
  match key, code with
  | .ec .p256 k, 0x0403 => ecdsaValid .p256 sha256 k content signature
  | .ec .p384 k, 0x0503 => ecdsaValid .p384 sha384 k content signature
  | .ed25519 k, 0x0807 => Ecc.Spec.Ed25519.verify sha512 k content signature
  | .rsa .rsaEncryption k, 0x0804 => rsaVerifies (pssScheme .sha256) k content signature
  | .rsa .rsaEncryption k, 0x0805 => rsaVerifies (pssScheme .sha384) k content signature
  | .rsa .rsaEncryption k, 0x0806 => rsaVerifies (pssScheme .sha512) k content signature
  | .mlDsa .mlDsa44 k, 0x0904 => mlDsaVerify .mlDsa44 k content signature
  | .mlDsa .mlDsa65 k, 0x0905 => mlDsaVerify .mlDsa65 k content signature
  | .mlDsa .mlDsa87 k, 0x0906 => mlDsaVerify .mlDsa87 k content signature
  | _, _ => false

/-- The key of a presented chain that `answer` accepts, end entity first, or the alert. -/
def authenticateChain (answer : Answer) (time : DateTime) (ref : ReferenceId) :
    List Bytes → Except Tls.Spec.AlertDescription PublicKey
  | [] => .error .badCertificate
  | ee :: inters =>
    match answer ee inters time ref with
    | .error e => .error (chainAlert e)
    | .ok () =>
      match X509.Spec.Certificate.decode ee with
      | .error _ => .error .badCertificate
      | .ok c =>
        match X509.Spec.PublicKey.decode c.tbs.spki with
        | .error e => .error (chainAlert e)
        | .ok key => .ok key

/-- Server authentication by X.509 at `time`, for the server `ref`. -/
def authentication (answer : Answer) (time : DateTime) (ref : ReferenceId) :
    Tls.Spec.Authentication PublicKey where
  authenticate chain := authenticateChain answer time ref (chain.map ofByteArray)
  kind := kindOf
  verify key code content signature :=
    signatureValid key code (ofByteArray content) (ofByteArray signature)

/-! ## The client's -/

theorem bytes_bs (l : List Std.U8) : ofByteArray (bs l) = bytes l := by
  unfold ofByteArray bytes
  rw [bs_data]
  refine List.map_congr_left fun x _ => ?_
  apply UInt8.toNat_inj.mp
  rw [w8_toNat, byte_toNat]

theorem chain_alert_spec (e : x509_verify.error.Error) :
    verify.chain_alert e ⦃ a => specAlert a = some (chainAlert (errE e)) ⦄ := by
  unfold verify.chain_alert
  cases e <;> simp only [WP.spec_ok] <;> rfl

/-- The server's reference identifier (RFC 9525 section 6.1). -/
def refOfServer : client.ServerName → ReferenceId
  | .Dns n => .dns (bytes n.val)
  | .Ip a => .ip (bytes a.val)

theorem reference_spec (s : client.ServerName) :
    ∃ r, client.ServerName.reference s = ok r ∧ refOf r = refOfServer s := by
  cases s <;> exact ⟨_, rfl, rfl⟩

theorem bs_data_extract (l : List Std.U8) (a b : Nat) : bs (l.slice a b) = (bs l).extract a b := by
  apply ByteArray.ext
  simp [bs, List.slice, List.map_take, List.map_drop]

theorem cert_spec {body : Slice Std.U8} {s : messages.Spans} {es : List Tls.Spec.CertificateEntry}
    (h : SpansOk body s es) (i : Std.Usize) (hi : i.val < es.length) :
    messages.Chain.cert ⟨body, s⟩ i ⦃ c => bs c.val = es[i.val].certData ⦄ := by
  obtain ⟨a, n, h1, h2, h3⟩ := h.item i.val hi
  unfold messages.Chain.cert
  rw [array_get h1]
  simp only [bind_ok]
  have hb : body.length ≤ Usize.max := body.property
  step as ⟨e, he⟩
  step as ⟨c, hc⟩
  rw [← h3, ← he, hc, bs_data_extract]

/-- A key's octets. -/
def keyOctets : x509_verify.signature.PublicKey → Slice Std.U8
  | .Ec _ k | .Ed25519 k | .Rsa _ k | .MlDsa _ k => k

/-- The certificates below `i` copied. -/
def Copying (es : List Tls.Spec.CertificateEntry) (i : Nat)
    (certs : Std.Array (Slice Std.U8) 17#usize) : Prop :=
  ∀ j (hj : j < i) (hl : j < es.length), ∃ c, certs.val[j]? = some c ∧ bs c.val = es[j].certData

theorem presented_spec {P T H K E D : Type} {inst : provider.Provider P H K E D}
    {tinst : verify.ServerVerifier T} {trust : T} {answer : Answer}
    (ht : TrustLaw tinst trust answer) {p : P} (hs : Sound inst.x509_verifysignatureVerifierInst p) {body : Slice Std.U8}
    {s : messages.Spans} {ee : Tls.Spec.CertificateEntry} {es : List Tls.Spec.CertificateEntry}
    (h : SpansOk body s (ee :: es)) (server : client.ServerName) (now : x509_verify.der.DateTime) :
    verify.verify_presented tinst inst trust p ⟨body, s⟩ server now ⦃ x =>
      Match (fun _ _ => True) x (answer (ofByteArray ee.certData)
        (es.map fun e => ofByteArray e.certData) (dateTime now) (refOfServer server)) ⦄ := by
  have hlen : s.len.val = es.length + 1 := by rw [h.len]; simp
  have hbound := h.bound
  unfold verify.verify_presented
  simp only [lift, bind_ok, messages.Chain.len]
  refine WP.spec_bind (each_spec verify.Copied.Insts.X509_verifyScanStepArraySharedKSliceU817
    ⟨body, s⟩ 0#usize s.len _ (by simp) (Copying (ee :: es)) (fun _ _ => False)
    (fun j hj => absurd hj (by simp)) ?_) ?_
  · intro i certs _ hi hinv
    have hi17 : i.val < (17#usize : Std.Usize).val := by simp; omega
    show verify.Copied.Insts.X509_verifyScanStepArraySharedKSliceU817.at _ i certs ⦃ _ ⦄
    unfold verify.Copied.Insts.X509_verifyScanStepArraySharedKSliceU817.at
    refine WP.spec_bind (cert_spec h i (by simp; omega)) ?_
    intro c hc
    rw [array_set _ _ _ hi17]
    simp only [bind_ok, WP.spec_ok]
    intro j hj hl
    by_cases he : j = i.val
    · subst he
      exact ⟨c, by rw [set_get _ _ _ _ hi17, ite_eq_left rfl], hc⟩
    · obtain ⟨d, h1, h2⟩ := hinv j (by omega) hl
      exact ⟨d, by rw [set_get _ _ _ _ hi17, ite_eq_right he]; exact h1, h2⟩
  rintro ⟨x, certs⟩ hx
  cases x with
  | Err e => exact hx.elim
  | Ok u =>
  simp only at hx
  accepted
  have hl17 : certs.val.length = 17 := by simp
  obtain ⟨c0, h0, he0⟩ := hx 0 (by omega) (by simp)
  rw [array_get h0]
  simp only [bind_ok]
  unfold core.array.Array.index
  simp only [core.ops.index.IndexSlice]
  step as ⟨rest, hrest⟩
  have hrl : rest.val.length = es.length := by rw [hrest, List.slice_length]; simp; omega
  obtain ⟨r, hr, e3⟩ := reference_spec server
  rw [hr]
  simp only [bind_ok]
  refine WP.spec_mono (ht inst.x509_verifysignatureVerifierInst p hs c0 rest r now (by
    show rest.val.length ≤ 16; omega)) ?_
  intro x hm
  have e1 : bytes c0.val = ofByteArray ee.certData := by rw [← bytes_bs, he0]; rfl
  have e2 : octetsOf rest = es.map fun e => ofByteArray e.certData := by
    unfold octetsOf
    refine List.ext_getElem (by simp [hrl]) fun i h1 h2 => ?_
    have hi : i < es.length := by simpa using h2
    obtain ⟨c, hc1, hc2⟩ := hx (i + 1) (by omega) (by simp; omega)
    have hg : rest.val[i]'(by omega) = c := by
      have : rest.val[i]? = some c := by
        rw [hrest, List.getElem?_slice _ _ _ _ (by simp; omega), Nat.add_comm,
          Array.val_to_slice, ← hc1]
      rw [List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    simp only [List.getElem_map, hg]
    rw [← bytes_bs, hc2]; rfl
  rw [e1, e2, e3] at hm
  exact hm

theorem authenticate_cons (answer : Answer) (time : DateTime) (ref : ReferenceId)
    (ee : Tls.Spec.CertificateEntry) (es : List Tls.Spec.CertificateEntry) :
    (authentication answer time ref).authenticate ((ee :: es).map (·.certData)) =
      match answer (ofByteArray ee.certData) (es.map fun e => ofByteArray e.certData) time ref with
      | .error e => .error (chainAlert e)
      | .ok () =>
        match X509.Spec.Certificate.decode (ofByteArray ee.certData) with
        | .error _ => .error .badCertificate
        | .ok c =>
          match X509.Spec.PublicKey.decode c.tbs.spki with
          | .error e => .error (chainAlert e)
          | .ok key => .ok key := by
  simp only [authentication, List.map_cons, List.map_map, authenticateChain]
  rfl

/-- **The client's `AuthLaw`, from its trust store and its provider's signature verifier.** -/
theorem auth_law {P T H K E D : Type} {inst : provider.Provider P H K E D}
    {tinst : verify.ServerVerifier T} {env : handshake.Env P T} {answer : Answer}
    (ht : TrustLaw tinst env.config.verifier answer)
    (hs : Sound inst.x509_verifysignatureVerifierInst env.p) :
    AuthLaw inst (verify.Authenticator.Blanket inst tinst) env
      (authentication answer (dateTime env.config.time) (refOfServer env.server)) KeyRel where
  kind := by
    rintro (⟨_ | _, _⟩ | _ | ⟨_ | _, _⟩ | ⟨_ | _ | _, _⟩) (_ | _ | _ | _) h <;>
      first
      | exact h.elim
      | (obtain ⟨rfl, -⟩ := h; rfl)
  chain := by
    intro c es hc hne
    obtain ⟨body, s⟩ := c
    cases es with
    | nil => exact absurd rfl hne
    | cons ee es =>
    rw [authenticate_cons]
    change verify.Authenticator.Blanket.authenticate inst tinst env.config.verifier env.p
      ⟨body, s⟩ env.server env.config.time ⦃ _ ⦄
    unfold verify.Authenticator.Blanket.authenticate
    refine WP.spec_bind (presented_spec ht hs hc env.server env.config.time) ?_
    intro x hx
    rcases match_cases hx with ⟨_, _, rfl, ha, -⟩ | ⟨e, rfl, ha⟩
    swap
    · simp only [core.result.Result.map_err,
        verify.Authenticator.authenticate.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]
      obtain ⟨a, h1, h2⟩ := spec_returns (chain_alert_spec e)
      rw [h1, ha]
      refused
      exact Or.inl ⟨_, rfl, h2⟩
    rw [ha]
    simp only [core.result.Result.map_err]
    accepted
    refine WP.spec_bind (cert_spec hc 0#usize (by simp)) ?_
    intro c0 hc0
    have hb : bytes c0.val = ofByteArray ee.certData := by rw [← bytes_bs, hc0]; rfl
    refine WP.spec_bind (certificate_decode_spec c0) ?_
    intro x hx
    rw [hb] at hx
    rcases match_cases hx with ⟨c, b, rfl, hd, rfl, hok⟩ | ⟨e, rfl, hd⟩
    swap
    · rw [hd]
      simp only
        [verify.Authenticator.authenticate.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]
      refused
      exact Or.inl ⟨_, rfl, rfl⟩
    rw [hd]
    accepted
    refine WP.spec_bind (public_key_decode_spec c.tbs.spki hok.tbs.spki) ?_
    intro x hx
    rw [show (certOf c).tbs.spki = spkiOf c.tbs.spki from rfl]
    rcases match_cases hx with ⟨k, k', rfl, hk, hrel⟩ | ⟨e, rfl, hk⟩
    · rw [hk]
      simp only [WP.spec_ok, Steps]
      exact ⟨k', rfl, hrel⟩
    · rw [hk]
      simp only
        [verify.Authenticator.authenticate.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]
      obtain ⟨a, h1, h2⟩ := spec_returns (chain_alert_spec e)
      rw [h1]
      refused
      exact Or.inl ⟨_, rfl, h2⟩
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

end TlsClient.TrustP
