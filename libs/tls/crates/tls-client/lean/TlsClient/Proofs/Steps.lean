import TlsClient.Proofs.Own

/-!
# The transitions between `WAIT_EE` and `WAIT_FINISHED`

EncryptedExtensions, CertificateRequest, Certificate and CertificateVerify against
`Tls.Spec.Client`'s.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.SessionP

open TlsClient.CodecP TlsClient.RecordP TlsClient.MessageP TlsClient.SuiteP TlsClient.ScheduleP
  TlsClient.ProtectP TlsClient.AgreeP TlsClient.ChecksP

/-! ## Server authentication -/

/-- A public key's kind. -/
def keyKind : x509_verify.signature.PublicKey → Tls.Spec.KeyKind
  | .Ec .P256 _ => .p256
  | .Ec .P384 _ => .p384
  | .Ed25519 _ => .ed25519
  | .Rsa .RsaEncryption _ => .rsa
  | .Rsa (.RsassaPss _) _ => .other
  | .MlDsa .MlDsa44 _ => .mldsa44
  | .MlDsa .MlDsa65 _ => .mldsa65
  | .MlDsa .MlDsa87 _ => .mldsa87

/-- `auth` is what the client's authenticator and the provider's signature primitives compute, on
the specification's keys that `rel` relates to the client's: `authenticate` refuses a chain with
the specification's alert, and `verify` is the verification of the scheme that
`certificate_verify_scheme` picks, on the lengths a CertificateVerify has. -/
structure AuthLaw {P V H K E D Pk : Type} (inst : provider.Provider P H K E D)
    (vinst : verify.Authenticator V P H K E D) (env : handshake.Env P V)
    (auth : Tls.Spec.Authentication Pk) (rel : x509_verify.signature.PublicKey → Pk → Prop) :
    Prop where
  kind : ∀ a b, rel a b → auth.kind b = keyKind a
  chain : ∀ (c : messages.Chain) (es : List Tls.Spec.CertificateEntry),
    SpansOk c.body c.spans es → es ≠ [] →
    vinst.authenticate env.config.verifier env.p c env.server env.config.time ⦃ r =>
      Steps rel (auth.authenticate (es.map (·.certData))) r ⦄
  verify : ∀ key key' code scheme content signature, rel key key' →
    verify.certificate_verify_scheme code key = ok (some scheme) →
    content.length ≤ 146 → signature.length < 2 ^ 16 →
    ∀ o, x509_verify.signature.PublicKey.octets key = ok o →
    inst.x509_verifysignatureVerifierInst.verify env.p scheme o content signature ⦃ b =>
      b = auth.verify key' code.val (bs content.val) (bs signature.val) ⦄

/-- `certificate_verify_scheme` picks a scheme exactly when section 4.3.3 gives the key's kind the
code. -/
theorem scheme_fits (code : Std.U16) (key : x509_verify.signature.PublicKey) :
    ∃ o, verify.certificate_verify_scheme code key = ok o ∧
      o.isSome = (keyKind key).schemes.contains code.val := by
  unfold verify.certificate_verify_scheme
  split
  case h_10 =>
    rename_i h1 h2 h3 h4 h5 h6 h7 h8 h9
    refine ⟨none, rfl, ?_⟩
    have g : ∀ (n : Nat) (c : Std.U16), c.val = n → ¬ code = c → code.val ≠ n :=
      fun n c hc hne he => hne (UScalar.val_eq_imp _ _ (by rw [he, hc]))
    have g1 := g 0x0403 _ rfl h1
    have g2 := g 0x0503 _ rfl h2
    have g3 := g 0x0807 _ rfl h3
    have g4 := g 0x0804 _ rfl h4
    have g5 := g 0x0805 _ rfl h5
    have g6 := g 0x0806 _ rfl h6
    have g7 := g 0x0904 _ rfl h7
    have g8 := g 0x0905 _ rfl h8
    have g9 := g 0x0906 _ rfl h9
    rcases key with ⟨_ | _, _⟩ | _ | ⟨_ | _, _⟩ | ⟨_ | _ | _, _⟩ <;>
      simp [keyKind, Tls.Spec.KeyKind.schemes, *]
  all_goals
    rcases key with ⟨_ | _, _⟩ | _ | ⟨_ | _, _⟩ | ⟨_ | _ | _, _⟩ <;>
      exact ⟨_, rfl, rfl⟩

theorem offered_schemes : verify.OFFERED_SCHEMES.val.map (·.val) =
    [0x0403, 0x0503, 0x0807, 0x0804, 0x0805, 0x0806, 0x0401, 0x0501, 0x0601, 0x0904, 0x0905,
      0x0906] := by
  simp [verify.OFFERED_SCHEMES, Array.make, global_simps]

/-- Section 4.5.2's signed content. -/
theorem content_spec (th : Slice Std.U8) (out : Array Std.U8 146#usize) (h : th.length ≤ 48) :
    verify.certificate_verify_content th out ⦃ x => x.1.val ≤ 146 ∧
      bs (x.2.val.take x.1.val) = Tls.Spec.certificateVerifyContent true (bs th.val) ⦄ := by
  have hC : verify.SERVER_CONTEXT.val.length = 33 := by simp [verify.SERVER_CONTEXT]
  have hP : verify.CONTENT_PREFIX_LEN.val = 64 := by simp [verify.CONTENT_PREFIX_LEN]
  have hM : suite.MAX_HASH_LEN.val = 48 := by simp [suite.MAX_HASH_LEN]
  have ho : out.val.length = 146 := by simp
  have h : th.val.length ≤ 48 := h
  obtain ⟨a, b, z, m, rest, hout, l1, l2, l3⟩ : ∃ a b z m rest,
      out.val = a ++ (b ++ (z :: (m ++ rest))) ∧ a.length = 64 ∧ b.length = 33 ∧
      m.length = th.val.length := by
    refine ⟨out.val.take 64, (out.val.drop 64).take 33, out.val[97], (out.val.drop 98).take
      th.val.length, (out.val.drop 98).drop th.val.length, ?_, ?_, ?_, ?_⟩
    · rw [List.take_append_drop, ← List.drop_eq_getElem_cons (by omega),
        show 97 = 64 + 33 from rfl, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
    all_goals simp; try omega
  unfold verify.certificate_verify_content
  dsimp only
  rw [(massert_ok _).mpr (show Slice.len th ≤ suite.MAX_HASH_LEN from by scalar_tac)]
  simp only [bind_ok]
  step with Array.index_mut_SliceIndexRangeToUsizeSlice out
    { «end» := verify.CONTENT_PREFIX_LEN } (by simp; omega) as ⟨s, back, hs, hslen, hback⟩
  step with fill_u8 as ⟨s1, hs1⟩
  have v1 : (back s1).val = List.replicate 64 32#u8 ++ (b ++ (z :: (m ++ rest))) := by
    rw [hback, hs1, hslen, hP, hout]
    exact setSlice_mid [] a _ _ 0 rfl (by simp [l1])
  have hC' : verify.SERVER_CONTEXT.length = 33 := hC
  step as ⟨i2, hi2⟩
  step as ⟨s2, back1, hs2, hs2l, hback1⟩
  have hi2 : i2.val = 97 := by rw [hi2, hP, Slice.len_val, hC']
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s2 verify.SERVER_CONTEXT
    (by rw [hs2l, hC']; omega) as ⟨s3, hs3⟩
  have v2 : (back1 s3).val = List.replicate 64 32#u8 ++ verify.SERVER_CONTEXT.val ++
      (z :: (m ++ rest)) := by
    rw [hback1, v1, hs3, ← List.append_assoc]
    exact setSlice_mid _ _ _ _ _ (by simp [hP]) (by rw [l2, hC])
  step as ⟨at_, hat⟩
  have hat : at_.val = 97 := by rw [hat, hP, Slice.len_val, hC']
  step as ⟨out3, hout3⟩
  have v3 : out3.val = List.replicate 64 32#u8 ++ verify.SERVER_CONTEXT.val ++ [0#u8] ++
      m ++ rest := by
    rw [hout3, Array.set_val_eq, v2, List.set_append_right _ _ (by simp [hC]; omega)]
    rw [show at_.val - (List.replicate 64 32#u8 ++ verify.SERVER_CONTEXT.val).length = 0 from by
      simp [hC]; omega]
    simp
  step as ⟨at1, hat1⟩
  step as ⟨i5, hi5⟩
  have hi5 : i5.val = 98 + th.val.length := by rw [hi5, hat1, hat, Slice.len_val]
  step as ⟨s4, back2, hs4, hs4l, hback2⟩
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s4 th
    (by rw [hs4l, hi5, hat1, hat]; simp only [Slice.length]; omega) as ⟨s5, hs5⟩
  have v4 : (back2 s5).val = List.replicate 64 32#u8 ++ verify.SERVER_CONTEXT.val ++ [0#u8] ++
      th.val ++ rest := by
    rw [hback2, v3, hs5]
    exact setSlice_mid _ _ _ _ _ (by simp [hC]; omega) l3
  step as ⟨i7, hi7⟩
  have hi7 : i7.val = 98 + th.val.length := by rw [hi7, hat1, hat, Slice.len_val]
  refine ⟨by omega, ?_⟩
  rw [v4, List.take_left' (by simp [hC]; omega)]
  simp only [bs_append]
  have e1 : bs (List.replicate 64 32#u8) = ⟨Array.replicate 64 0x20⟩ := by
    apply bs_eq_of_data
    simp [bs]; rfl
  have e2 : bs verify.SERVER_CONTEXT.val = Tls.Spec.certificateVerifyContext true := by
    simp only [verify.SERVER_CONTEXT]; decide +kernel
  have e3 : bs [0#u8] = Tls.Spec.u8 0 := by decide +kernel
  rw [e1, e2, e3, Tls.Spec.certificateVerifyContent]

/-! ## The negotiated state -/

theorem empty_ok (s : Slice Std.U8) :
    core.slice.Slice.is_empty s = ok (decide ((bs s.val).size = 0)) := by
  simp [core.slice.Slice.is_empty, Slice.length]

theorem onCertificateRequest_eq (n : Tls.Spec.Negotiated) (m : ByteArray)
    (cr : Tls.Spec.CertificateRequest) :
    Tls.Spec.onCertificateRequest n m cr =
      (Tls.Spec.ensure (cr.context.size = 0) .illegalParameter).bind fun _ =>
      (Tls.Spec.ensure (Tls.Spec.findExtension 13 cr.extensions).isSome .missingExtension).bind
        fun _ => .ok { n with messages := n.messages ++ [m], certificateRequested := true } := rfl

theorem onCertificate_eq (n : Tls.Spec.Negotiated) (m : ByteArray) (c : Tls.Spec.Certificate) :
    Tls.Spec.onCertificate n m c =
      (Tls.Spec.ensure (c.context.size = 0) .illegalParameter).bind fun _ =>
      (Tls.Spec.ensure (!c.entries.isEmpty) .decodeError).bind fun _ =>
      (Tls.Spec.ensure (c.entries.all fun e => e.extensions.all fun x =>
        n.offer.extensionTypes.contains x.type) .unsupportedExtension).bind fun _ =>
        .ok ({ n with messages := n.messages ++ [m] }, c.entries.map (·.certData)) := rfl

/-- A message's body. -/
theorem body_spec (msg : Slice Std.U8) (hw : Whole msg.val) :
    core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := 4#usize } msg ⦃ s => s.val = msg.val.drop 4 ⦄ := by
  have := hw.header
  apply WP.spec_mono (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec _ _
    (by simpa [Slice.length] using this))
  rintro s ⟨hs, _⟩
  simpa using hs

/-- The Rust's keys hold the specification's negotiated state. -/
structure NegRep {P V H K E D : Type} (Abs : suite.HashAlg → List Std.U8 → H → Prop)
    (env : handshake.Env P V) (k : handshake.Keys P H K E D) (n : Tls.Spec.Negotiated) : Prop where
  suite : specSuite k.suite = n.suite
  group : specGroup k.group = n.group
  trans : TransRep Abs k.transcript n.suite.hash n.messages
  two : 2 ≤ n.messages.length
  hsW : Wf k.handshake_secret
  hs : sec k.handshake_secret = n.handshakeSecret
  clientW : Wf k.client_hs
  client : sec k.client_hs = n.clientHs
  serverW : Wf k.server_hs
  server : sec k.server_hs = n.serverHs
  offer : ∃ o, handshake.OfferData.offer k.offer = ok o ∧ offerOf o = n.offer
  alpn : match k.alpn with
    | none => n.alpn = none
    | some i => ∃ a, env.config.alpn.val[i.val]? = some a ∧ n.alpn = some (bs a.val)
  requested : k.certificate_requested = n.certificateRequested

/-- The protocols the client offers. -/
def alpnList {P V : Type} (env : handshake.Env P V) : List ByteArray :=
  env.config.alpn.val.map fun a => bs a.val

theorem slice_ne8 (a b : Slice Std.U8) :
    core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b =
      ok (decide (a ≠ b)) := by
  have h := slice_eq8 a b
  rw [bytesEq_bs] at h
  simp [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default, h]
  exact ⟨fun h => Slice.ext _ _ h, fun h => by rw [h]⟩

theorem position_spec (list : Slice (Slice Std.U8)) (nm : Slice Std.U8) :
    handshake.position (Shared0T.Insts.CoreConvertAsRef (Slice.Insts.CoreConvertAsRefSlice Std.U8))
      list nm ⦃ o => match o with
        | none => (list.val.map fun a => bs a.val).contains (bs nm.val) = false
        | some i => list.val[i.val]? = some nm ⦄ := by
  unfold handshake.position handshake.position_loop
  apply WP.spec_bind (Pₘ := fun i : Std.Usize => i.val ≤ list.val.length ∧
    (∀ j (hj : j < list.val.length), j < i.val → list.val[j] ≠ nm) ∧
    (∀ hi : i.val < list.val.length, list.val[i.val] = nm))
  · apply loop.spec_decr_nat (fun i : Std.Usize => list.val.length - i.val)
      (fun i => i.val ≤ list.val.length ∧
        ∀ j (hj : j < list.val.length), j < i.val → list.val[j] ≠ nm)
    · intro i ⟨hi, hp⟩
      unfold handshake.position_loop.body
      dsimp only
      split
      · rename_i hlt
        have hlt : i.val < list.val.length := by simpa using hlt
        step with Slice.index_usize_spec list i (by simpa [Slice.length] using hlt) as ⟨t, ht⟩
        have has : Shared0T.Insts.CoreConvertAsRef.as_ref
            (Slice.Insts.CoreConvertAsRefSlice Std.U8) t = ok t := rfl
        rw [has]
        simp only [bind_ok, slice_ne8]
        by_cases hne : t = nm
        · rw [ite_of_neg (by simp [hne])]
          simp only [WP.spec_ok]
          exact ⟨hi, hp, fun _ => by rw [← ht, hne]⟩
        · rw [ite_of_pos (by simp [hne])]
          step as ⟨i2, hi2⟩
          refine ⟨by omega, ?_, by omega⟩
          intro j hj hji
          by_cases hjq : j = i.val
          · subst hjq; rw [← ht]; exact hne
          · exact hp j hj (by omega)
      · rename_i hge
        have hge : ¬ i.val < list.val.length := by simpa using hge
        simp only [WP.spec_ok]
        exact ⟨hi, hp, fun h => absurd h hge⟩
    · exact ⟨by simp, by intro j _ h; simp at h⟩
  · rintro i ⟨hi, hp, hf⟩
    dsimp only
    split
    · rename_i hlt
      have hlt : i.val < list.val.length := by simpa using hlt
      simp only [WP.spec_ok]
      rw [List.getElem?_eq_getElem hlt, hf hlt]
    · rename_i hge
      have hge : ¬ i.val < list.val.length := by simpa using hge
      simp only [WP.spec_ok]
      rw [← Bool.not_eq_true, List.contains_iff_mem, List.mem_map]
      rintro ⟨a, ha, hab⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      exact hp j hj (by omega) (Slice.ext _ _ (bs_inj _ _ hab))

/-- `certificate_request`: section 4.4.2 in `WAIT_CERT_CR`. -/
theorem certificate_request_spec {P V H K E D : Type} {inst : provider.Provider P H K E D}
    {env : handshake.Env P V}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} (hlaw : HashLaw inst env.p Abs)
    {k : handshake.Keys P H K E D} {n : Tls.Spec.Negotiated} (hr : NegRep Abs env k n)
    (hfew : n.messages.length ≤ 15) (msg : Slice Std.U8) (hw : Whole msg.val) (ht : (bs msg.val)[0]!.toNat = 13) :
    handshake.certificate_request inst k msg ⦃ res =>
      StepsW (Beyond · (bs msg.val)) (fun st n' => ∃ k', st = .WaitCertificate k' ∧ NegRep Abs env k' n')
        ((Tls.Spec.decoded (Tls.Spec.decodeMessage 13 Tls.Spec.decodeCertificateRequestBody
          (bs msg.val))).bind fun cr =>
            Tls.Spec.onCertificateRequest n (bs msg.val) cr) res ⦄ := by
  rw [decode_whole 13 _ msg.val hw ht]
  unfold handshake.certificate_request
  step with body_spec msg hw as ⟨s, hs⟩
  rw [← hs]
  step with decode_certificate_request_spec s as ⟨r, hd⟩
  cases r with
  | Err e =>
    question
    exact steps_decodeW _ hd (fun hl hq =>
      Or.inr (Or.inr (Or.inl ⟨hl, ht, fun b hb => hq b (whole_run hw ht hs hb)⟩)))
  | Ok cr =>
    obtain ⟨vs, hrun, hh⟩ := hd
    question
    rw [hrun, decoded_ok, onCertificateRequest_eq, empty_ok, hh.context]
    simp only [bind_ok]
    by_cases h0 : vs.context.size = 0
    · rw [ite_of_pos (by simpa using h0), ensure_true (by simpa using h0)]
      step with find_spec _ _ _ hh.extensions messages.extension_type.SIGNATURE_ALGORITHMS as ⟨o, ho⟩
      rw [show messages.extension_type.SIGNATURE_ALGORITHMS.val = 13 from by
        simp [messages.extension_type.SIGNATURE_ALGORITHMS]] at ho
      cases hf : Tls.Spec.findExtension 13 vs.extensions with
      | none =>
        rw [hf] at ho; subst ho
        simp only [core.option.Option.is_none, Option.isNone_none, ite_true, WP.spec_ok]
        exact steps_ensure rfl rfl _
      | some v =>
        rw [hf] at ho; obtain ⟨t, rfl, -⟩ := ho
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ite_false]
        rw [ensure_true (show (some v).isSome = true from rfl)]
        step with update_spec hlaw hr.trans msg (Or.inl hr.two) hw.short (by omega) as ⟨t, hta, htr⟩
        exact ⟨_, rfl, _, rfl, { hr with
          trans := htr, two := by simp; have := hr.two; omega, requested := rfl }⟩
    · rw [ite_of_neg (by simpa using h0)]
      simp only [error.Error.illegal, bind_ok, WP.spec_ok]
      exact steps_ensure (by simpa using h0) rfl _

/-- The state after the server's Certificate: the keys, and the certificate octets `spans` finds. -/
def ChainRep {P V H K E D : Type} (Abs : suite.HashAlg → List Std.U8 → H → Prop)
    (env : handshake.Env P V) (w : handshake.WaitCertificateVerify P H K E D)
    (n : Tls.Spec.Negotiated) (chain : List ByteArray) : Prop :=
  NegRep Abs env w.keys n ∧ ∃ body : Slice Std.U8, alloc.vec.Vec.deref w.certificate = body ∧
    ∃ es, SpansOk body w.spans es ∧ es ≠ [] ∧ chain = es.map (·.certData)

/-- `certificate`: section 4.5.1 in `WAIT_CERT_CR` and `WAIT_CERT`. -/
theorem certificate_spec {P V H K E D : Type} {inst : provider.Provider P H K E D}
    {env : handshake.Env P V}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} (hlaw : HashLaw inst env.p Abs)
    {k : handshake.Keys P H K E D} {n : Tls.Spec.Negotiated} (hr : NegRep Abs env k n)
    (hfew : n.messages.length ≤ 15) (msg : Slice Std.U8) (hw : Whole msg.val) (ht : (bs msg.val)[0]!.toNat = 11) :
    handshake.certificate inst k msg ⦃ res =>
      StepsW (Beyond · (bs msg.val)) (fun st (x : Tls.Spec.Negotiated × List ByteArray) =>
          ∃ w, st = .WaitCertificateVerify w ∧ ChainRep Abs env w x.1 x.2)
        ((Tls.Spec.decoded (Tls.Spec.decodeMessage 11 Tls.Spec.decodeCertificateBody
          (bs msg.val))).bind fun c =>
            Tls.Spec.onCertificate n (bs msg.val) c) res ⦄ := by
  rw [decode_whole 11 _ msg.val hw ht]
  unfold handshake.certificate
  step with body_spec msg hw as ⟨s, hs⟩
  rw [← hs]
  obtain ⟨o, ho, hoo⟩ := hr.offer
  simp only [ho, bind_ok]
  step with decode_certificate_spec s o.extensions as ⟨r, hd⟩
  cases r with
  | Err e =>
    question
    exact steps_decodeW _ hd (fun hl hq =>
      Or.inr (Or.inr (Or.inr ⟨hl, ht, fun b hb => hq b (whole_run hw ht hs hb)⟩)))
  | Ok c =>
    obtain ⟨vs, hrun, hh⟩ := hd
    question
    rw [hrun, decoded_ok, onCertificate_eq, empty_ok, hh.context]
    simp only [bind_ok]
    by_cases h0 : vs.context.size = 0
    · rw [ite_of_pos (by simpa using h0), ensure_true (by simpa using h0)]
      have hl : (c.chain.spans.len = 0#usize) ↔ vs.entries = [] := by
        rw [← List.length_eq_zero_iff, ← hh.spans.len]
        exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.val_eq_imp _ _ h⟩
      simp only [messages.Chain.is_empty, bind_ok]
      by_cases he : vs.entries = []
      · rw [ite_of_pos (by simpa using hl.mpr he)]
        simp only [WP.spec_ok]
        exact steps_ensure (show (!vs.entries.isEmpty) = false from by simp [he]) rfl _
      · rw [ite_of_neg (by simpa using fun h => he (hl.mp h)), ensure_true (by simpa using he)]
        have hx : (vs.entries.all fun e => e.extensions.all fun x =>
            n.offer.extensionTypes.contains x.type) = !c.unoffered_extension := by
          rw [hh.extensions, anyUnoffered, List.not_any_eq_all_not, ← hoo]
          simp [offerOf, allOffered]
        cases hce : c.unoffered_extension with
        | true =>
          rw [hce] at hx
          simp only [ite_true, WP.spec_ok]
          exact steps_ensure hx rfl _
        | false =>
          rw [hce] at hx
          rw [ensure_true hx]
          simp only [messages.Chain.impl.spans, bind_ok, Bool.false_eq_true, ite_false]
          step with update_spec hlaw hr.trans msg (Or.inl hr.two) hw.short (by omega) as ⟨t, hta, htr⟩
          step with alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (by
            simp [core.clone.CloneU8]) as ⟨v, hv⟩
          refine ⟨_, rfl, _, rfl, { hr with trans := htr, two := by simp; have := hr.two; omega },
            s, Slice.ext _ _ (by rw [hv]; simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]), _, hh.spans, he,
            rfl⟩
    · rw [ite_of_neg (by simpa using h0)]
      simp only [error.Error.illegal, bind_ok, WP.spec_ok]
      exact steps_ensure (by simpa using h0) rfl _

/-- `check_certificate_verify`: the three requirements of section 4.5.2, in the order the
specification makes them. -/
theorem check_certificate_verify_spec {P V H K E D Pk : Type} {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D} {env : handshake.Env P V}
    {auth : Tls.Spec.Authentication Pk} {rel : x509_verify.signature.PublicKey → Pk → Prop}
    (hauth : AuthLaw inst vinst env auth rel) (schemes : Slice Std.U16)
    (key : x509_verify.signature.PublicKey) (key' : Pk) (hkey : rel key key') (code : Std.U16)
    (signature th : Slice Std.U8) (h : th.length ≤ 48) (hsig : signature.length < 2 ^ 16) :
    verify.check_certificate_verify inst.x509_verifysignatureVerifierInst env.p schemes key code
      signature th ⦃ res =>
      let offered := (nats schemes).contains code.val
      let fits := (auth.kind key').schemes.contains code.val
      let holds := auth.verify key' code.val
        (Tls.Spec.certificateVerifyContent true (bs th.val)) (bs signature.val)
      match res with
      | .Ok _ => offered = true ∧ fits = true ∧ holds = true
      | .Err e => (offered = false ∧ errAlert e = some .illegalParameter) ∨
        (offered = true ∧ fits = false ∧ errAlert e = some .illegalParameter) ∨
        (offered = true ∧ fits = true ∧ holds = false ∧ errAlert e = some .decryptError) ⦄ := by
  unfold verify.check_certificate_verify
  simp only [lift, bind_ok, contains16]
  cases hof : (nats schemes).contains code.val with
  | false =>
    simp only [Bool.false_eq_true, ite_false, error.Error.illegal, bind_ok, WP.spec_ok]
    exact Or.inl ⟨trivial, rfl⟩
  | true =>
    obtain ⟨o, ho, hfit⟩ := scheme_fits code key
    rw [← hauth.kind key key' hkey] at hfit
    rw [ho]
    simp only [ite_true, bind_ok]
    cases o with
    | none =>
      simp only [error.Error.illegal, bind_ok, WP.spec_ok]
      exact Or.inr (Or.inl ⟨trivial, hfit.symm, rfl⟩)
    | some scheme =>
      dsimp only
      step with content_spec th (Array.repeat 146#usize 0#u8) h as ⟨n, content, hn, hcontent⟩
      obtain ⟨oct, hoct⟩ : ∃ oct, x509_verify.signature.PublicKey.octets key = ok oct := by
        rcases key with _ | _ | _ | _ <;> exact ⟨_, rfl⟩
      rw [hoct]; simp only [bind_ok]
      step as ⟨s2, hs2, hs2l⟩
      step with hauth.verify key key' code scheme s2 signature hkey ho (by scalar_tac) hsig oct hoct
        as ⟨b, hb⟩
      have hs2 : bs s2.val = Tls.Spec.certificateVerifyContent true (bs th.val) := by
        rw [hs2]; simpa using hcontent
      rw [hs2] at hb
      cases b with
      | true =>
        simp only [ite_true, WP.spec_ok]
        exact ⟨hfit.symm, hb.symm⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
        exact Or.inr (Or.inr ⟨hfit.symm, hb.symm, rfl⟩)

theorem onCertificateVerify_eq {K : Type} (cfg : Tls.Spec.ClientConfig K)
    (n : Tls.Spec.Negotiated) (chain : List ByteArray) (m : ByteArray)
    (cv : Tls.Spec.CertificateVerify) :
    Tls.Spec.onCertificateVerify cfg n chain m cv =
      (cfg.auth.authenticate chain).bind fun key =>
      (Tls.Spec.ensure (cfg.signatureAlgorithms.contains cv.algorithm) .illegalParameter).bind
        fun _ =>
      (Tls.Spec.ensure ((cfg.auth.kind key).schemes.contains cv.algorithm) .illegalParameter).bind
        fun _ =>
      (Tls.Spec.ensure (cfg.auth.verify key cv.algorithm (Tls.Spec.certificateVerifyContent true
        (Tls.Spec.transcriptHash n.suite.hash n.messages)) cv.signature) .decryptError).bind
        fun _ => .ok { n with messages := n.messages ++ [m] } := rfl

/-- `certificate_verify`: section 4.5.2 in `WAIT_CV`. -/
theorem certificate_verify_spec {P V H K E D Pk : Type} {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D} {env : handshake.Env P V}
    {cfg : Tls.Spec.ClientConfig Pk} {rel : x509_verify.signature.PublicKey → Pk → Prop}
    (hauth : AuthLaw inst vinst env cfg.auth rel)
    (hsigs : cfg.signatureAlgorithms = nats env.schemes)
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} (hlaw : HashLaw inst env.p Abs)
    {w : handshake.WaitCertificateVerify P H K E D} {n : Tls.Spec.Negotiated}
    {chain : List ByteArray} (hr : ChainRep Abs env w n chain)
    (hfew : n.messages.length ≤ 15) (msg : Slice Std.U8) (hw : Whole msg.val) (ht : (bs msg.val)[0]!.toNat = 15) :
    handshake.certificate_verify inst vinst w env msg ⦃ res =>
      StepsW (fun e => AuthFails vinst env e ∧ LocalErr e) (fun st n' => ∃ k', st = .WaitFinished k' ∧ NegRep Abs env k' n')
        ((Tls.Spec.decoded (Tls.Spec.decodeMessage 15 Tls.Spec.decodeCertificateVerifyBody
          (bs msg.val))).bind fun cv =>
            Tls.Spec.onCertificateVerify cfg n chain (bs msg.val) cv) res ⦄ := by
  obtain ⟨hr, body, hbody, es, hes, hne, rfl⟩ := hr
  rw [decode_whole 15 _ msg.val hw ht]
  unfold handshake.certificate_verify
  step with body_spec msg hw as ⟨s, hs⟩
  rw [← hs]
  step with decode_certificate_verify_spec s as ⟨r, hd⟩
  cases r with
  | Err e =>
    question
    exact steps_decodeW _ hd (fun h _ => h.elim)
  | Ok cv =>
    obtain ⟨v, hrun, hsch, hsig, hshort⟩ := hd
    question
    rw [hrun, decoded_ok, onCertificateVerify_eq, hbody]
    simp only [messages.Chain.new, bind_ok]
    step with self_spec (hauth.chain ⟨body, w.spans⟩ es hes hne) as ⟨r1, ha, hcall⟩
    cases r1 with
    | Err e =>
      question
      rcases ha with ⟨a, hx, he⟩ | hl
      · rw [hx]; exact Or.inl ⟨a, rfl, he⟩
      · exact Or.inr ⟨⟨_, hcall⟩, hl⟩
    | Ok key =>
      obtain ⟨key', hx, hkey⟩ := ha
      question
      rw [hx]
      simp only [ok_bind']
      step with current_spec hlaw hr.trans as ⟨d, hdl, hd48, hdb⟩
      step with digest_bytes hd48 as ⟨th, hthl, hth⟩
      step with check_certificate_verify_spec hauth env.schemes key key' hkey cv.scheme cv.signature th
        (by omega) hshort as ⟨r2, hc⟩
      rw [← hth] at hdb
      rw [hsch, hsig, hdb, ← hsigs] at hc
      cases r2 with
      | Err e =>
        question
        rcases hc with ⟨h1, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, h2, h3, he⟩
        · exact steps_ensure h1 he _
        · rw [ensure_true h1]; exact steps_ensure h2 he _
        · rw [ensure_true h1, ensure_true h2]; exact steps_ensure h3 he _
      | Ok u =>
        obtain ⟨h1, h2, h3⟩ := hc
        question
        step with update_spec hlaw hr.trans msg (Or.inl hr.two) hw.short (by omega) as ⟨t, hta, htr⟩
        rw [ensure_true h1, ensure_true h2, ensure_true h3]
        exact ⟨_, rfl, _, rfl, { hr with trans := htr, two := by simp; have := hr.two; omega }⟩

set_option maxHeartbeats 2000000 in
/-- `encrypted_extensions`: section 4.4.1 in `WAIT_EE`. -/
theorem encrypted_extensions_spec {P V H K E D : Type} {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D} {env : handshake.Env P V}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} (hlaw : HashLaw inst env.p Abs)
    {k : handshake.Keys P H K E D} {n : Tls.Spec.Negotiated} (hr : NegRep Abs env k n)
    (hfew : n.messages.length ≤ 15) (msg : Slice Std.U8) (hw : Whole msg.val) (ht : (bs msg.val)[0]!.toNat = 8) :
    handshake.encrypted_extensions inst vinst k env msg ⦃ res =>
      StepsW (Beyond · (bs msg.val)) (fun st n' => ∃ k', st = .WaitCertificateOrRequest k' ∧ NegRep Abs env k' n')
        ((Tls.Spec.decoded (Tls.Spec.decodeMessage 8 Tls.Spec.decodeEncryptedExtensionsBody
          (bs msg.val))).bind fun ee =>
            Tls.Spec.onEncryptedExtensions (alpnList env) n (bs msg.val) ee) res ⦄ := by
  rw [decode_whole 8 _ msg.val hw ht]
  unfold handshake.encrypted_extensions
  step with body_spec msg hw as ⟨s, hs⟩
  rw [← hs]
  step with decode_encrypted_extensions_spec s as ⟨r, hd⟩
  cases r with
  | Err e =>
    question
    exact steps_decodeW _ hd (fun hl hq =>
      Or.inr (Or.inl ⟨hl, ht, fun b hb => hq b (whole_run hw ht hs hb)⟩))
  | Ok ee =>
    obtain ⟨vs, hrun, hh⟩ := hd
    question
    rw [hrun]
    obtain ⟨o, ho, hof⟩ := hr.offer
    rw [ho]; simp only [bind_ok]
    step with check_encrypted_extensions_spec o none ee vs hh as ⟨r1, hc⟩
    rw [hof] at hc
    show _ ⦃ res => StepsW (Beyond · (bs msg.val)) _ (Tls.Spec.onEncryptedExtensions _ _ _ vs) res ⦄
    unfold Tls.Spec.onEncryptedExtensions
    cases hck : Tls.Spec.checkEncryptedExtensions n.offer none vs with
    | error a =>
      cases r1 with
      | Ok _ => rw [show (Option.map _ none : Option Nat) = none from rfl, hck] at hc; exact hc.elim
      | Err e =>
        rw [show (Option.map _ none : Option Nat) = none from rfl, hck] at hc
        question
        exact Or.inl ⟨a, rfl, hc⟩
    | ok u =>
      cases r1 with
      | Err _ => rw [show (Option.map _ none : Option Nat) = none from rfl, hck] at hc; exact hc.elim
      | Ok ch =>
      rw [show (Option.map _ none : Option Nat) = none from rfl, hck] at hc
      have hc : ch.map (fun n => bs n.val) = alpnOf vs := hc
      question
      show _ ⦃ res => StepsW (Beyond · (bs msg.val)) _ (match alpnOf vs with
        | none => .ok { n with messages := n.messages ++ [bs msg.val] }
        | some p => (Tls.Spec.ensure ((alpnList env).contains p) .illegalParameter).bind fun _ =>
            .ok { n with messages := n.messages ++ [bs msg.val], alpn := some p }) res ⦄
      rw [← hc]
      cases ch with
      | none =>
        step with update_spec hlaw hr.trans msg (Or.inl hr.two) hw.short (by omega) as ⟨t, hta, htr⟩
        exact ⟨_, rfl, _, rfl, { hr with trans := htr, two := by simp; have := hr.two; omega }⟩
      | some q =>
        dsimp only [Option.map_some]
        step with position_spec env.config.alpn q as ⟨o1, hp⟩
        cases o1 with
        | none =>
          simp only at hp
          simp only [error.Error.illegal, bind_ok, WP.spec_ok]
          exact Or.inl ⟨_, by rw [show (alpnList env).contains _ = false from hp]; rfl, rfl⟩
        | some i =>
          simp only at hp
          have hmem : (alpnList env).contains (bs q.val) = true := by
            rw [List.contains_iff_mem]
            exact List.mem_map.mpr ⟨q, List.mem_of_getElem? hp, rfl⟩
          rw [hmem]
          step with update_spec hlaw hr.trans msg (Or.inl hr.two) hw.short (by omega) as ⟨t, hta, htr⟩
          exact ⟨_, rfl, _, rfl, { hr with
            trans := htr, two := by simp; have := hr.two; omega, alpn := ⟨q, hp, rfl⟩ }⟩

end TlsClient.SessionP
