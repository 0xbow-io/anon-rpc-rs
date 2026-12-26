import TlsClient.Proofs.Ske12

/-!
# The TLS 1.2 server's CertificateRequest

`handshake::certificate_request` against `Tls.Spec.Tls12.onCertificateRequest12` (RFC 5246
section 7.4.4). The client walks the `DistinguishedName` entries of `certificate_authorities`, which
it never uses otherwise, so it accepts exactly the messages the specification accepts, and refuses
every other with the specification's alert.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.Req12P

open TlsClient.CodecP TlsClient.MessageP TlsClient.RecordP TlsClient.Hello12P
open Tls.Spec (Decoder DecodeError Cursor)
open Tls.Spec.Tls12 (decodeCertificateRequest12 certificateRequestFields decodeDistinguishedName
  onCertificateRequest12)

/-! ## The strict reading -/

theorem strict_run (c : Cursor) :
    StateT.run decodeCertificateRequest12 c =
      match StateT.run certificateRequestFields c with
      | .ok (cas, c') => match Decoder.run (Decoder.many decodeDistinguishedName) cas with
        | .ok _ => .ok ((), c')
        | .error e => .error e
      | .error e => .error e := by
  simp only [decodeCertificateRequest12, certificateRequestFields, Decoder.vectorOf, run_bind,
    run_within, run_pure]
  cases StateT.run (Decoder.vector 1 (2 ^ 8 - 1)) c with
  | error e => rfl
  | ok p =>
  obtain ⟨_, c1⟩ := p
  simp only
  cases StateT.run (Decoder.u16Vector 2 (2 ^ 16 - 2)) c1 with
  | error e => rfl
  | ok p =>
  obtain ⟨_, c2⟩ := p
  simp only
  cases StateT.run (Decoder.vector 0 (2 ^ 16 - 1)) c2 with
  | error e => rfl
  | ok p =>
  obtain ⟨cas, c3⟩ := p
  simp only
  cases Decoder.run (Decoder.many decodeDistinguishedName) cas <;> rfl

/-- Every refusal of the names' list is a `decode_error`. -/
theorem names_alert {b : ByteArray} {de : DecodeError}
    (h : Decoder.run (Decoder.many decodeDistinguishedName) b = .error de) :
    de.alert = .decodeError := by
  rw [decoder_run] at h
  cases hm : StateT.run (Decoder.many decodeDistinguishedName) ⟨b, 0⟩ with
  | ok p =>
    obtain ⟨_, c⟩ := p
    rw [hm] at h
    simp only at h
    split_ifs at h
    cases h; rfl
  | error e =>
    rw [hm] at h
    cases h
    rw [many_run] at hm
    have := Cert12P.manyAux_not_illegal _ (fun _ _ hv => Cert12P.vector_not_illegal hv)
      (fun c x c' hv => by
        obtain ⟨hb, hp, hle, _, hf, _⟩ := vector_pos hv
        simp only [left, hb, Cert12P.lw16] at hp ⊢; omega) _ _ _ _ hm
    cases de <;> first | rfl | exact absurd rfl this

/-- `distinguished_names`: section 7.4.4's `DistinguishedName certificate_authorities` walked
name by name, each `opaque DistinguishedName<1..2^16-1>`. -/
theorem distinguished_names_spec (list : Slice Std.U8) :
    tls12.messages.distinguished_names list ⦃ res => match res with
      | .Ok _ => ∃ xs, Decoder.run (Decoder.many decodeDistinguishedName) (bs list.val) = .ok xs
      | .Err e => ∃ de, Decoder.run (Decoder.many decodeDistinguishedName) (bs list.val) =
          .error de ∧ errAlert e = some de.alert ⦄ := by
  unfold tls12.messages.distinguished_names tls12.messages.distinguished_names_loop
  rw [new_eq]
  simp only [bind_ok]
  have hstart : cur (start list) = ⟨bs list.val, 0⟩ := rfl
  apply loop.spec_decr_nat (fun r : codec.Reader => r.input.length - r.pos.val)
    (fun r => ∃ xs, After decodeDistinguishedName (cur (start list)) (cur r) xs ∧
      r.input = list ∧ Wf r)
  · rintro r ⟨xs, haf, hin, hwf⟩
    unfold tls12.messages.distinguished_names_loop.body
    by_cases he : r.pos.val = r.input.length
    · have hb : r.pos = Slice.len r.input := UScalar.val_eq_imp _ _ (by rw [he]; simp)
      simp only [codec.Reader.is_empty, hb, decide_true, ite_true, bind_ok, WP.spec_ok]
      refine ⟨xs, ?_⟩
      unfold After at haf
      rw [decoder_run, ← hstart, haf, many_nil _ _ (by rw [left_cur]; omega)]
      have : (cur r).pos = (bs list.val).size := by
        simp only [cur, bs_size]; rw [he, hin]
      simp [this]
    · have hb : r.pos ≠ Slice.len r.input := by
        intro hb; apply he; rw [hb]; simp
      have hlt : r.pos.val < r.input.length := by unfold Wf at hwf; omega
      simp only [codec.Reader.is_empty, hb, decide_false, bind_ok, Bool.false_eq_true, ite_false]
      apply WP.spec_bind (vector_reads r 2#usize 1#usize 65535#usize 1 (2 ^ 16 - 1) hwf rfl rfl rfl)
      rintro ⟨res, r1⟩ h
      try simp only [uncurry_apply_pair]
      have hne : left (cur r) ≠ 0 := by rw [left_cur]; omega
      unfold After at haf
      cases res with
      | Err e =>
        obtain ⟨de, hrun, hal⟩ := h
        question
        try simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          WP.spec_ok]
        refine ⟨de, ?_, hal⟩
        rw [decoder_run, ← hstart, haf, many_err decodeDistinguishedName _ de hne hrun]
      | Ok v =>
        obtain ⟨x, hrun, -, hin1, hw1⟩ := h
        question
        have hl : left (cur r1) < left (cur r) := by
          obtain ⟨hb', hp, hle, _, hf, _⟩ := vector_pos hrun
          rw [Cert12P.lw16] at hp
          unfold left; rw [hb', hp]; rw [hp] at hle; omega
        refine ⟨⟨xs ++ [x], ?_, hin1.trans hin, hw1⟩, ?_⟩
        · unfold After; exact (After.snoc haf hrun hl)
        · rw [left_cur, left_cur] at hl
          have := congrArg (fun s : Slice Std.U8 => s.val.length) hin1
          try simp only at this
          try simp only [Slice.length] at hl ⊢
          omega
  · exact ⟨[], After.refl _ _, rfl, start_wf _⟩

/-- `decode_certificate_request` against section 7.4.4: the body is accepted exactly when the
specification accepts it, and refused otherwise with the specification's alert. -/
theorem decode_certificate_request12_spec (body : Slice Std.U8) :
    tls12.messages.decode_certificate_request body ⦃ res => match res with
      | .Ok _ => Decoder.run decodeCertificateRequest12 (bs body.val) = .ok ()
      | .Err e => ∃ de, Decoder.run decodeCertificateRequest12 (bs body.val) = .error de ∧
          errAlert e = some de.alert ⦄ := by
  unfold tls12.messages.decode_certificate_request
  rw [new_eq]
  simp only [bind_ok]
  have hc0 : (⟨bs body.val, 0⟩ : Cursor) = cur (start body) := rfl
  apply WP.spec_bind (vector_reads (start body) 1#usize 1#usize 255#usize 1 (2 ^ 8 - 1)
    (start_wf body) rfl rfl rfl)
  rintro ⟨r1, r2⟩ h
  cases r1 with
  | Err e =>
    obtain ⟨de, hrun, he⟩ := h
    question
    refine ⟨de, ?_, he⟩
    rw [decoder_run, hc0, strict_run]
    simp only [certificateRequestFields, run_bind, hrun]
  | Ok v1 =>
  obtain ⟨b1, hrun1, -, hin1, hw1⟩ := h
  question
  apply WP.spec_bind (vector_reads r2 2#usize 2#usize 65534#usize 2 (2 ^ 16 - 2) hw1 rfl rfl rfl)
  rintro ⟨r3, r4⟩ h
  cases r3 with
  | Err e =>
    obtain ⟨de, hrun, he⟩ := h
    question
    refine ⟨de, ?_, he⟩
    rw [decoder_run, hc0, strict_run]
    simp only [certificateRequestFields, Decoder.u16Vector, run_bind, hrun1, hrun]
  | Ok v =>
  obtain ⟨b, hrun3, hv, hin3, hw3⟩ := h
  question
  step as ⟨i, hi⟩
  simp only [Slice.len_val, Slice.length] at hi
  have hbs : b.size = v.val.length := by rw [← hv]; simp
  split
  · rename_i hne
    simp only [error.Error.decode, bind_ok, WP.spec_ok]
    refine ⟨.notMultiple, ?_, rfl⟩
    have : ¬ b.size % 2 = 0 := by
      rw [hbs, ← hi]; intro h0; apply absurd hne; simp [h0]
    rw [decoder_run, hc0, strict_run]
    simp only [certificateRequestFields, Decoder.u16Vector, run_bind, hrun1, hrun3, run_require,
      this, decide_false]
    rfl
  · rename_i heq
    have h0 : b.size % 2 = 0 := by
      rw [hbs, ← hi]; simp at heq; rw [heq]
    obtain ⟨xs, hxs⟩ := many_u16 (b.size / 2) ⟨b, 0⟩ (show b.size - 0 = _ by omega)
      (Nat.zero_le _)
    have hU : StateT.run (Decoder.u16Vector 2 (2 ^ 16 - 2)) (cur r2) = .ok (xs, cur r4) := by
      rw [Decoder.u16Vector, run_bind_ok hrun3, run_bind, run_require]
      simp only [h0, decide_true, ite_true, run_within, decoder_run, hxs]
    apply WP.spec_bind (vector_reads r4 2#usize 0#usize 65535#usize 0 (2 ^ 16 - 1) hw3 rfl rfl rfl)
    rintro ⟨r5, r6⟩ h
    cases r5 with
    | Err e =>
      obtain ⟨de, hrun, he⟩ := h
      question
      refine ⟨de, ?_, he⟩
      rw [decoder_run, hc0, strict_run]
      simp only [certificateRequestFields, run_bind, hrun1, hU, hrun]
    | Ok cas =>
    obtain ⟨cb, hrun5, hv1, hin5, hw5⟩ := h
    question
    have hin : r6.input = body := by rw [hin5, hin3, hin1]; rfl
    have hF : StateT.run certificateRequestFields (cur (start body)) = .ok (cb, cur r6) := by
      simp only [certificateRequestFields, run_bind, hrun1, hU, hrun5]
    apply WP.spec_bind (distinguished_names_spec cas)
    rintro rn hn
    cases rn with
    | Err e =>
      obtain ⟨de, hm, hal⟩ := hn
      question
      try simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        WP.spec_ok]
      refine ⟨de, ?_, hal⟩
      rw [decoder_run, hc0, strict_run, hF]
      simp only
      rw [← hv1, hm]
    | Ok u =>
      obtain ⟨xs, hm⟩ := hn
      question
      apply WP.spec_mono (ends hin)
      intro f hf
      cases f with
      | Ok u =>
        rw [decoder_run, hc0, strict_run, hF]
        simp only
        rw [← hv1, hm]
        simp only
        rw [ite_of_pos hf]
      | Err e =>
        refine ⟨.trailingBytes, ?_, hf.2⟩
        rw [decoder_run, hc0, strict_run, hF]
        simp only
        rw [← hv1, hm]
        simp only
        rw [ite_of_neg hf.1]

/-- The same theorem under its earlier name, which the targets' carry lists still use. -/
theorem decode_fields_spec (body : Slice Std.U8) :
    tls12.messages.decode_certificate_request body ⦃ res => match res with
      | .Ok _ => Decoder.run decodeCertificateRequest12 (bs body.val) = .ok ()
      | .Err e => ∃ de, Decoder.run decodeCertificateRequest12 (bs body.val) = .error de ∧
          errAlert e = some de.alert ⦄ :=
  decode_certificate_request12_spec body

/-! ## The message -/

section Handshake

open TlsClient.ScheduleP TlsClient.Flight12P

variable {P H K E D : Type} {inst : prf.PrfProvider P H K E D} {p : P}
  {Abs : suite.HashAlg → List Std.U8 → H → Prop}

/-- `s` with the request noted and the transcript `t`. -/
def requested (s : tls12.handshake.WaitDone P H K E D) (t : transcript.Transcript H) :
    tls12.handshake.WaitDone P H K E D :=
  { s with base := { s.base with transcript := t }, certificate_requested := true }

/-- What `certificate_request` leaves: on success, a message the specification accepts, and the
state with the request noted and `msg` absorbed; on a refusal, the specification's alert. -/
def ReqOut (Abs : suite.HashAlg → List Std.U8 → H → Prop) (s : tls12.handshake.WaitDone P H K E D)
    (m : List Std.U8) (msg : Slice Std.U8) :
    core.result.Result (tls12.handshake.State12 P H K E D) error.Error → Prop
  | .Ok st => onCertificateRequest12 (bs msg.val) = .ok () ∧
      ∃ w, st = .WaitDone w ∧
        w = requested s w.base.transcript ∧
        w.base.transcript.alg = s.base.transcript.alg ∧
        Abs s.base.transcript.alg (m ++ msg.val) w.base.transcript.hash
  | .Err e => ∃ a, onCertificateRequest12 (bs msg.val) = .error a ∧ errAlert e = some a

/-- `certificate_request`: RFC 5246 section 7.4.4's CertificateRequest. -/
theorem certificate_request_spec12 (hlaw : HashLaw inst.providerProviderInst p Abs)
    (s : tls12.handshake.WaitDone P H K E D) (m : List Std.U8)
    (habs : Abs s.base.transcript.alg m s.base.transcript.hash) (msg : Slice Std.U8)
    (hlen : m.length + msg.length < 2 ^ 64) :
    tls12.handshake.certificate_request inst s msg ⦃ r => ReqOut Abs s m msg r ⦄ := by
  unfold tls12.handshake.certificate_request
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  by_cases h4 : 4 ≤ msg.length
  · have h4' : (4#usize : Std.Usize) ≤ Slice.length msg := by simpa using h4
    have h4m : 4 ≤ (bs msg.val).size := by simpa [Slice.length] using h4
    simp only [h4', ite_true, bind_ok]
    have hbody : (bs msg.val).extract 4 (bs msg.val).size = bs (msg.drop 4#usize).val := by
      rw [show (msg.drop 4#usize).val = msg.val.drop 4 by simp [Slice.drop], Cert12P.bs_drop]
    have hon : onCertificateRequest12 (bs msg.val) =
        match Decoder.run decodeCertificateRequest12 (bs (msg.drop 4#usize).val) with
        | .ok () => .ok ()
        | .error e => .error e.alert := by
      unfold onCertificateRequest12
      rw [ensure_true' h4m, ex_ok_bind, hbody]
      cases Decoder.run decodeCertificateRequest12 (bs (msg.drop 4#usize).val) <;> rfl
    step with decode_certificate_request12_spec (msg.drop 4#usize) as ⟨r, hd⟩
    cases r with
    | Err e =>
      obtain ⟨de, hrun, he⟩ := hd
      question
      exact ⟨de.alert, by rw [hon, hrun], he⟩
    | Ok u =>
      question
      step with tupdate_spec hlaw habs msg hlen as ⟨t, hta, htm⟩
      exact ⟨by rw [hon, hd], _, rfl, rfl, hta, htm⟩
  · have h4' : ¬ (4#usize : Std.Usize) ≤ Slice.length msg := by simpa using h4
    simp only [h4', ite_false, bind_ok, tls12.handshake.unexpected, error.Error.unexpected,
      WP.spec_ok]
    refine ⟨.unexpectedMessage, ?_, rfl⟩
    unfold onCertificateRequest12
    rw [ensure_false' (by simpa [Slice.length] using h4), ex_err_bind]

end Handshake

end TlsClient.Req12P
