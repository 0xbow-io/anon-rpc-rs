import TlsClient.Proofs.Ske12

/-!
# The TLS 1.2 server's CertificateRequest

`handshake::certificate_request` against `Tls.Spec.Tls12.onCertificateRequest12` (RFC 5246
section 7.4.4). The client reads `certificate_authorities` as the octets of its vector and does not
walk the `DistinguishedName` entries inside it, which it never uses. So it accepts every message
the specification accepts, with the same effect, refuses with the specification's alert every
message it refuses, and accepts besides only the bodies of `CaListMalformed`.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.Req12P

open TlsClient.CodecP TlsClient.MessageP TlsClient.RecordP TlsClient.Hello12P
open Tls.Spec (Decoder DecodeError Cursor)
open Tls.Spec.Tls12 (decodeCertificateRequest12 certificateRequestFields decodeDistinguishedName
  CaListMalformed onCertificateRequest12)

/-- `decode_certificate_request` reads section 7.4.4's three fields, the last as octets. -/
theorem decode_fields_spec (body : Slice Std.U8) :
    tls12.messages.decode_certificate_request body ⦃ res => match res with
      | .Ok _ => ∃ cas, Decoder.run certificateRequestFields (bs body.val) = .ok cas
      | .Err e => ∃ de, Decoder.run certificateRequestFields (bs body.val) = .error de ∧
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
    rw [decoder_run, hc0]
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
    rw [decoder_run, hc0]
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
    rw [decoder_run, hc0]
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
      rw [decoder_run, hc0]
      simp only [certificateRequestFields, run_bind, hrun1, hU, hrun]
    | Ok cas =>
    obtain ⟨cb, hrun5, -, hin5, hw5⟩ := h
    question
    have hin : r6.input = body := by rw [hin5, hin3, hin1]; rfl
    have hF : StateT.run certificateRequestFields (cur (start body)) = .ok (cb, cur r6) := by
      simp only [certificateRequestFields, run_bind, hrun1, hU, hrun5]
    apply WP.spec_mono (ends hin)
    intro f hf
    cases f with
    | Ok u =>
      refine ⟨cb, ?_⟩
      rw [decoder_run, hc0, hF]
      simp only
      rw [ite_of_pos hf]
    | Err e =>
      refine ⟨.trailingBytes, ?_, hf.2⟩
      rw [decoder_run, hc0, hF]
      simp only
      rw [ite_of_neg hf.1]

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

/-- `decode_certificate_request` against section 7.4.4: a body the specification accepts is
accepted; a body refused is refused by the specification with the same alert; and a body the
client accepts that the specification refuses is `CaListMalformed`. -/
theorem decode_certificate_request12_spec (body : Slice Std.U8) :
    tls12.messages.decode_certificate_request body ⦃ res => match res with
      | .Ok _ => Decoder.run decodeCertificateRequest12 (bs body.val) = .ok () ∨
          CaListMalformed (bs body.val)
      | .Err e => ∃ de, Decoder.run decodeCertificateRequest12 (bs body.val) = .error de ∧
          errAlert e = some de.alert ⦄ := by
  apply WP.spec_mono (decode_fields_spec body)
  intro res h
  cases res with
  | Ok u =>
    obtain ⟨cas, h⟩ := h
    have h' := h
    rw [decoder_run] at h'
    cases hF : StateT.run certificateRequestFields ⟨bs body.val, 0⟩ with
    | error e => rw [hF] at h'; cases h'
    | ok p =>
    obtain ⟨cas', c'⟩ := p
    rw [hF] at h'
    simp only at h'
    split_ifs at h' with hpos
    cases h'
    cases hm : Decoder.run (Decoder.many decodeDistinguishedName) cas with
    | ok xs =>
      left
      rw [decoder_run, strict_run, hF]
      simp only [hm, hpos, ite_true]
    | error de => exact Or.inr ⟨cas, de, h, hm⟩
  | Err e =>
    obtain ⟨de, h, he⟩ := h
    have h' := h
    rw [decoder_run] at h'
    cases hF : StateT.run certificateRequestFields ⟨bs body.val, 0⟩ with
    | error e' =>
      rw [hF] at h'
      cases h'
      refine ⟨_, ?_, he⟩
      rw [decoder_run, strict_run, hF]
    | ok p =>
    obtain ⟨cas', c'⟩ := p
    rw [hF] at h'
    simp only at h'
    split_ifs at h' with hpos
    cases h'
    cases hm : Decoder.run (Decoder.many decodeDistinguishedName) cas' with
    | ok xs =>
      refine ⟨.trailingBytes, ?_, he⟩
      rw [decoder_run, strict_run, hF]
      simp only [hm, hpos, ite_false]
    | error de2 =>
      refine ⟨de2, ?_, ?_⟩
      · rw [decoder_run, strict_run, hF]
        simp only [hm]
      · rw [he, names_alert hm]; rfl

/-! ## The message -/

section Handshake

open TlsClient.ScheduleP TlsClient.Flight12P

variable {P H K E D : Type} {inst : prf.PrfProvider P H K E D} {p : P}
  {Abs : suite.HashAlg → List Std.U8 → H → Prop}

/-- `s` with the request noted and the transcript `t`. -/
def requested (s : tls12.handshake.WaitDone P H K E D) (t : transcript.Transcript H) :
    tls12.handshake.WaitDone P H K E D :=
  { s with base := { s.base with transcript := t }, certificate_requested := true }

/-- What `certificate_request` leaves: on success, a message the specification accepts or one
whose body is `CaListMalformed`, and the state with the request noted and `msg` absorbed; on a
refusal, the specification's alert. -/
def ReqOut (Abs : suite.HashAlg → List Std.U8 → H → Prop) (s : tls12.handshake.WaitDone P H K E D)
    (m : List Std.U8) (msg : Slice Std.U8) :
    core.result.Result (tls12.handshake.State12 P H K E D) error.Error → Prop
  | .Ok st => (onCertificateRequest12 (bs msg.val) = .ok () ∨
        4 ≤ msg.length ∧ CaListMalformed ((bs msg.val).extract 4 (bs msg.val).size)) ∧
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
      refine ⟨?_, _, rfl, rfl, hta, htm⟩
      rcases hd with hrun | hmal
      · left; rw [hon, hrun]
      · right; exact ⟨h4, by rw [hbody]; exact hmal⟩
  · have h4' : ¬ (4#usize : Std.Usize) ≤ Slice.length msg := by simpa using h4
    simp only [h4', ite_false, bind_ok, tls12.handshake.unexpected, error.Error.unexpected,
      WP.spec_ok]
    refine ⟨.unexpectedMessage, ?_, rfl⟩
    unfold onCertificateRequest12
    rw [ensure_false' (by simpa [Slice.length] using h4), ex_err_bind]

end Handshake

end TlsClient.Req12P
