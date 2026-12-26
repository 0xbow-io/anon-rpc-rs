import TlsClient.Proofs.Block
import TlsClient.Proofs.Machine
import Tls.Spec.Messages

/-!
# The server's messages (RFC 9846 sections 4.2.3 to 4.7.3)

Each `messages` decoder against its `Tls.Spec` body decoder, for every input: the same bodies
accepted, with the same fields, and every refusal with the specification's alert. The refusals of
the client's alone are its two array bounds, and each theorem says what the specification reads
when one is hit: more than 32 extensions in a block, or more than 17 certificates.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.MessageP

open TlsClient.RecordP (errAlert)
open TlsClient.CodecP
open Tls.Spec (Decoder DecodeError Cursor ExtensionValue)

/-- No refusal of the client's alone. -/
def None_ (_ : error.Error) : Prop := False

/-- `finish` at the end of `data`. -/
theorem ends {r : codec.Reader} {data : Slice Std.U8} (hin : r.input = data) :
    codec.Reader.finish r ⦃ res =>
      match res with
      | .Ok _ => (cur r).pos = (bs data.val).size
      | .Err e => (cur r).pos ≠ (bs data.val).size ∧
          errAlert e = some DecodeError.trailingBytes.alert ⦄ := by
  subst hin
  exact finish_spec r

theorem pow16 : (2 ^ 16 - 1 : Nat) = 65535 := rfl

/-- `decode_certificate_verify`: section 4.5.2's `CertificateVerify`. -/
theorem decode_certificate_verify_spec (body : Slice Std.U8) :
    messages.decode_certificate_verify body ⦃ res =>
      SameX None_ (fun _ _ => True)
        (fun a b => a.scheme.val = b.algorithm ∧ bs a.signature.val = b.signature ∧
          a.signature.length < 2 ^ 16)
        (Decoder.run Tls.Spec.decodeCertificateVerifyBody (bs body.val)) res ⦄ := by
  unfold messages.decode_certificate_verify Tls.Spec.decodeCertificateVerifyBody
  rw [decoder_run, new_eq, show (⟨bs body.val, 0⟩ : Cursor) = cur (start body) from rfl]
  simp only [bind_ok]
  apply WP.spec_bind (u16_spec _ (start_wf body))
  rintro ⟨r1, r2⟩ h
  cases r1 with
  | Err e =>
    obtain ⟨de, hrun, he⟩ := h
    question; rw [run_bind_err hrun]; exact Or.inl ⟨de, rfl, he⟩
  | Ok scheme =>
    obtain ⟨n, hrun, hn, hin, hw⟩ := h
    question; rw [run_bind_ok hrun]
    apply WP.spec_bind (vector_reads r2 _ _ _ 0 (2 ^ 16 - 1) hw rfl rfl rfl)
    rintro ⟨r3, r4⟩ h
    cases r3 with
    | Err e =>
      obtain ⟨de, hrun, he⟩ := h
      question; rw [run_bind_err hrun]; exact Or.inl ⟨de, rfl, he⟩
    | Ok sig =>
      obtain ⟨b, hrun, hb, hin2, _⟩ := h
      question; rw [run_bind_ok hrun, run_pure]
      apply WP.spec_bind (ends (data := body) (hin2.trans hin))
      intro f hf
      cases f with
      | Err e => question; rw [ite_of_neg hf.1]; exact Or.inl ⟨_, rfl, hf.2⟩
      | Ok u =>
        question
        rw [ite_of_pos (show (cur _).pos = (bs body.val).size from hf)]
        refine ⟨_, rfl, hn, hb, ?_⟩
        have hlen := (vector_pos hrun).2.2.2.2.2
        rw [← hb, bs_size] at hlen
        show sig.val.length < _
        omega

/-- `decode_finished`: section 4.5.3's `Finished`, exactly `hash_len` octets. -/
theorem decode_finished_spec (body : Slice Std.U8) (n : Std.Usize) :
    messages.decode_finished body n ⦃ res =>
      SameX None_ (fun _ _ => True) (fun a b => bs a.val = b)
        (Decoder.run (Tls.Spec.decodeFinishedBody n.val) (bs body.val)) res ⦄ := by
  unfold messages.decode_finished Tls.Spec.decodeFinishedBody
  rw [decoder_run, new_eq, show (⟨bs body.val, 0⟩ : Cursor) = cur (start body) from rfl]
  simp only [bind_ok]
  apply WP.spec_bind (take_spec _ n (start_wf body))
  rintro ⟨r1, r2⟩ h
  cases r1 with
  | Err e =>
    obtain ⟨de, hrun, he⟩ := h
    question; rw [hrun]; exact Or.inl ⟨de, rfl, he⟩
  | Ok v =>
    obtain ⟨b, hrun, hb, hin, _⟩ := h
    question; rw [hrun]
    apply WP.spec_bind (ends (data := body) hin)
    intro f hf
    cases f with
    | Err e => question; rw [ite_of_neg hf.1]; exact Or.inl ⟨_, rfl, hf.2⟩
    | Ok u => question; rw [ite_of_pos (show (cur _).pos = (bs body.val).size from hf)]; exact ⟨_, rfl, hb.1⟩

/-- `decode_key_update`: section 4.7.3's `KeyUpdate`. -/
theorem decode_key_update_spec (body : Slice Std.U8) :
    messages.decode_key_update body ⦃ res =>
      SameX None_ (fun _ _ => True) (fun a b => a = decide (b = .updateRequested))
        (Decoder.run Tls.Spec.decodeKeyUpdateBody (bs body.val)) res ⦄ := by
  unfold messages.decode_key_update Tls.Spec.decodeKeyUpdateBody
  rw [decoder_run, new_eq, show (⟨bs body.val, 0⟩ : Cursor) = cur (start body) from rfl]
  simp only [bind_ok]
  apply WP.spec_bind (u8_spec _ (start_wf body))
  rintro ⟨r1, r2⟩ h
  cases r1 with
  | Err e =>
    obtain ⟨de, hrun, he⟩ := h
    question; rw [run_bind_err hrun]; exact Or.inl ⟨de, rfl, he⟩
  | Ok v =>
    obtain ⟨n, hrun, hn, hin, _⟩ := h
    question; rw [run_bind_ok hrun]
    split
    · rename_i hgt
      have hgt' : 1 < v.val := by scalar_tac
      simp only [error.Error.illegal, bind_ok, WP.spec_ok]
      rw [ite_of_neg (by omega : ¬ n = 0), ite_of_neg (by omega : ¬ n = 1)]
      exact Or.inl ⟨.illegal, rfl, rfl⟩
    · rename_i hle
      have hle' : v.val ≤ 1 := by scalar_tac
      apply WP.spec_bind (ends (data := body) hin)
      intro f hf
      by_cases h0 : n = 0
      · have hv : v ≠ 1#u8 := by intro h1; rw [h1] at hn; simp at hn; omega
        rw [ite_of_pos h0, run_pure]
        cases f with
        | Err e => question; rw [ite_of_neg hf.1]; exact Or.inl ⟨_, rfl, hf.2⟩
        | Ok u => question; rw [ite_of_pos (show (cur _).pos = (bs body.val).size from hf)]; exact ⟨_, rfl, by simp [hv]⟩
      · have h1 : n = 1 := by omega
        have hv : v = 1#u8 := UScalar.val_eq_imp _ _ (by rw [hn, h1]; rfl)
        rw [ite_of_neg h0, ite_of_pos h1, run_pure]
        cases f with
        | Err e => question; rw [ite_of_neg hf.1]; exact Or.inl ⟨_, rfl, hf.2⟩
        | Ok u => question; rw [ite_of_pos (show (cur _).pos = (bs body.val).size from hf)]; exact ⟨_, rfl, by simp [hv]⟩

/-- `decode_encrypted_extensions`: section 4.4.1's `EncryptedExtensions`. -/
theorem decode_encrypted_extensions_spec (body : Slice Std.U8) :
    messages.decode_encrypted_extensions body ⦃ res =>
      SameX TooMany (fun _ vs => 32 < vs.length) (Holds .encryptedExtensions)
        (Decoder.run Tls.Spec.decodeEncryptedExtensionsBody (bs body.val)) res ⦄ := by
  unfold messages.decode_encrypted_extensions Tls.Spec.decodeEncryptedExtensionsBody
  rw [decoder_run, new_eq, show (⟨bs body.val, 0⟩ : Cursor) = cur (start body) from rfl]
  simp only [bind_ok]
  apply WP.spec_bind (decode_extensions_spec _ .EncryptedExtensions _ _ 0 (2 ^ 16 - 1) (by simp)
    (start_wf body) rfl rfl rfl)
  rintro ⟨r1, r2⟩ h
  cases r1 with
  | Err e =>
    question
    rcases h with ⟨de, hrun, he⟩ | ⟨hT, hQ⟩
    · exact Or.inl ⟨de, by rw [show Tls.Spec.MessageKind.encryptedExtensions =
        kindOf .EncryptedExtensions from rfl, hrun], he⟩
    · refine Or.inr ⟨hT, fun vs hvs => ?_⟩
      cases hx : StateT.run (Tls.Spec.decodeExtensions .encryptedExtensions 0 (2 ^ 16 - 1))
          (cur (start body)) with
      | error e => rw [hx] at hvs; simp at hvs
      | ok p =>
        rw [hx] at hvs
        simp only at hvs
        split at hvs
        · simp only [Except.ok.injEq] at hvs; rw [← hvs]; exact hQ p.1 p.2 hx
        · simp at hvs
  | Ok e =>
    obtain ⟨vs, hrun, hH, hin, _⟩ := h
    question
    rw [show Tls.Spec.MessageKind.encryptedExtensions = kindOf .EncryptedExtensions from rfl, hrun]
    apply WP.spec_bind (ends (data := body) hin)
    intro f hf
    cases f with
    | Err e => question; rw [ite_of_neg hf.1]; exact Or.inl ⟨_, rfl, hf.2⟩
    | Ok u => question; rw [ite_of_pos (show (cur _).pos = (bs body.val).size from hf)]; exact ⟨_, rfl, hH⟩

/-- A refusal in a body's last field, its extension block. -/
theorem tail_err {α β γ : Type} {X : Decoder β} {f : β → γ} {c : Cursor} {size : Nat}
    {L : error.Error → Prop} {Q : error.Error → β → Prop} {Q' : error.Error → γ → Prop}
    {rel : α → γ → Prop} {e : error.Error}
    (h : (∃ de, StateT.run X c = .error de ∧ errAlert e = some de.alert) ∨
      (L e ∧ ∀ b c', StateT.run X c = .ok (b, c') → Q e b))
    (hf : ∀ b, Q e b → Q' e (f b)) :
    SameX L Q' rel
      (match StateT.run (X >>= fun b => pure (f b)) c with
        | .ok (a, c') => if c'.pos = size then .ok a else .error .trailingBytes
        | .error e => .error e) (.Err e) := by
  rcases h with ⟨de, hrun, he⟩ | ⟨hL, hQ⟩
  · exact Or.inl ⟨de, by rw [run_bind_err hrun], he⟩
  · refine Or.inr ⟨hL, fun v hv => ?_⟩
    cases hx : StateT.run X c with
    | error de => rw [run_bind_err hx] at hv; simp at hv
    | ok p =>
      obtain ⟨b, c'⟩ := p
      rw [run_bind_ok hx, run_pure] at hv
      simp only at hv
      split at hv
      · simp only [Except.ok.injEq] at hv; rw [← hv]; exact hf b (hQ b c' hx)
      · simp at hv

/-- The fields of a `CertificateRequest`. -/
structure RequestOk (a : messages.CertificateRequest) (b : Tls.Spec.CertificateRequest) : Prop where
  context : bs a.context.val = b.context
  extensions : Holds .certificateRequest a.extensions b.extensions

/-- `decode_certificate_request`: section 4.4.2's `CertificateRequest`. -/
theorem decode_certificate_request_spec (body : Slice Std.U8) :
    messages.decode_certificate_request body ⦃ res =>
      SameX TooMany (fun _ b => 32 < b.extensions.length) RequestOk
        (Decoder.run Tls.Spec.decodeCertificateRequestBody (bs body.val)) res ⦄ := by
  unfold messages.decode_certificate_request Tls.Spec.decodeCertificateRequestBody
  rw [decoder_run, new_eq, show (⟨bs body.val, 0⟩ : Cursor) = cur (start body) from rfl]
  simp only [bind_ok]
  apply WP.spec_bind (vector_reads _ _ _ _ 0 255 (start_wf body) rfl rfl rfl)
  rintro ⟨r1, r2⟩ h
  cases r1 with
  | Err e =>
    obtain ⟨de, hrun, he⟩ := h
    question; rw [run_bind_err hrun]; exact Or.inl ⟨de, rfl, he⟩
  | Ok context =>
    obtain ⟨b, hrun, hb, hin, hw⟩ := h
    question; rw [run_bind_ok hrun]
    apply WP.spec_bind (decode_extensions_spec r2 .CertificateRequest _ _ 0 (2 ^ 16 - 1) (by simp)
      hw rfl rfl rfl)
    rintro ⟨r3, r4⟩ h
    cases r3 with
    | Err e => question; exact tail_err (Q := fun _ (vs : List ExtensionValue) => 32 < vs.length) h fun _ hq => hq
    | Ok e =>
      obtain ⟨vs, hrun, hH, hin2, _⟩ := h
      question
      rw [run_bind_ok (show StateT.run (Tls.Spec.decodeExtensions .certificateRequest 0 (2 ^ 16 - 1))
        (cur r2) = _ from hrun), run_pure]
      apply WP.spec_bind (ends (data := body) (hin2.trans hin))
      intro f hf
      cases f with
      | Err e => question; rw [ite_of_neg hf.1]; exact Or.inl ⟨_, rfl, hf.2⟩
      | Ok u =>
        question; rw [ite_of_pos (show (cur _).pos = (bs body.val).size from hf)]
        exact ⟨_, rfl, hb, hH⟩

/-- The message kind section 4.2.3 gives a ServerHello by its Random. -/
def helloKind (random : ByteArray) : Tls.Spec.MessageKind :=
  if Tls.Spec.bytesEq random Tls.Spec.helloRetryRequestRandom then .helloRetryRequest
  else .serverHello

/-- The fields of a `ServerHello`. -/
structure HelloOk (a : messages.ServerHello) (b : Tls.Spec.ServerHello) : Prop where
  version : a.legacy_version.val = b.legacyVersion
  random : bs a.random.val = b.random
  session : bs a.session_id_echo.val = b.legacySessionIdEcho
  suite : a.cipher_suite.val = b.cipherSuite
  compression : a.compression.val = b.legacyCompressionMethod
  retry : a.retry = Tls.Spec.bytesEq b.random Tls.Spec.helloRetryRequestRandom
  extensions : Holds (helloKind b.random) a.extensions b.extensions

/-- The comparison of a Random with section 4.2.3's. -/
theorem retry_eq (s : Slice Std.U8) :
    Shared0Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s
      transcript.HELLO_RETRY_REQUEST_RANDOM =
      ok (Tls.Spec.bytesEq (bs s.val) Tls.Spec.helloRetryRequestRandom) := by
  simp only [Shared0Slice.Insts.CoreCmpPartialEqArray.eq, Tls.Spec.bytesEq, ← MachineP.hrr_bs]
  rw [MachineP.pairwiseEq_u8]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro h; rw [h]
  · intro h; exact bs_inj _ _ (ByteArray.ext h)

/-- `decode_server_hello`: section 4.2.3's `ServerHello`, or the HelloRetryRequest it carries. -/
theorem decode_server_hello_spec (body : Slice Std.U8) :
    messages.decode_server_hello body ⦃ res =>
      SameX TooMany (fun _ b => 32 < b.extensions.length) HelloOk
        (Decoder.run Tls.Spec.decodeServerHelloBody (bs body.val)) res ⦄ := by
  unfold messages.decode_server_hello Tls.Spec.decodeServerHelloBody
  rw [decoder_run, new_eq, show (⟨bs body.val, 0⟩ : Cursor) = cur (start body) from rfl]
  simp only [bind_ok]
  apply WP.spec_bind (u16_spec _ (start_wf body))
  rintro ⟨r1, r2⟩ h
  cases r1 with
  | Err e =>
    obtain ⟨de, hrun, he⟩ := h
    question; rw [run_bind_err hrun]; exact Or.inl ⟨de, rfl, he⟩
  | Ok version =>
    obtain ⟨n1, hrun, hn1, hi1, hw⟩ := h
    question; rw [run_bind_ok hrun]
    apply WP.spec_bind (take_spec _ 32#usize hw)
    rintro ⟨r3, r4⟩ h
    cases r3 with
    | Err e =>
      obtain ⟨de, hrun, he⟩ := h
      question; rw [run_bind_err (show StateT.run (Decoder.take 32) _ = _ from hrun)]; exact Or.inl ⟨de, rfl, he⟩
    | Ok random =>
      obtain ⟨b2, hrun, hb2, hi2, hw⟩ := h
      question; rw [run_bind_ok (show StateT.run (Decoder.take 32) _ = _ from hrun)]
      apply WP.spec_bind (vector_reads _ _ _ _ 0 32 hw rfl rfl rfl)
      rintro ⟨r5, r6⟩ h
      cases r5 with
      | Err e =>
        obtain ⟨de, hrun, he⟩ := h
        question; rw [run_bind_err hrun]; exact Or.inl ⟨de, rfl, he⟩
      | Ok session =>
        obtain ⟨b3, hrun, hb3, hi3, hw⟩ := h
        question; rw [run_bind_ok hrun]
        apply WP.spec_bind (u16_spec _ hw)
        rintro ⟨r7, r8⟩ h
        cases r7 with
        | Err e =>
          obtain ⟨de, hrun, he⟩ := h
          question; rw [run_bind_err hrun]; exact Or.inl ⟨de, rfl, he⟩
        | Ok code =>
          obtain ⟨n4, hrun, hn4, hi4, hw⟩ := h
          question; rw [run_bind_ok hrun]
          apply WP.spec_bind (u8_spec _ hw)
          rintro ⟨r9, r10⟩ h
          cases r9 with
          | Err e =>
            obtain ⟨de, hrun, he⟩ := h
            question; rw [run_bind_err hrun]; exact Or.inl ⟨de, rfl, he⟩
          | Ok compression =>
            obtain ⟨n5, hrun, hn5, hi5, hw⟩ := h
            question; rw [run_bind_ok hrun]
            rw [retry_eq, hb2.1]
            simp only [bind_ok]
            have hkind : ∀ b : Bool, (if b = true then ok messages.MessageKind.HelloRetryRequest
                else ok messages.MessageKind.ServerHello) =
                ok (if b = true then messages.MessageKind.HelloRetryRequest
                  else messages.MessageKind.ServerHello) := by intro b; cases b <;> rfl
            rw [hkind]
            simp only [bind_ok]
            generalize hk : (if Tls.Spec.bytesEq b2 Tls.Spec.helloRetryRequestRandom = true then
              messages.MessageKind.HelloRetryRequest else messages.MessageKind.ServerHello) = kind
            have hkne : kind ≠ .ClientHello := by rw [← hk]; split <;> simp
            have hkof : (if Tls.Spec.bytesEq b2 Tls.Spec.helloRetryRequestRandom = true then
                Tls.Spec.MessageKind.helloRetryRequest else .serverHello) = kindOf kind := by
              rw [← hk]; split <;> rfl
            simp only [hkof]
            apply WP.spec_bind (decode_extensions_spec r10 kind _ _ 6 (2 ^ 16 - 1) hkne hw rfl rfl rfl)
            rintro ⟨r11, r12⟩ h
            cases r11 with
            | Err e => question; exact tail_err (Q := fun _ (vs : List ExtensionValue) => 32 < vs.length) h fun _ hq => hq
            | Ok e =>
              obtain ⟨vs, hrun, hH, hi6, _⟩ := h
              question
              rw [run_bind_ok hrun, run_pure]
              apply WP.spec_bind (ends (data := body)
                (hi6.trans (hi5.trans (hi4.trans (hi3.trans (hi2.trans hi1))))))
              intro f hf
              cases f with
              | Err e => question; rw [ite_of_neg hf.1]; exact Or.inl ⟨_, rfl, hf.2⟩
              | Ok u =>
                question; rw [ite_of_pos (show (cur _).pos = (bs body.val).size from hf)]
                exact ⟨_, rfl, hn1, hb2.1, hb3, hn4, hn5, rfl,
                  by show Holds (if _ then _ else _) _ _; rw [hkof]; exact hH⟩

end TlsClient.MessageP
