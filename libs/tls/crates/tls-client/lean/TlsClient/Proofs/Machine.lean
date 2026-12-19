import TlsClient.Proofs.Codec
import Tls.Spec.StateMachine
import Tls.Spec.Transcript

/-!
# The client state machine (RFC 9846 appendix A.1)

`machine::next` against `Tls.Spec.next`. The client offers no PSK and sends no
"post_handshake_auth", so its states are appendix A.1's with `psk` and `pha` false, and it sends
its second ClientHello as it accepts a HelloRetryRequest: a received message leads through `START`
straight on with `Send ClientHello`.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.MachineP

open TlsClient.RecordP (errAlert)

/-- Appendix A.1's state of a phase. -/
def absPhase : machine.Phase → Tls.Spec.ClientState
  | .WaitServerHello r => .waitSh r
  | .WaitEncryptedExtensions => .waitEe false
  | .WaitCertificateOrRequest => .waitCertCr
  | .WaitCertificate => .waitCert
  | .WaitCertificateVerify => .waitCv
  | .WaitFinished => .waitFinished
  | .Connected => .connected

/-- Appendix A.1's name of what the client receives; a ServerHello selects no PSK, as the client
offers none. -/
def absRecv : machine.Received → Tls.Spec.Received
  | .HelloRetryRequest => .helloRetryRequest
  | .ServerHello => .serverHello false
  | .EncryptedExtensions => .encryptedExtensions
  | .CertificateRequest => .certificateRequest
  | .Certificate => .certificate
  | .CertificateVerify => .certificateVerify
  | .Finished => .finished
  | .NewSessionTicket => .newSessionTicket
  | .KeyUpdate => .keyUpdate
  | .OtherHandshake t => .otherHandshake t.val
  | .ApplicationData => .applicationData

/-- The client's step on a received message: appendix A.1's transition, followed at once by
`Send ClientHello` when it leads to `START`. -/
def specRecv (s : Tls.Spec.ClientState) (m : Tls.Spec.Received) :
    Except Tls.Spec.AlertDescription Tls.Spec.ClientState :=
  match Tls.Spec.next false s (.recv m) with
  | .ok (.start r) => Tls.Spec.next false (.start r) .sendClientHello
  | x => x

/-- `machine::next` is appendix A.1's transition, and each refusal sends the specification's
alert. -/
theorem next_spec (phase : machine.Phase) (m : machine.Received) :
    machine.next phase m ⦃ r =>
      match r with
      | .Ok p => specRecv (absPhase phase) (absRecv m) = .ok (absPhase p)
      | .Err e => ∃ a, specRecv (absPhase phase) (absRecv m) = .error a ∧ errAlert e = some a ⦄ := by
  unfold machine.next
  cases phase <;> cases m <;> (try rename_i b; cases b) <;>
    simp [error.Error.unexpected, WP.spec_ok, specRecv, absPhase, absRecv, Tls.Spec.next, errAlert,
      TlsClient.RecordP.specAlert]

theorem pairwiseEq_u8 : ∀ (l1 l2 : List Std.U8),
    pairwiseEq (liftFun2 core.cmp.impls.PartialEqU8.eq) l1 l2 = ok (decide (l1 = l2))
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    have ih := pairwiseEq_u8 xs ys
    rw [pairwiseEq]
    simp only [liftFun2, bind_ok] at ih ⊢
    by_cases h : x = y
    · simp [h, ih]
    · simp [h]

theorem hrr_bs : bs transcript.HELLO_RETRY_REQUEST_RANDOM.val = Tls.Spec.helloRetryRequestRandom := by
  apply ByteArray.ext
  simp [bs, transcript.HELLO_RETRY_REQUEST_RANDOM, Array.make, w8_ofNat,
    Tls.Spec.helloRetryRequestRandom]

/-- `is_hello_retry_request`: section 4.2.3's test of a server_hello body's Random. -/
theorem is_hrr_spec (s : Slice Std.U8) :
    transcript.is_hello_retry_request s ⦃ b =>
      b = (decide (34 ≤ s.length) &&
        Tls.Spec.bytesEq (bs (s.val.slice 2 34)) Tls.Spec.helloRetryRequestRandom) ⦄ := by
  unfold transcript.is_hello_retry_request
  simp only [Slice.len]
  split
  · rename_i h
    step as ⟨x, hx, _⟩
    simp only [Slice.Insts.CoreCmpPartialEqArray.eq]
    have h34 : 34 ≤ s.length := by scalar_tac
    simp only [h34, decide_true, Bool.true_and, Tls.Spec.bytesEq, ← hrr_bs, ← hx]
    rw [pairwiseEq_u8, WP.spec_ok]
    by_cases he : x.val = transcript.HELLO_RETRY_REQUEST_RANDOM.val
    · simp [he]
    · have : (bs x.val).data ≠ (bs transcript.HELLO_RETRY_REQUEST_RANDOM.val).data := by
        intro hd; apply he; apply bs_inj; exact ByteArray.ext hd
      simp [he, this]
  · rename_i h
    simp only [WP.spec_ok]
    have : ¬ 34 ≤ s.length := by scalar_tac
    simp [this]

/-- Appendix A.1's name of a handshake type other than `server_hello` (appendix B.3's codes). -/
def typeOf (t : Nat) : Tls.Spec.Received :=
  if t = Tls.Spec.HandshakeType.encryptedExtensions then .encryptedExtensions
  else if t = Tls.Spec.HandshakeType.certificateRequest then .certificateRequest
  else if t = Tls.Spec.HandshakeType.certificate then .certificate
  else if t = Tls.Spec.HandshakeType.certificateVerify then .certificateVerify
  else if t = Tls.Spec.HandshakeType.finished then .finished
  else if t = Tls.Spec.HandshakeType.newSessionTicket then .newSessionTicket
  else if t = Tls.Spec.HandshakeType.keyUpdate then .keyUpdate
  else .otherHandshake t

/-- What a handshake message is to appendix A.1: a server_hello is a HelloRetryRequest when
`Tls.Spec.isHelloRetryRequest` says so (section 4.2.3), else by its type. -/
def recvOf (msg : ByteArray) : Tls.Spec.Received :=
  if Tls.Spec.isHelloRetryRequest msg then .helloRetryRequest
  else if msg[0]!.toNat = Tls.Spec.HandshakeType.serverHello then .serverHello false
  else typeOf msg[0]!.toNat

theorem bs_get0 (l : List Std.U8) (h : 0 < l.length) : (bs l)[0]! = w8 l[0]! := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_length_pos h
  simp [bs]
  rfl

@[simp] theorem ht_server_hello : messages.handshake_type.SERVER_HELLO.val = 2 := by
  unfold messages.handshake_type.SERVER_HELLO; rfl

@[simp] theorem ht_encrypted_extensions : messages.handshake_type.ENCRYPTED_EXTENSIONS.val = 8 := by
  unfold messages.handshake_type.ENCRYPTED_EXTENSIONS; rfl

@[simp] theorem ht_certificate_request : messages.handshake_type.CERTIFICATE_REQUEST.val = 13 := by
  unfold messages.handshake_type.CERTIFICATE_REQUEST; rfl

@[simp] theorem ht_certificate : messages.handshake_type.CERTIFICATE.val = 11 := by
  unfold messages.handshake_type.CERTIFICATE; rfl

@[simp] theorem ht_certificate_verify : messages.handshake_type.CERTIFICATE_VERIFY.val = 15 := by
  unfold messages.handshake_type.CERTIFICATE_VERIFY; rfl

@[simp] theorem ht_finished : messages.handshake_type.FINISHED.val = 20 := by
  unfold messages.handshake_type.FINISHED; rfl

@[simp] theorem ht_new_session_ticket : messages.handshake_type.NEW_SESSION_TICKET.val = 4 := by
  unfold messages.handshake_type.NEW_SESSION_TICKET; rfl

@[simp] theorem ht_key_update : messages.handshake_type.KEY_UPDATE.val = 24 := by
  unfold messages.handshake_type.KEY_UPDATE; rfl

theorem lit_val {t : Std.U8} {c : Std.U8} (h : t = c) : t.val = c.val := by rw [h]

theorem lit_ne {t : Std.U8} {c : Std.U8} (h : ¬ t = c) : t.val ≠ c.val :=
  fun e => h (UScalar.val_eq_imp _ _ e)

theorem eq_encrypted_extensions (t : Std.U8) : t = messages.handshake_type.ENCRYPTED_EXTENSIONS ↔ t.val = 8 :=
  ⟨fun h => by rw [lit_val h]; simp, fun h => UScalar.val_eq_imp _ _ (by rw [h]; simp)⟩

theorem eq_certificate_request (t : Std.U8) : t = messages.handshake_type.CERTIFICATE_REQUEST ↔ t.val = 13 :=
  ⟨fun h => by rw [lit_val h]; simp, fun h => UScalar.val_eq_imp _ _ (by rw [h]; simp)⟩

theorem eq_certificate (t : Std.U8) : t = messages.handshake_type.CERTIFICATE ↔ t.val = 11 :=
  ⟨fun h => by rw [lit_val h]; simp, fun h => UScalar.val_eq_imp _ _ (by rw [h]; simp)⟩

theorem eq_certificate_verify (t : Std.U8) : t = messages.handshake_type.CERTIFICATE_VERIFY ↔ t.val = 15 :=
  ⟨fun h => by rw [lit_val h]; simp, fun h => UScalar.val_eq_imp _ _ (by rw [h]; simp)⟩

theorem eq_finished (t : Std.U8) : t = messages.handshake_type.FINISHED ↔ t.val = 20 :=
  ⟨fun h => by rw [lit_val h]; simp, fun h => UScalar.val_eq_imp _ _ (by rw [h]; simp)⟩

theorem eq_new_session_ticket (t : Std.U8) : t = messages.handshake_type.NEW_SESSION_TICKET ↔ t.val = 4 :=
  ⟨fun h => by rw [lit_val h]; simp, fun h => UScalar.val_eq_imp _ _ (by rw [h]; simp)⟩

theorem eq_key_update (t : Std.U8) : t = messages.handshake_type.KEY_UPDATE ↔ t.val = 24 :=
  ⟨fun h => by rw [lit_val h]; simp, fun h => UScalar.val_eq_imp _ _ (by rw [h]; simp)⟩

/-- `machine::received`: the [`Received`] of a whole handshake message. -/
theorem received_spec (msg : Slice Std.U8) (h : 4 ≤ msg.length) :
    machine.received msg ⦃ r => absRecv r = recvOf (bs msg.val) ⦄ := by
  have hl : 4 ≤ msg.val.length := h
  unfold machine.received
  step as ⟨t, ht⟩
  have h0 : (bs msg.val)[0]!.toNat = t.val := by
    rw [bs_get0 _ (by omega), w8_toNat, getElem!_pos msg.val 0 (by omega), ← ht]
  split
  · rename_i hsh
    have h2 : t.val = 2 := by rw [lit_val hsh]; simp
    step as ⟨s, hs, _⟩
    step with is_hrr_spec s as ⟨b, hb⟩
    have hrr : Tls.Spec.isHelloRetryRequest (bs msg.val) = b := by
      have hsl : s.length = msg.length - 4 := by
        simp only [Slice.length, hs, List.length_drop]
      have hsz : (bs msg.val).size = msg.length := by simp [Slice.length]
      have hfirst : ((bs msg.val)[0]! == UInt8.ofNat Tls.Spec.serverHelloType) = true := by
        rw [beq_iff_eq]
        apply UInt8.toNat_inj.mp
        rw [h0, h2]; rfl
      have hex : (bs msg.val).extract 6 38 = bs (s.val.slice 2 34) := by
        rw [hs, show (msg.val.drop 4).slice 2 34 = msg.val.slice 6 (6 + 32) by
          simp [List.slice, List.drop_drop]]
        rw [TlsClient.CodecP.bs_slice]
      rw [hb, Tls.Spec.isHelloRetryRequest, hfirst, hex, hsz, Bool.and_true]
      congr 1
      simp only [decide_eq_decide, hsl]
      omega
    split
    · rename_i hbt
      simp only [WP.spec_ok, absRecv, recvOf, hrr, hbt, ite_true]
    · rename_i hbf
      simp only [WP.spec_ok, absRecv, recvOf, hrr, hbf, h0, h2]
      rfl
  · rename_i hsh
    have h2 : t.val ≠ 2 := by have := lit_ne hsh; simpa using this
    have hrr : Tls.Spec.isHelloRetryRequest (bs msg.val) = false := by
      have hfirst : ((bs msg.val)[0]! == UInt8.ofNat Tls.Spec.serverHelloType) = false := by
        rw [beq_eq_false_iff_ne]
        intro e
        apply h2
        rw [← h0, e]; rfl
      simp only [Tls.Spec.isHelloRetryRequest, hfirst, Bool.and_false, Bool.false_and]
    have hsh' : ¬ (bs msg.val)[0]!.toNat = Tls.Spec.HandshakeType.serverHello := by
      rw [h0]; exact h2
    simp only [recvOf, hrr, h0, Bool.false_eq_true, ite_false]
    simp only [eq_encrypted_extensions, eq_certificate_request, eq_certificate,
      eq_certificate_verify, eq_finished, eq_new_session_ticket, eq_key_update]
    split_ifs <;> simp_all [WP.spec_ok, absRecv, typeOf, Tls.Spec.HandshakeType.encryptedExtensions,
      Tls.Spec.HandshakeType.certificateRequest, Tls.Spec.HandshakeType.certificate,
      Tls.Spec.HandshakeType.certificateVerify, Tls.Spec.HandshakeType.finished,
      Tls.Spec.HandshakeType.newSessionTicket, Tls.Spec.HandshakeType.keyUpdate]

end TlsClient.MachineP
