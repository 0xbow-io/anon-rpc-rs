import TlsClient.Proofs.Retry
import TlsClient.Proofs.Finished
import TlsClient.Proofs.Machine

/-!
# The client's transition on a handshake message (RFC 9846 appendix A.1)

`State::handle` is `Tls.Spec.clientStep`: it reaches a state only when the specification does, with
the same keys and the same output, and it refuses with the specification's alert, leaving the
connection's buffers and keys as they were.
-/

open Aeneas Aeneas.Std Result ControlFlow
open tls_client

namespace TlsClient.SessionP

open TlsClient.CodecP TlsClient.RecordP TlsClient.MessageP TlsClient.ChecksP TlsClient.SuiteP
  TlsClient.ProtectP TlsClient.AgreeP TlsClient.ScheduleP TlsClient.EncodeP TlsClient.MachineP
  TlsClient.HkdfP

variable {P V H K E D Pk : Type}

/-! ## The specification's step by state -/

theorem hrr_type {msg : ByteArray} (h : Tls.Spec.isHelloRetryRequest msg = true) :
    msg[0]!.toNat = 2 := by
  unfold Tls.Spec.isHelloRetryRequest at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1.2]; rfl

theorem hs_types : Tls.Spec.HandshakeType.serverHello = 2 ∧
    Tls.Spec.HandshakeType.encryptedExtensions = 8 ∧
    Tls.Spec.HandshakeType.certificateRequest = 13 ∧ Tls.Spec.HandshakeType.certificate = 11 ∧
    Tls.Spec.HandshakeType.certificateVerify = 15 ∧ Tls.Spec.HandshakeType.finished = 20 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

section
variable {A : Type} (cfg : Tls.Spec.ClientConfig A)
  (fresh : Tls.Spec.NamedGroup → Tls.Spec.ClientKey) (msg : ByteArray)

theorem step_hello {h : Tls.Spec.Hello} (ht : msg[0]!.toNat = 2)
    (hr : Tls.Spec.isHelloRetryRequest msg = false) :
    Tls.Spec.clientStep cfg fresh (.waitSh h) msg =
      ((Tls.Spec.decoded (Tls.Spec.decodeMessage 2 Tls.Spec.decodeServerHelloBody msg)).bind
        fun b => Tls.Spec.onServerHello h msg b).bind fun n => .ok (.waitEe n, []) := by
  unfold Tls.Spec.clientStep
  simp only [ht, hr, hs_types, ne_eq, not_true_eq_false, ite_false, ite_true,
    Nat.reduceEqDiff, Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.true_and,
    Option.isSome_none, if_true]
  cases Tls.Spec.decodeMessage 2 Tls.Spec.decodeServerHelloBody msg <;> rfl

theorem step_retry {h : Tls.Spec.Hello} (hr : Tls.Spec.isHelloRetryRequest msg = true)
    (h1 : h.retry = none) :
    Tls.Spec.clientStep cfg fresh (.waitSh h) msg =
      ((Tls.Spec.decoded (Tls.Spec.decodeMessage 2 Tls.Spec.decodeServerHelloBody msg)).bind
        fun b => Tls.Spec.onHelloRetryRequest fresh h msg b).bind
          fun h' => .ok (.waitSh h', h'.messages.getLast?.toList) := by
  unfold Tls.Spec.clientStep
  simp only [hrr_type hr, hr, h1, hs_types, ne_eq, not_true_eq_false, ite_false, ite_true,
    Nat.reduceEqDiff, Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.true_and,
    Option.isSome_none, if_true]
  cases Tls.Spec.decodeMessage 2 Tls.Spec.decodeServerHelloBody msg <;> rfl

theorem step_extensions {n : Tls.Spec.Negotiated} (ht : msg[0]!.toNat = 8) :
    Tls.Spec.clientStep cfg fresh (.waitEe n) msg =
      ((Tls.Spec.decoded (Tls.Spec.decodeMessage 8 Tls.Spec.decodeEncryptedExtensionsBody msg)).bind
        fun b => Tls.Spec.onEncryptedExtensions cfg.alpn n msg b).bind
          fun n' => .ok (.waitCertCr n', []) := by
  unfold Tls.Spec.clientStep
  simp only [ht, hs_types, ne_eq, not_true_eq_false, ite_false, ite_true,
    Nat.reduceEqDiff, Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.true_and,
    Option.isSome_none, if_true]
  cases Tls.Spec.decodeMessage 8 Tls.Spec.decodeEncryptedExtensionsBody msg <;> rfl

theorem step_request {n : Tls.Spec.Negotiated} (ht : msg[0]!.toNat = 13) :
    Tls.Spec.clientStep cfg fresh (.waitCertCr n) msg =
      ((Tls.Spec.decoded (Tls.Spec.decodeMessage 13 Tls.Spec.decodeCertificateRequestBody msg)).bind
        fun b => Tls.Spec.onCertificateRequest n msg b).bind
          fun n' => .ok (.waitCert n', []) := by
  unfold Tls.Spec.clientStep
  simp only [ht, hs_types, ne_eq, not_true_eq_false, ite_false, ite_true,
    Nat.reduceEqDiff, Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.true_and,
    Option.isSome_none, if_true]
  cases Tls.Spec.decodeMessage 13 Tls.Spec.decodeCertificateRequestBody msg <;> rfl

theorem step_certificate {n : Tls.Spec.Negotiated} (ht : msg[0]!.toNat = 11)
    {s : Tls.Spec.Session} (hs : s = .waitCertCr n ∨ s = .waitCert n) :
    Tls.Spec.clientStep cfg fresh s msg =
      ((Tls.Spec.decoded (Tls.Spec.decodeMessage 11 Tls.Spec.decodeCertificateBody msg)).bind
        fun b => Tls.Spec.onCertificate n msg b).bind
          fun x => .ok (.waitCv x.1 x.2, []) := by
  rcases hs with rfl | rfl <;>
  · unfold Tls.Spec.clientStep
    simp only [ht, hs_types, ne_eq, not_true_eq_false, ite_false, ite_true,
    Nat.reduceEqDiff, Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.true_and,
    Option.isSome_none, if_true]
    cases Tls.Spec.decodeMessage 11 Tls.Spec.decodeCertificateBody msg <;> rfl

theorem step_verify {n : Tls.Spec.Negotiated} {chain : List ByteArray} (ht : msg[0]!.toNat = 15) :
    Tls.Spec.clientStep cfg fresh (.waitCv n chain) msg =
      ((Tls.Spec.decoded (Tls.Spec.decodeMessage 15 Tls.Spec.decodeCertificateVerifyBody msg)).bind
        fun b => Tls.Spec.onCertificateVerify cfg n chain msg b).bind
          fun n' => .ok (.waitFinished n', []) := by
  unfold Tls.Spec.clientStep
  simp only [ht, hs_types, ne_eq, not_true_eq_false, ite_false, ite_true,
    Nat.reduceEqDiff, Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.true_and,
    Option.isSome_none, if_true]
  cases Tls.Spec.decodeMessage 15 Tls.Spec.decodeCertificateVerifyBody msg <;> rfl

theorem step_finished {n : Tls.Spec.Negotiated} (ht : msg[0]!.toNat = 20) :
    Tls.Spec.clientStep cfg fresh (.waitFinished n) msg =
      ((Tls.Spec.decoded
        (Tls.Spec.decodeMessage 20 (Tls.Spec.decodeFinishedBody n.suite.hash.L) msg)).bind
        fun b => Tls.Spec.onFinished n msg b).bind
          fun y => .ok (.connected y.1, y.2) := by
  unfold Tls.Spec.clientStep
  simp only [ht, hs_types, ne_eq, not_true_eq_false, ite_false, ite_true,
    Nat.reduceEqDiff, Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.true_and,
    Option.isSome_none, if_true]
  cases Tls.Spec.decodeMessage 20 (Tls.Spec.decodeFinishedBody n.suite.hash.L) msg <;> rfl

/-- A message of another type than the state's is `unexpected_message`. -/
theorem step_other (s : Tls.Spec.Session) (h : match s with
      | .waitSh _ => msg[0]!.toNat ≠ 2
      | .waitEe _ => msg[0]!.toNat ≠ 8
      | .waitCertCr _ => msg[0]!.toNat ≠ 13 ∧ msg[0]!.toNat ≠ 11
      | .waitCert _ => msg[0]!.toNat ≠ 11
      | .waitCv _ _ => msg[0]!.toNat ≠ 15
      | .waitFinished _ => msg[0]!.toNat ≠ 20
      | .connected _ => True) :
    Tls.Spec.clientStep cfg fresh s msg = .error .unexpectedMessage := by
  unfold Tls.Spec.clientStep
  cases s
  case connected => rfl
  all_goals (simp only [hs_types] at h ⊢; simp [h]; rfl)

theorem step_second {h : Tls.Spec.Hello} (hr : Tls.Spec.isHelloRetryRequest msg = true)
    (h1 : h.retry.isSome = true) :
    Tls.Spec.clientStep cfg fresh (.waitSh h) msg = .error .unexpectedMessage := by
  unfold Tls.Spec.clientStep
  simp [hrr_type hr, hr, h1, hs_types]; rfl

theorem recv_hrr (hr : Tls.Spec.isHelloRetryRequest msg = true) :
    recvOf msg = .helloRetryRequest := by
  simp [recvOf, hr]

theorem recv_hello (hr : Tls.Spec.isHelloRetryRequest msg = false) (ht : msg[0]!.toNat = 2) :
    recvOf msg = .serverHello false := by
  simp [recvOf, hr, ht, hs_types]

theorem recv_type (ht : msg[0]!.toNat ≠ 2) : recvOf msg = typeOf msg[0]!.toNat := by
  have hr : Tls.Spec.isHelloRetryRequest msg = false := by
    cases h : Tls.Spec.isHelloRetryRequest msg with
    | false => rfl
    | true => exact absurd (hrr_type h) ht
  simp [recvOf, hr, ht, hs_types]

theorem refuse_alert {s : Tls.Spec.ClientState} {m : Tls.Spec.Received}
    {a : Tls.Spec.AlertDescription} (h : specRecv s m = .error a) : a = .unexpectedMessage := by
  unfold specRecv at h
  split at h
  · exact Tls.Spec.next_error _ _ _ _ h
  · exact Tls.Spec.next_error _ _ _ _ h

/-- Appendix A.1 in the composed step: a message that its transition refuses is refused, with the
same alert, whatever it holds. -/
theorem step_refuses (s : Tls.Spec.Session) (a : Tls.Spec.AlertDescription)
    (h : specRecv s.state (recvOf msg) = .error a) :
    Tls.Spec.clientStep cfg fresh s msg = .error a := by
  obtain rfl := refuse_alert h
  cases s with
  | waitSh hl =>
    by_cases ht : msg[0]!.toNat = 2
    · cases hr : Tls.Spec.isHelloRetryRequest msg with
      | true =>
        rw [recv_hrr _ hr] at h
        cases h1 : hl.retry.isSome with
        | true => exact step_second cfg fresh msg hr h1
        | false => simp [Tls.Spec.Session.state, h1, specRecv, Tls.Spec.next] at h
      | false =>
        rw [recv_hello _ hr ht] at h
        simp [Tls.Spec.Session.state, specRecv, Tls.Spec.next] at h
    · exact step_other cfg fresh msg _ ht
  | waitEe n =>
    by_cases ht : msg[0]!.toNat = 8
    · rw [recv_type _ (by omega), ht] at h
      simp [Tls.Spec.Session.state, specRecv, Tls.Spec.next, typeOf, hs_types] at h
    · exact step_other cfg fresh msg _ ht
  | waitCertCr n =>
    by_cases ht : msg[0]!.toNat = 13
    · rw [recv_type _ (by omega), ht] at h
      simp [Tls.Spec.Session.state, specRecv, Tls.Spec.next, typeOf, hs_types] at h
    · by_cases ht' : msg[0]!.toNat = 11
      · rw [recv_type _ (by omega), ht'] at h
        simp [Tls.Spec.Session.state, specRecv, Tls.Spec.next, typeOf, hs_types] at h
      · exact step_other cfg fresh msg _ ⟨ht, ht'⟩
  | waitCert n =>
    by_cases ht : msg[0]!.toNat = 11
    · rw [recv_type _ (by omega), ht] at h
      simp [Tls.Spec.Session.state, specRecv, Tls.Spec.next, typeOf, hs_types] at h
    · exact step_other cfg fresh msg _ ht
  | waitCv n c =>
    by_cases ht : msg[0]!.toNat = 15
    · rw [recv_type _ (by omega), ht] at h
      simp [Tls.Spec.Session.state, specRecv, Tls.Spec.next, typeOf, hs_types] at h
    · exact step_other cfg fresh msg _ ht
  | waitFinished n =>
    by_cases ht : msg[0]!.toNat = 20
    · rw [recv_type _ (by omega), ht] at h
      simp [Tls.Spec.Session.state, specRecv, Tls.Spec.next, typeOf, hs_types] at h
    · exact step_other cfg fresh msg _ ht
  | connected e => exact step_other cfg fresh msg _ trivial

theorem retried {h h' : Tls.Spec.Hello} {b : Tls.Spec.ServerHello}
    (hs : Tls.Spec.onHelloRetryRequest fresh h msg b = .ok h') : h'.retry.isSome = true := by
  rw [onRetry_eq] at hs
  obtain ⟨_, -, hs⟩ := except_inv hs
  obtain ⟨_, -, hs⟩ := except_inv hs
  obtain ⟨_, -, hs⟩ := except_inv hs
  obtain ⟨_, -, hs⟩ := except_inv hs
  cases hs; rfl

/-- Appendix A.1 in the composed step: an accepted message takes that transition. -/
theorem step_state (s s' : Tls.Spec.Session) (sent : List ByteArray)
    (h : Tls.Spec.clientStep cfg fresh s msg = .ok (s', sent)) :
    specRecv s.state (recvOf msg) = .ok s'.state := by
  have no : ∀ {x}, Tls.Spec.clientStep cfg fresh s msg = .error x → False := by
    intro x hx; rw [hx] at h; cases h
  cases s with
  | waitSh hl =>
    by_cases ht : msg[0]!.toNat = 2
    · cases hr : Tls.Spec.isHelloRetryRequest msg with
      | true =>
        rw [recv_hrr _ hr]
        cases h1 : hl.retry with
        | some r => exact (no (step_second cfg fresh msg hr (by rw [h1]; rfl))).elim
        | none =>
          rw [step_retry cfg fresh msg hr h1] at h
          obtain ⟨h', hx, h⟩ := except_inv h
          obtain ⟨b, -, hx⟩ := except_inv hx
          cases h
          simp [Tls.Spec.Session.state, h1, specRecv, Tls.Spec.next, retried fresh msg hx]
      | false =>
        rw [recv_hello _ hr ht]
        rw [step_hello cfg fresh msg ht hr] at h
        obtain ⟨n, -, h⟩ := except_inv h
        cases h
        simp [Tls.Spec.Session.state, specRecv, Tls.Spec.next]
    · exact (no (step_other cfg fresh msg _ ht)).elim
  | waitEe n =>
    by_cases ht : msg[0]!.toNat = 8
    · rw [recv_type _ (by omega), ht]
      rw [step_extensions cfg fresh msg ht] at h
      obtain ⟨n, -, h⟩ := except_inv h
      cases h
      simp [Tls.Spec.Session.state, specRecv, Tls.Spec.next, typeOf, hs_types]
    · exact (no (step_other cfg fresh msg _ ht)).elim
  | waitCertCr n =>
    by_cases ht : msg[0]!.toNat = 13
    · rw [recv_type _ (by omega), ht]
      rw [step_request cfg fresh msg ht] at h
      obtain ⟨n, -, h⟩ := except_inv h
      cases h
      simp [Tls.Spec.Session.state, specRecv, Tls.Spec.next, typeOf, hs_types]
    · by_cases ht' : msg[0]!.toNat = 11
      · rw [recv_type _ (by omega), ht']
        rw [step_certificate cfg fresh msg ht' (.inl rfl)] at h
        obtain ⟨n, -, h⟩ := except_inv h
        cases h
        simp [Tls.Spec.Session.state, specRecv, Tls.Spec.next, typeOf, hs_types]
      · exact (no (step_other cfg fresh msg _ ⟨ht, ht'⟩)).elim
  | waitCert n =>
    by_cases ht : msg[0]!.toNat = 11
    · rw [recv_type _ (by omega), ht]
      rw [step_certificate cfg fresh msg ht (.inr rfl)] at h
      obtain ⟨n, -, h⟩ := except_inv h
      cases h
      simp [Tls.Spec.Session.state, specRecv, Tls.Spec.next, typeOf, hs_types]
    · exact (no (step_other cfg fresh msg _ ht)).elim
  | waitCv n c =>
    by_cases ht : msg[0]!.toNat = 15
    · rw [recv_type _ (by omega), ht]
      rw [step_verify cfg fresh msg ht] at h
      obtain ⟨n, -, h⟩ := except_inv h
      cases h
      simp [Tls.Spec.Session.state, specRecv, Tls.Spec.next, typeOf, hs_types]
    · exact (no (step_other cfg fresh msg _ ht)).elim
  | waitFinished n =>
    by_cases ht : msg[0]!.toNat = 20
    · rw [recv_type _ (by omega), ht]
      rw [step_finished cfg fresh msg ht] at h
      obtain ⟨n, -, h⟩ := except_inv h
      cases h
      simp [Tls.Spec.Session.state, specRecv, Tls.Spec.next, typeOf, hs_types]
    · exact (no (step_other cfg fresh msg _ ht)).elim
  | connected e => exact (no (step_other cfg fresh msg _ trivial)).elim

end

/-! ## A HelloRetryRequest from the message -/

theorem server_hello_retry_spec {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D} {env : handshake.Env P V} (henv : EnvOk env)
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} (hlaw : HashLaw inst env.p Abs)
    (glaw : GenLaw inst env.p) (io : connection.Io P H K E D) (hcap : io.out.val.length ≤ outCap)
    {w : handshake.WaitServerHello P H K E D} {h : Tls.Spec.Hello}
    (hrep : HelloRep inst Abs env w h) (msg : Slice Std.U8) (hw : Whole msg.val)
    (hhrr : Tls.Spec.isHelloRetryRequest (bs msg.val) = true)
    {ch : alloc.vec.Vec Std.U8} {sa : Option Std.Usize} (hpr : w.prior = .First ch sa) :
    handshake.server_hello inst vinst w env io msg ⦃ x =>
      RetryStep inst Abs env io (bs msg.val) (fun fresh =>
        (Tls.Spec.decoded (Tls.Spec.decodeMessage 2 Tls.Spec.decodeServerHelloBody
          (bs msg.val))).bind fun b => Tls.Spec.onHelloRetryRequest fresh h (bs msg.val) b) x ⦄ := by
  have ht := hrr_type hhrr
  rw [decode_whole 2 _ msg.val hw ht]
  unfold handshake.server_hello
  step with body_spec msg hw as ⟨s, hs⟩
  rw [← hs]
  step with decode_server_hello_spec s as ⟨r, hd⟩
  cases r with
  | Err e =>
    question
    refine ⟨hcap, rfl, rfl, ?_⟩
    rcases hd with ⟨de, hx, ha⟩ | ⟨hl, hq⟩
    · exact Or.inl ⟨fun _ => ⟨de.alert, by rw [hx]; rfl, ha⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨Or.inl ⟨hl, ht, fun b hb => hq b (by
        first | exact whole_run hw ht hs hb | exact whole_run hw ht hs.symm hb)⟩, rfl⟩)
  | Ok sh =>
  obtain ⟨b, hrun, hb⟩ := hd
  question
  rw [hrun]
  obtain ⟨hr1, hr2⟩ := hello_retry ht (hs ▸ hrun)
  have hbr : Tls.Spec.bytesEq b.random Tls.Spec.helloRetryRequestRandom = true := by
    rw [← hr1, hhrr]
  have hk : helloKind b.random = .helloRetryRequest := by
    unfold helloKind; rw [hbr]; rfl
  rw [hb.retry, hbr]
  simp only [ite_true, decoded_ok]
  exact hello_retry_request_spec henv hlaw glaw io hcap hrep msg hw.short hhrr sh b hb hr2 hk hpr

/-- A HelloRetryRequest to a first ClientHello with no place for the shares: a refusal of the
specification's for a message that doesn't decode, else the client's `unexpected_message`. -/
theorem server_hello_retry_none {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D} {env : handshake.Env P V}
    (io : connection.Io P H K E D) {w : handshake.WaitServerHello P H K E D} (h : Tls.Spec.Hello)
    (msg : Slice Std.U8) (hw : Whole msg.val)
    (hhrr : Tls.Spec.isHelloRetryRequest (bs msg.val) = true)
    {ch : alloc.vec.Vec Std.U8} (hpr : w.prior = .First ch none) :
    handshake.server_hello inst vinst w env io msg ⦃ x =>
      x.2 = io ∧ match x.1 with
      | .Ok _ => False
      | .Err e => (∀ fresh, Refused ((Tls.Spec.decoded (Tls.Spec.decodeMessage 2
          Tls.Spec.decodeServerHelloBody (bs msg.val))).bind fun b =>
            Tls.Spec.onHelloRetryRequest fresh h (bs msg.val) b) e) ∨ Beyond e (bs msg.val) ∨
          e = .Local .UnexpectedMessage .UnexpectedMessage ⦄ := by
  have ht := hrr_type hhrr
  rw [decode_whole 2 _ msg.val hw ht]
  unfold handshake.server_hello
  step with body_spec msg hw as ⟨s, hs⟩
  rw [← hs]
  step with decode_server_hello_spec s as ⟨r, hd⟩
  cases r with
  | Err e =>
    question
    refine ⟨by first | rfl | trivial, ?_⟩
    rcases hd with ⟨de, hx, ha⟩ | ⟨hl, hq⟩
    · exact Or.inl fun _ => ⟨de.alert, by rw [hx]; rfl, ha⟩
    · exact Or.inr (Or.inl (Or.inl ⟨hl, ht, fun b hb => hq b (by
        first | exact whole_run hw ht hs hb | exact whole_run hw ht hs.symm hb)⟩))
  | Ok sh =>
  obtain ⟨b, hrun, hb⟩ := hd
  question
  obtain ⟨hr1, hr2⟩ := hello_retry ht (hs ▸ hrun)
  have hbr : Tls.Spec.bytesEq b.random Tls.Spec.helloRetryRequestRandom = true := by
    rw [← hr1, hhrr]
  rw [hb.retry, hbr]
  simp only [ite_true]
  unfold handshake.hello_retry_request
  rw [hpr]
  simp only [WP.spec_ok]
  simp

/-! ## The states -/

/-- `st` holds the specification's session, with the connection's keys under its secrets. Before
the ServerHello neither direction is protected. `rs` is the sequence number of the next record the
client reads, and the client has sealed none since its last change of keys. A handshake has a bounded
number of messages, which keeps the transcript within the hash's length. -/
def StateRepG (dual : Bool) (inst : provider.Provider P H K E D)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (env : handshake.Env P V) (rs : Nat)
    (io : connection.Io P H K E D) (st : handshake.State P H K E D) (s : Tls.Spec.Session) : Prop :=
  match st, s with
  | .WaitServerHello w, .waitSh h => HelloRepG dual inst Abs env w h ∧ io.out.val.length ≤ outCap ∧
      io.read = none ∧ io.write = none
  | .WaitEncryptedExtensions k, .waitEe n => (NegRep Abs env k n ∧ n.messages.length ≤ 4) ∧
      Live inst n.suite io n.serverHs n.clientHs rs 0
  | .WaitCertificateOrRequest k, .waitCertCr n => (NegRep Abs env k n ∧ n.messages.length ≤ 5) ∧
      Live inst n.suite io n.serverHs n.clientHs rs 0
  | .WaitCertificate k, .waitCert n => (NegRep Abs env k n ∧ n.messages.length ≤ 6) ∧
      Live inst n.suite io n.serverHs n.clientHs rs 0
  | .WaitCertificateVerify w, .waitCv n chain =>
      (ChainRep Abs env w n chain ∧ n.messages.length ≤ 7) ∧
      Live inst n.suite io n.serverHs n.clientHs rs 0
  | .WaitFinished k, .waitFinished n => (NegRep Abs env k n ∧ n.messages.length ≤ 8) ∧
      Live inst n.suite io n.serverHs n.clientHs rs 0
  | .Connected c, .connected e => EstRep env c e ∧
      Live inst e.suite io e.serverApp e.clientApp rs 0
  | _, _ => False

/-- `StateRepG` of the TLS 1.3 client. -/
abbrev StateRep (inst : provider.Provider P H K E D)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (env : handshake.Env P V) (rs : Nat)
    (io : connection.Io P H K E D) (st : handshake.State P H K E D) (s : Tls.Spec.Session) : Prop :=
  StateRepG false inst Abs env rs io st s

/-- A HelloRetryRequest to a client in `WAIT_SH` that has had none. -/
def HrrAt (s : Tls.Spec.Session) (msg : ByteArray) : Prop :=
  (∃ h, s = .waitSh h ∧ h.retry = none) ∧ Tls.Spec.isHelloRetryRequest msg = true

/-- The specification's refusal of `msg` in `s` for every key, and for the dual client (`dual`)
its `unexpected_message` for a HelloRetryRequest that reaches its TLS 1.3 state after a first
ClientHello that state didn't encode. -/
@[reducible] def RefusedD : Bool → Tls.Spec.ClientConfig Pk → Tls.Spec.Session → ByteArray →
    error.Error → Prop
  | false, cfg, s, msg, e => ∀ fresh, Refused (Tls.Spec.clientStep cfg fresh s msg) e
  | true, cfg, s, msg, e => (∀ fresh, Refused (Tls.Spec.clientStep cfg fresh s msg) e) ∨
      HrrAt s msg ∧ e = .Local .UnexpectedMessage .UnexpectedMessage

theorem RefusedD.of {dual : Bool} {cfg : Tls.Spec.ClientConfig Pk} {s : Tls.Spec.Session}
    {msg : ByteArray} {e : error.Error}
    (h : ∀ fresh, Refused (Tls.Spec.clientStep cfg fresh s msg) e) : RefusedD dual cfg s msg e := by
  cases dual
  · exact h
  · exact Or.inl h

theorem RefusedD.elim {dual : Bool} {cfg : Tls.Spec.ClientConfig Pk} {s : Tls.Spec.Session}
    {msg : ByteArray} {e : error.Error} (h : RefusedD dual cfg s msg e) :
    (∀ fresh, Refused (Tls.Spec.clientStep cfg fresh s msg) e) ∨
      dual = true ∧ HrrAt s msg ∧ e = .Local .UnexpectedMessage .UnexpectedMessage := by
  cases dual
  · exact Or.inl h
  · rcases h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨rfl, h⟩

/-- The next record's sequence number once a message has led to `s`: section 5.3 restarts it when
the keys change, which the ServerHello and the server's Finished do. -/
def seqAfter (s : Tls.Spec.Session) (rs : Nat) : Nat :=
  match s with
  | .waitEe _ | .connected _ => 0
  | _ => rs

/-- What the client queues when a message takes it from `s`: after a HelloRetryRequest its second
ClientHello in plaintext, and after the server's Finished its own flight under its handshake
keys, each after appendix E.4's change_cipher_spec. -/
def Output (s : Tls.Spec.Session) (sent : List ByteArray) (ccs : Bool) (o : ByteArray) : Prop :=
  match s, sent with
  | _, [] => o = ByteArray.empty
  | .waitSh _, [ch2] => ∃ r, PlainRecords 0x0303 ch2 r ∧ o = ccsRecord ccs ++ r
  | .waitFinished n, sent => ∃ k r, Tls.Spec.trafficKeys n.suite n.clientHs = some k ∧
      flight n.suite k 0 sent = some r ∧ o = ccsRecord ccs ++ r
  | _, _ => False

/-- What the client's transition gives. -/
def HandleOkG (dual : Bool) (inst : provider.Provider P H K E D)
    (vinst : verify.Authenticator V P H K E D) (Abs : suite.HashAlg → List Std.U8 → H → Prop) (env : handshake.Env P V)
    (cfg : Tls.Spec.ClientConfig Pk) (rs : Nat)
    (io : connection.Io P H K E D) (s : Tls.Spec.Session) (msg : ByteArray)
    (x : core.result.Result (handshake.State P H K E D) error.Error × connection.Io P H K E D) :
    Prop :=
  x.2.out.val.length ≤ outCap ∧ match x.1 with
  | .Ok st => ∃ fresh s' sent o, Tls.Spec.clientStep cfg fresh s msg = .ok (s', sent) ∧
      StateRepG dual inst Abs env (seqAfter s' rs) x.2 st s' ∧
      bs x.2.out.val = bs io.out.val ++ o ∧ Output s sent io.ccs_sent o
  | .Err e => (RefusedD dual cfg s msg e ∧ x.2 = io) ∨
      MsgWhy inst vinst env x.2.out.val.length s msg e ∧ Keyed inst x.2

/-- `HandleOkG` of the TLS 1.3 client. -/
abbrev HandleOk (inst : provider.Provider P H K E D)
    (vinst : verify.Authenticator V P H K E D) (Abs : suite.HashAlg → List Std.U8 → H → Prop) (env : handshake.Env P V)
    (cfg : Tls.Spec.ClientConfig Pk) (rs : Nat)
    (io : connection.Io P H K E D) (s : Tls.Spec.Session) (msg : ByteArray)
    (x : core.result.Result (handshake.State P H K E D) error.Error × connection.Io P H K E D) :
    Prop :=
  HandleOkG false inst vinst Abs env cfg rs io s msg x

theorem refused_bind {α β : Type} {x : Except Tls.Spec.AlertDescription α}
    {f : α → Except Tls.Spec.AlertDescription β} {e : error.Error} (h : Refused x e) :
    Refused (x.bind f) e := by
  obtain ⟨a, rfl, ha⟩ := h; exact ⟨a, rfl, ha⟩

/-- The types that appendix A.1 admits in each state. -/
theorem admitted {s : Tls.Spec.Session} {msg : ByteArray} {q : Tls.Spec.ClientState}
    (h : specRecv s.state (recvOf msg) = .ok q) : match s with
      | .waitSh h => msg[0]!.toNat = 2 ∧
          (Tls.Spec.isHelloRetryRequest msg = true → h.retry = none)
      | .waitEe _ => msg[0]!.toNat = 8
      | .waitCertCr _ => msg[0]!.toNat = 13 ∨ msg[0]!.toNat = 11
      | .waitCert _ => msg[0]!.toNat = 11
      | .waitCv _ _ => msg[0]!.toNat = 15
      | .waitFinished _ => msg[0]!.toNat = 20
      | .connected _ => True := by
  cases hr : Tls.Spec.isHelloRetryRequest msg with
  | true =>
    rw [recv_hrr _ hr] at h
    cases s with
    | waitSh hl =>
      refine ⟨hrr_type hr, fun _ => ?_⟩
      cases h1 : hl.retry with
      | none => rfl
      | some r => simp [Tls.Spec.Session.state, specRecv, Tls.Spec.next, h1] at h
    | _ => simp [Tls.Spec.Session.state, specRecv, Tls.Spec.next] at h ⊢
  | false =>
    by_cases ht : msg[0]!.toNat = 2
    · rw [recv_hello _ hr ht] at h
      cases s <;> simp [Tls.Spec.Session.state, specRecv, Tls.Spec.next, ht] at h ⊢
    · rw [recv_type _ ht] at h
      unfold typeOf at h
      simp only [hs_types] at h
      split_ifs at h <;>
        cases s <;> simp [Tls.Spec.Session.state, specRecv, Tls.Spec.next, *] at h ⊢

theorem phase_spec {dual : Bool} {inst : provider.Provider P H K E D}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {env : handshake.Env P V} {rs : Nat}
    {io : connection.Io P H K E D} {st : handshake.State P H K E D} {s : Tls.Spec.Session}
    (h : StateRepG dual inst Abs env rs io st s) :
    handshake.State.phase inst st ⦃ p => absPhase p = s.state ⦄ := by
  unfold handshake.State.phase
  cases st <;> cases s <;> simp only [StateRepG] at h <;>
    simp only [WP.spec_ok, absPhase, Tls.Spec.Session.state]
  rename_i w hl
  have hp := h.1.prior
  cases hw : w.prior with
  | First ch a => rw [hw] at hp; simp [absPhase, hp.1]
  | Retried t r =>
    rw [hw] at hp; obtain ⟨r, cs, h1, -⟩ := hp
    simp [absPhase, h1]

theorem absPhase_inj {a b : machine.Phase} (h : absPhase a = absPhase b) : a = b := by
  cases a <;> cases b <;> simp_all [absPhase]

theorem phase_eq_self (a : machine.Phase) :
    machine.Phase.Insts.CoreCmpPartialEqPhase.eq a a = ok true := by
  unfold machine.Phase.Insts.CoreCmpPartialEqPhase.eq
  cases a <;> simp [core.cmp.impls.PartialEqBool.eq]

/-- What the composed client needs of its provider, its authenticator and its configuration. -/
structure Laws (inst : provider.Provider P H K E D) (vinst : verify.Authenticator V P H K E D)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (env : handshake.Env P V)
    (cfg : Tls.Spec.ClientConfig Pk) : Prop where
  envOk : EnvOk env
  hmac : HmacLaw inst env.p
  hash : HashLaw inst env.p Abs
  key : KeyLaw inst env.p
  gen : GenLaw inst env.p
  auth : ∃ rel, AuthLaw inst vinst env cfg.auth rel
  alpn : cfg.alpn = alpnList env
  schemes : cfg.signatureAlgorithms = env.schemes.val.map (·.val)

/-- The messages between the ServerHello and the server's Finished keep the suite and the
handshake secrets. -/
def Keeps (n n' : Tls.Spec.Negotiated) : Prop :=
  (n'.suite = n.suite ∧ n'.clientHs = n.clientHs ∧ n'.serverHs = n.serverHs) ∧
    n'.messages.length = n.messages.length + 1

theorem live_keeps {inst : provider.Provider P H K E D} {n n' : Tls.Spec.Negotiated}
    (hk : Keeps n n') {io : connection.Io P H K E D} {rs ws : Nat}
    (h : Live inst n.suite io n.serverHs n.clientHs rs ws) :
    Live inst n'.suite io n'.serverHs n'.clientHs rs ws := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := hk
  rw [h1, h2, h3]; exact h

theorem extensions_keeps {l : List ByteArray} {n n' : Tls.Spec.Negotiated} {m : ByteArray}
    {ee : List Tls.Spec.ExtensionValue} (h : Tls.Spec.onEncryptedExtensions l n m ee = .ok n') :
    Keeps n n' := by
  unfold Tls.Spec.onEncryptedExtensions at h
  obtain ⟨_, -, h⟩ := except_inv h
  dsimp only at h
  repeat' first
    | (obtain ⟨_, -, h⟩ := except_inv h)
    | split at h
  all_goals (cases h; exact ⟨⟨rfl, rfl, rfl⟩, by simp⟩)

theorem hello_keeps {h : Tls.Spec.Hello} {m : ByteArray} {sh : Tls.Spec.ServerHello}
    {n : Tls.Spec.Negotiated} (hx : Tls.Spec.onServerHello h m sh = .ok n) :
    n.messages.length = h.messages.length + 1 := by
  unfold Tls.Spec.onServerHello at hx
  obtain ⟨_, -, hx⟩ := except_inv hx
  dsimp only at hx
  repeat' first
    | (obtain ⟨_, -, hx⟩ := except_inv hx)
    | split at hx
  all_goals cases hx
  all_goals simp

/-- The transcript before a ServerHello is one ClientHello, or section 4.1's three messages. -/
theorem prior_few {Abs : suite.HashAlg → List Std.U8 → H → Prop}
    {prior : handshake.Prior P H K E D}
    {h : Tls.Spec.Hello} (hp : PriorRep Abs prior h) : h.messages.length ≤ 3 := by
  cases prior with
  | First ch a => obtain ⟨-, h1, -⟩ := hp; rw [h1]; simp
  | Retried t r => obtain ⟨_, _, -, -, -, -, -, -, h1⟩ := hp; omega

theorem request_keeps {n n' : Tls.Spec.Negotiated} {m : ByteArray}
    {cr : Tls.Spec.CertificateRequest} (h : Tls.Spec.onCertificateRequest n m cr = .ok n') :
    Keeps n n' := by
  unfold Tls.Spec.onCertificateRequest at h
  obtain ⟨_, -, h⟩ := except_inv h
  obtain ⟨_, -, h⟩ := except_inv h
  cases h; exact ⟨⟨rfl, rfl, rfl⟩, by simp⟩

theorem certificate_keeps {n : Tls.Spec.Negotiated} {m : ByteArray} {c : Tls.Spec.Certificate}
    {x : Tls.Spec.Negotiated × List ByteArray} (h : Tls.Spec.onCertificate n m c = .ok x) :
    Keeps n x.1 := by
  unfold Tls.Spec.onCertificate at h
  obtain ⟨_, -, h⟩ := except_inv h
  obtain ⟨_, -, h⟩ := except_inv h
  obtain ⟨_, -, h⟩ := except_inv h
  cases h; exact ⟨⟨rfl, rfl, rfl⟩, by simp⟩

theorem verify_keeps {A : Type} {cfg : Tls.Spec.ClientConfig A} {n n' : Tls.Spec.Negotiated}
    {chain : List ByteArray} {m : ByteArray} {cv : Tls.Spec.CertificateVerify}
    (h : Tls.Spec.onCertificateVerify cfg n chain m cv = .ok n') : Keeps n n' := by
  unfold Tls.Spec.onCertificateVerify at h
  obtain ⟨_, -, h⟩ := except_inv h
  obtain ⟨_, -, h⟩ := except_inv h
  obtain ⟨_, -, h⟩ := except_inv h
  dsimp only at h
  obtain ⟨_, -, h⟩ := except_inv h
  cases h; exact ⟨⟨rfl, rfl, rfl⟩, by simp⟩

theorem Live.keyed {inst : provider.Provider P H K E D} {s : Tls.Spec.CipherSuite}
    {io : connection.Io P H K E D} {server client : ByteArray} {rs ws : Nat}
    (h : Live inst s io server client rs ws) : Keyed inst io := by
  obtain ⟨w, hwr, k, _, hiv, hp⟩ := h.write
  exact keyed_some hwr hiv hp

/-- A step that queues nothing. -/
theorem handle_quiet {α : Type} {dual : Bool} {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D} {Abs : suite.HashAlg → List Std.U8 → H → Prop} {env : handshake.Env P V}
    {cfg : Tls.Spec.ClientConfig Pk} {rs : Nat}
    {io : connection.Io P H K E D} (hcap : io.out.val.length ≤ outCap) (hkey : Keyed inst io)
    {s : Tls.Spec.Session} {msg : ByteArray} {X : Except Tls.Spec.AlertDescription α} {f : α → Tls.Spec.Session}
    (hstep : ∀ fresh, Tls.Spec.clientStep cfg fresh s msg = X.bind fun a => .ok (f a, []))
    {rel : handshake.State P H K E D → α → Prop}
    (hrel : ∀ st a, X = .ok a → rel st a →
      StateRepG dual inst Abs env (seqAfter (f a) rs) io st (f a))
    {W : error.Error → Prop} (hW : ∀ e, W e → MsgWhy inst vinst env io.out.val.length s msg e)
    {r : core.result.Result (handshake.State P H K E D) error.Error} (h : StepsW W rel X r) :
    HandleOkG dual inst vinst Abs env cfg rs io s msg (r, io) := by
  refine ⟨hcap, ?_⟩
  cases r with
  | Err e =>
    rcases h with h | h
    · exact Or.inl ⟨RefusedD.of fun fresh => by rw [hstep]; exact refused_bind h, rfl⟩
    · exact Or.inr ⟨hW e h, hkey⟩
  | Ok st =>
    obtain ⟨a, rfl, ha⟩ := h
    refine ⟨fun _ => ⟨ByteArray.empty, ByteArray.empty⟩, f a, [], ByteArray.empty,
      by rw [hstep]; rfl, hrel st a rfl ha, by simp, ?_⟩
    cases s <;> rfl

/-- The answer to the server's Finished is never empty: it ends in the client's. -/
theorem finished_sends {n : Tls.Spec.Negotiated} {m f : ByteArray}
    {y : Tls.Spec.Established × List ByteArray} (h : Tls.Spec.onFinished n m f = .ok y) :
    y.2 ≠ [] := by
  unfold Tls.Spec.onFinished at h
  dsimp only at h
  repeat' first
    | (obtain ⟨_, -, h⟩ := except_inv h)
    | split at h
  all_goals (cases h; simp)

theorem dispatch_spec {dual : Bool} {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {env : handshake.Env P V}
    {cfg : Tls.Spec.ClientConfig Pk}
    (law : Laws inst vinst Abs env cfg) {rs : Nat} {io : connection.Io P H K E D}
    {st : handshake.State P H K E D} {s : Tls.Spec.Session}
    (hs : StateRepG dual inst Abs env rs io st s)
    (msg : Slice Std.U8) (hw : Whole msg.val) {q : Tls.Spec.ClientState}
    (hq : specRecv s.state (recvOf (bs msg.val)) = .ok q) :
    handshake.State.dispatch inst vinst st env io msg ⦃ x =>
      HandleOkG dual inst vinst Abs env cfg rs io s (bs msg.val) x ⦄ := by
  have hadm := admitted hq
  unfold handshake.State.dispatch
  cases st <;> cases s <;> simp only [StateRepG] at hs
  case WaitServerHello.waitSh w h =>
    obtain ⟨hrep, hcap, hr, hwr⟩ := hs
    obtain ⟨ht, hone⟩ := hadm
    have hkey : Keyed inst io := fun w h => by rw [hwr] at h; cases h
    dsimp only
    cases hhrr : Tls.Spec.isHelloRetryRequest (bs msg.val) with
    | false =>
      apply WP.spec_mono (server_hello_plain_spec law.hmac law.key law.hash io hcap hrep.offer
        hrep.shares hrep.prior msg hw ht hhrr)
      rintro ⟨r, io'⟩ ⟨q1, q2, q3⟩
      refine ⟨by rw [q1]; exact hcap, ?_⟩
      cases r with
      | Err e =>
        rcases q3 with q3 | q3
        · exact Or.inl ⟨RefusedD.of fun fresh => by
            rw [step_hello cfg fresh _ ht hhrr]; exact refused_bind q3.1, q3.2⟩
        · exact Or.inr ⟨KeyWhy.msg q3.1, hkey.of_write q3.2⟩
      | Ok st =>
        obtain ⟨n, hx, k, rfl, hk, hlive⟩ := q3
        refine ⟨fun _ => ⟨ByteArray.empty, ByteArray.empty⟩, .waitEe n, [], ByteArray.empty, ?_,
          ⟨⟨hk, ?_⟩, hlive⟩, ?_, rfl⟩
        · rw [step_hello cfg _ _ ht hhrr, hx]; rfl
        · obtain ⟨_, -, hx⟩ := except_inv hx
          have := hello_keeps hx
          have := prior_few hrep.prior
          omega
        · dsimp only; rw [q1]; simp
    | true =>
      have hret := hone hhrr
      have hp := hrep.prior
      cases hpr : w.prior with
      | Retried t r => rw [hpr] at hp; obtain ⟨_, _, h1, -⟩ := hp; rw [hret] at h1; cases h1
      | First ch a =>
      by_cases hc : FirstShares env w h ch a
      swap
      · have ha : dual = true ∧ a = none := by
          have hf := hrep.first ch a hpr
          cases dual
          · exact absurd hf hc
          · rcases hf with hf | hf
            · exact ⟨rfl, hf⟩
            · exact absurd hf hc
        obtain ⟨rfl, rfl⟩ := ha
        apply WP.spec_mono (server_hello_retry_none (vinst := vinst) (env := env) io h msg hw hhrr hpr)
        rintro ⟨r, io'⟩ ⟨rfl, q⟩
        refine ⟨hcap, ?_⟩
        cases r with
        | Ok _ => exact q.elim
        | Err e =>
          rcases q with q | q | q
          · exact Or.inl ⟨Or.inl fun fresh => by
              rw [step_retry cfg fresh _ hhrr hret]; exact refused_bind (q fresh), rfl⟩
          · exact Or.inr ⟨.hs (Or.inl q), hkey⟩
          · exact Or.inl ⟨Or.inr ⟨⟨⟨h, rfl, hret⟩, hhrr⟩, q⟩, rfl⟩
      have hrep0 : HelloRep inst Abs env w h := hrep.committed fun ch' sa' hp' => by
        rw [hpr] at hp'; cases hp'; exact hc
      apply WP.spec_mono (server_hello_retry_spec law.envOk law.hash law.gen io hcap hrep0 msg hw hhrr hpr)
      rintro ⟨r, io'⟩ ⟨q1, q2, q3, q4⟩
      refine ⟨q1, ?_⟩
      cases r with
      | Err e =>
        rcases q4 with q4 | q4
        · exact Or.inl ⟨RefusedD.of fun fresh => by
            rw [step_retry cfg fresh _ hhrr hret]; exact refused_bind (q4.1 fresh), q4.2⟩
        · refine Or.inr ⟨?_, hkey.of_write q3⟩
          rcases q4 with ⟨q4, rfl⟩ | ⟨rfl, q4⟩ | ⟨rfl, q4⟩ | ⟨rfl, q4⟩
          · exact .hs (Or.inl q4)
          · exact .provider q4
          · obtain ⟨fresh, a, ha⟩ := q4
            exact .unencodable rfl ⟨fresh, a, ha⟩
          · exact .full q4 (.retry ⟨h, rfl⟩ hhrr)
      | Ok st =>
        obtain ⟨fresh, h', w', hx, rfl, hrep', ch2, r, hl, hrec, hout⟩ := q4
        refine ⟨fresh, .waitSh h', h'.messages.getLast?.toList, ccsRecord io.ccs_sent ++ r, ?_,
          ⟨⟨hrep'.bounds, hrep'.offer, hrep'.shares, hrep'.prior, fun ch sa hp =>
            by cases dual; exact hrep'.first ch sa hp; exact Or.inr (hrep'.first ch sa hp)⟩,
            q1, ?_, ?_⟩, ?_, ?_⟩
        · rw [step_retry cfg fresh _ hhrr hret]
          exact (congrArg (Except.bind · _) hx)
        · rw [← hr]; exact q2
        · rw [← hwr]; exact q3
        · rw [hout, ByteArray.append_assoc]
        · rw [hl]; exact ⟨r, hrec, rfl⟩
  case WaitEncryptedExtensions.waitEe k n =>
    step with encrypted_extensions_spec law.hash hs.1.1 (by have := hs.1.2; omega) msg hw hadm as ⟨r, hr⟩
    refine handle_quiet hs.2.cap hs.2.keyed (fun fresh => step_extensions cfg fresh _ hadm) ?_
      (fun e h => .hs (Or.inl h)) (by rw [law.alpn]; exact hr)
    rintro _ n' hx ⟨k', rfl, hk⟩
    obtain ⟨_, -, hx⟩ := except_inv hx
    exact ⟨⟨hk, by have := (extensions_keeps hx).2; have := hs.1.2; omega⟩, live_keeps (extensions_keeps hx) hs.2⟩
  case WaitCertificateOrRequest.waitCertCr k n =>
    dsimp only
    have h4 := hw.header
    step as ⟨i, hi⟩
    have h0 : (bs msg.val)[0]!.toNat = i.val := by
      rw [bs_get0 _ (by omega), w8_toNat, getElem!_pos msg.val 0 (by omega), ← hi]
    split
    · rename_i hi13
      have ht : (bs msg.val)[0]!.toNat = 13 := by rw [h0]; exact (eq_certificate_request i).mp hi13
      step with certificate_request_spec law.hash hs.1.1 (by have := hs.1.2; omega) msg hw ht as ⟨r, hr⟩
      refine handle_quiet hs.2.cap hs.2.keyed (fun fresh => step_request cfg fresh _ ht) ?_
        (fun e h => .hs (Or.inl h)) hr
      rintro _ n' hx ⟨k', rfl, hk⟩
      obtain ⟨_, -, hx⟩ := except_inv hx
      exact ⟨⟨hk, by have := (request_keeps hx).2; have := hs.1.2; omega⟩, live_keeps (request_keeps hx) hs.2⟩
    · rename_i hi13
      have ht : (bs msg.val)[0]!.toNat = 11 := by
        rcases hadm with h | h
        · exact absurd ((eq_certificate_request i).mpr (by rw [← h0]; exact h)) hi13
        · exact h
      step with certificate_spec law.hash hs.1.1 (by have := hs.1.2; omega) msg hw ht as ⟨r, hr⟩
      refine handle_quiet hs.2.cap hs.2.keyed (fun fresh => step_certificate cfg fresh _ ht (.inl rfl)) ?_
        (fun e h => .hs (Or.inl h)) hr
      rintro _ x hx ⟨w, rfl, hk⟩
      obtain ⟨_, -, hx⟩ := except_inv hx
      exact ⟨⟨hk, by have := (certificate_keeps hx).2; have := hs.1.2; omega⟩, live_keeps (certificate_keeps hx) hs.2⟩
  case WaitCertificate.waitCert k n =>
    step with certificate_spec law.hash hs.1.1 (by have := hs.1.2; omega) msg hw hadm as ⟨r, hr⟩
    refine handle_quiet hs.2.cap hs.2.keyed (fun fresh => step_certificate cfg fresh _ hadm (.inr rfl)) ?_
        (fun e h => .hs (Or.inl h)) hr
    rintro _ x hx ⟨w, rfl, hk⟩
    obtain ⟨_, -, hx⟩ := except_inv hx
    exact ⟨⟨hk, by have := (certificate_keeps hx).2; have := hs.1.2; omega⟩, live_keeps (certificate_keeps hx) hs.2⟩
  case WaitCertificateVerify.waitCv w n chain =>
    obtain ⟨_, hauth⟩ := law.auth
    step with certificate_verify_spec hauth law.schemes law.hash hs.1.1 (by have := hs.1.2; omega) msg hw hadm as ⟨r, hr⟩
    refine handle_quiet hs.2.cap hs.2.keyed (fun fresh => step_verify cfg fresh _ hadm) ?_
      (fun e h => .hs (Or.inr h)) hr
    rintro _ n' hx ⟨k', rfl, hk⟩
    obtain ⟨_, -, hx⟩ := except_inv hx
    exact ⟨⟨hk, by have := (verify_keeps hx).2; have := hs.1.2; omega⟩, live_keeps (verify_keeps hx) hs.2⟩
  case WaitFinished.waitFinished k n =>
    apply WP.spec_mono (finished_spec (vinst := vinst) law.hmac law.key law.hash hs.1.1 hs.2 (by have := hs.1.2; omega) msg hw hadm)
    rintro ⟨r, io'⟩ ⟨q1, q2⟩
    refine ⟨q1, ?_⟩
    cases r with
    | Err e =>
      rcases q2 with q2 | q2
      · exact Or.inl ⟨RefusedD.of fun fresh => by
          rw [step_finished cfg fresh _ hadm]; exact refused_bind q2.1, q2.2⟩
      · exact Or.inr q2
    | Ok st =>
      obtain ⟨y, hy, c, rfl, hest, hlive, hk, sealed, hk1, hf, hout⟩ := q2
      refine ⟨fun _ => ⟨ByteArray.empty, ByteArray.empty⟩, .connected y.1, y.2,
        ccsRecord io.ccs_sent ++ sealed, ?_, ⟨hest, hlive⟩, ?_, ?_⟩
      · rw [step_finished cfg _ _ hadm, hy]; rfl
      · rw [hout, ByteArray.append_assoc]
      · obtain ⟨_, -, hy⟩ := except_inv hy
        have hne := finished_sends hy
        unfold Output
        split
        · rename_i h1 h2; exact absurd h2 hne
        · rename_i h1 _; cases h1
        · rename_i n' sent h1 _; cases h1; exact ⟨hk, sealed, hk1, hf, rfl⟩
        · rename_i h1 _ _; exact (h1 n rfl).elim
  case Connected.connected c e =>
    simp only [error.Error.unexpected, bind_ok, WP.spec_ok]
    exact ⟨hs.2.cap, Or.inl ⟨RefusedD.of fun fresh =>
      ⟨.unexpectedMessage, step_other cfg fresh _ _ trivial, rfl⟩, rfl⟩⟩

/-- `State::handle` is `Tls.Spec.clientStep`. -/
theorem handle_spec {dual : Bool} {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {env : handshake.Env P V}
    {cfg : Tls.Spec.ClientConfig Pk}
    (law : Laws inst vinst Abs env cfg) {rs : Nat} {io : connection.Io P H K E D}
    (hcap : io.out.val.length ≤ outCap)
    {st : handshake.State P H K E D} {s : Tls.Spec.Session}
    (hs : StateRepG dual inst Abs env rs io st s)
    (msg : Slice Std.U8) (hw : Whole msg.val) :
    handshake.State.handle inst vinst st env io msg ⦃ x =>
      HandleOkG dual inst vinst Abs env cfg rs io s (bs msg.val) x ⦄ := by
  unfold handshake.State.handle
  step with phase_spec hs as ⟨p, hp⟩
  step with received_spec msg hw.header as ⟨r, hr⟩
  step with next_spec p r as ⟨r1, hr1⟩
  rw [hp, hr] at hr1
  cases r1 with
  | Err e =>
    obtain ⟨a, ha, hea⟩ := hr1
    question
    exact ⟨hcap, Or.inl ⟨RefusedD.of fun fresh => ⟨a, step_refuses cfg fresh _ s a ha, hea⟩, rfl⟩⟩
  | Ok val =>
  question
  step with dispatch_spec law hs msg hw hr1 as ⟨r2, io1, hx⟩
  cases r2 with
  | Err e => question; exact hx
  | Ok st' =>
  question
  have hx' := hx
  obtain ⟨-, fresh, s', sent, o, h1, h2, -⟩ := hx'
  step with phase_spec h2 as ⟨p1, hp1⟩
  have h3 := step_state cfg fresh _ s s' sent h1
  rw [hr1] at h3
  have h4 : absPhase val = s'.state := by simpa using h3
  obtain rfl : p1 = val := absPhase_inj (by rw [hp1, h4])
  rw [phase_eq_self]
  simp only [bind_ok]
  rw [(massert_ok _).mpr trivial]
  simp only [bind_ok, WP.spec_ok]
  exact hx

end TlsClient.SessionP
