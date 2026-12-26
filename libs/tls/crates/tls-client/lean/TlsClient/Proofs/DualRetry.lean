import TlsClient.Proofs.DualSim
import TlsClient.Proofs.Inbox

/-!
# The dual client's HelloRetryRequest

The dual client takes a HelloRetryRequest before its TLS 1.3 code runs, and starts that code in the
second `WAIT_SH`. `run_append` joins the two runs into the specification's one, and `no_esc` shows
that a run from a second `WAIT_SH` never reaches a first one, so `run_sim` leaves no `EscRun`
there.
-/

namespace TlsClient.DualP

open Tls.Spec

variable {K : Type} {cfg : ClientConfig K}

/-- The client in `WAIT_SH` before any octets. -/
def startConn (h : Hello) : Connection :=
  ⟨.waitSh h, 0, ByteArray.empty, ByteArray.empty, false⟩

theorem run_append {h h2 : Hello} {b0 : ByteArray} (h0 : Run cfg h b0 (startConn h2))
    {b1 : ByteArray} {c : Connection} (hr : Run cfg h2 b1 c) : Run cfg h (b0 ++ b1) c := by
  induction hr with
  | start => rw [ByteArray.append_empty]; exact h0
  | record hc ho hr ih => rw [← ByteArray.append_assoc]; exact .record ih ho hr
  | update hc hs hu ih => exact .update ih hs hu
  | ignored hc ho x ih => rw [← ByteArray.append_assoc]; exact .ignored ih ho x

theorem rejects_append {h h2 : Hello} {b0 : ByteArray} (h0 : Run cfg h b0 (startConn h2))
    {b1 : ByteArray} {s : Session} {a : AlertDescription} (hr : Rejects cfg h2 b1 s a) :
    Rejects cfg h (b0 ++ b1) s a := by
  cases hr with
  | record hc ho hr => rw [← ByteArray.append_assoc]; exact .record (run_append h0 hc) ho hr
  | overflow hc ho hl => rw [← ByteArray.append_assoc]; exact .overflow (run_append h0 hc) ho hl

theorem ends_append {h h2 : Hello} {b0 : ByteArray} (h0 : Run cfg h b0 (startConn h2))
    {b1 : ByteArray} {d : Nat} (hr : Ends cfg h2 b1 d) : Ends cfg h (b0 ++ b1) d := by
  cases hr with
  | record hc ho he => rw [← ByteArray.append_assoc]; exact .record (run_append h0 hc) ho he

theorem alt_append {h h2 : Hello} {b0 : ByteArray} (h0 : Run cfg h b0 (startConn h2))
    {b1 : ByteArray} {a : AlertDescription} (hr : AltRun cfg h2 b1 a) :
    AltRun cfg h (b0 ++ b1) a := by
  obtain ⟨b, c', r, h1, ho, k, rfl⟩ := hr
  exact ⟨b0 ++ b, c', r, run_append h0 h1, ho, k, by rw [ByteArray.append_assoc]⟩

/-! ## No first `WAIT_SH` after a second -/

/-- Every `WAIT_SH` that `s` is has had its HelloRetryRequest. -/
def Retried (s : Session) : Prop := ∀ h, s = .waitSh h → h.retry.isSome = true

theorem step_sh_out {fresh : NamedGroup → ClientKey} {s s' : Session} {msg : ByteArray}
    {sent : List ByteArray} (h : clientStep cfg fresh s msg = .ok (s', sent))
    (hs' : ∃ h2, s' = .waitSh h2) : ∃ h1, s = .waitSh h1 ∧ h1.retry = none := by
  obtain ⟨h2, rfl⟩ := hs'
  cases s with
  | waitSh h1 =>
    cases hr : h1.retry with
    | none => exact ⟨h1, rfl, hr⟩
    | some r =>
      exfalso
      cases hh : isHelloRetryRequest msg
      · rw [step_sh_eq cfg fresh h1 hh] at h
        by_cases ht : msg[0]!.toNat ≠ HandshakeType.serverHello
        · rw [if_pos ht] at h; cases h
        · rw [if_neg ht] at h
          obtain ⟨_, _, h⟩ := ok_bind h
          obtain ⟨_, _, h⟩ := ok_bind h
          cases h
      · rw [step_sh_hrr cfg fresh hh (by rw [hr]; rfl)] at h; cases h
  | waitEe n =>
    exfalso
    rw [step_ee_eq] at h
    by_cases ht : msg[0]!.toNat ≠ HandshakeType.encryptedExtensions
    · rw [if_pos ht] at h; cases h
    · rw [if_neg ht] at h
      obtain ⟨_, _, h⟩ := ok_bind h
      obtain ⟨_, _, h⟩ := ok_bind h
      cases h
  | waitCertCr n =>
    exfalso
    rw [step_certcr_eq] at h
    by_cases h1 : msg[0]!.toNat = HandshakeType.certificateRequest
    · rw [if_pos h1] at h
      obtain ⟨_, _, h⟩ := ok_bind h
      obtain ⟨_, _, h⟩ := ok_bind h
      cases h
    · rw [if_neg h1] at h
      by_cases h2 : msg[0]!.toNat = HandshakeType.certificate
      · rw [if_pos h2] at h
        obtain ⟨_, _, h⟩ := ok_bind h
        obtain ⟨_, _, h⟩ := ok_bind h
        cases h
      · rw [if_neg h2] at h; cases h
  | waitCert n =>
    exfalso
    rw [step_cert_eq] at h
    by_cases ht : msg[0]!.toNat ≠ HandshakeType.certificate
    · rw [if_pos ht] at h; cases h
    · rw [if_neg ht] at h
      obtain ⟨_, _, h⟩ := ok_bind h
      obtain ⟨_, _, h⟩ := ok_bind h
      cases h
  | waitCv n chain =>
    exfalso
    rw [step_cv_eq] at h
    by_cases ht : msg[0]!.toNat ≠ HandshakeType.certificateVerify
    · rw [if_pos ht] at h; cases h
    · rw [if_neg ht] at h
      obtain ⟨_, _, h⟩ := ok_bind h
      obtain ⟨_, _, h⟩ := ok_bind h
      cases h
  | waitFinished n =>
    exfalso
    unfold clientStep at h
    dsimp only at h
    revert h
    by_cases ht : msg[0]!.toNat ≠ HandshakeType.finished
    · rw [if_pos ht]; intro h; cases h
    rw [if_neg ht]
    intro h
    obtain ⟨_, _, h⟩ := ok_bind h
    obtain ⟨_, _, h⟩ := ok_bind h
    cases h
  | connected e => exfalso; unfold clientStep at h; cases h

theorem takes_out {s : Session} {msg : ByteArray} {h2 : Hello}
    (ht : Takes cfg s msg (.waitSh h2)) : ∃ h1, s = .waitSh h1 ∧ h1.retry = none := by
  cases ht with
  | handshake fresh h => exact step_sh_out h ⟨_, rfl⟩

theorem reads_retried {c c' : Connection} (hr : Reads cfg c c') (hs : Retried c.session) :
    Retried c'.session := by
  induction hr with
  | refl => exact hs
  | message hc hp hm ht hre ih =>
    intro h2 he
    simp only at he
    subst he
    obtain ⟨h1, k1, k2⟩ := takes_out ht
    have := ih h1 k1
    rw [k2] at this
    cases this

theorem receives_retried {c c' : Connection} {r : Record} (hr : Receives cfg c r c')
    (hs : Retried c.session) : Retried c'.session := by
  cases hr with
  | changeCipherSpec => exact hs
  | handshake ht ho h hp => exact reads_retried h hs
  | userCanceled => exact hs
  | closeNotify => exact hs
  | applicationData => exact hs

theorem run_retried {h : Hello} (hr0 : h.retry.isSome = true) {b : ByteArray} {c : Connection}
    (hr : Run cfg h b c) : Retried c.session := by
  induction hr with
  | start => intro h' he; injection he with he; subst he; exact hr0
  | record hc ho hr ih => exact receives_retried hr ih
  | update hc hs hu ih => intro h' he; simp only at he; cases he
  | ignored hc ho x ih => exact ih

/-- A run from a second `WAIT_SH` has no HelloRetryRequest in a first one. -/
theorem no_esc {h : Hello} (hr0 : h.retry.isSome = true) {b : ByteArray} : ¬ EscRun cfg h b := by
  rintro ⟨b0, c0, r, y, hc, -, ⟨x, -, -, c2, msg, rest, h0, hrd, -, -, hs2, hn, -⟩, -⟩
  have hc' : Retried c0.session := run_retried hr0 hc
  have := reads_retried hrd hc' h0 hs2
  rw [hn] at this
  cases this

/-! ## The record that ends the HelloRetryRequest -/

theorem step_hrr_ok {fresh : NamedGroup → ClientKey} {h h2 : Hello} {msg : ByteArray}
    {sh : ServerHello} (hn : h.retry = none) (hh : isHelloRetryRequest msg = true)
    (ht : msg[0]!.toNat = HandshakeType.serverHello)
    (hd : decodeMessage HandshakeType.serverHello decodeServerHelloBody msg = .ok sh)
    (hs : onHelloRetryRequest fresh h msg sh = .ok h2) :
    clientStep cfg fresh (.waitSh h) msg = .ok (.waitSh h2, h2.messages.getLast?.toList) := by
  unfold clientStep
  dsimp only
  rw [if_neg (by simpa using ht)]
  simp only [hh, hn, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hd,
    decoded, bind, Except.bind, hs]
  rfl

open TlsClient.InboxP in
/-- The record that ends a HelloRetryRequest, which the client takes in its first `WAIT_SH`, leaves
it in the second with nothing pending. -/
theorem hrr_run {h h2 : Hello} {W hs0 r : List Aeneas.Std.U8} {seq : Nat}
    (hrun : Run cfg h (bs W) (preConn h seq hs0)) (hr : WholeRec r) (ht : recType r = 22)
    (hl : recLen r ≤ 2 ^ 14) (hw : SessionP.Whole (hs0 ++ r.drop 5))
    (h2t : (hs0 ++ r.drop 5)[0]!.val = 2) {fresh : NamedGroup → ClientKey} {sent : List ByteArray}
    (hstep : clientStep cfg fresh (.waitSh h) (bs (hs0 ++ r.drop 5)) = .ok (.waitSh h2, sent)) :
    Run cfg h (bs (W ++ r)) (startConn h2) := by
  have hc := check_code (ProtectP.recordOf r) .handshake (by rw [rec_type, ht]; rfl) (by decide)
    (by rw [rec_frag_size hr]; exact hl)
  have h4 := hw.header
  have hend : endsRecord (bs (hs0 ++ r.drop 5)) = true := by
    unfold endsRecord
    rw [SessionP.bs_get (hs0 ++ r.drop 5) 0 (by omega), h2t]; decide
  have := Run.record (r := ProtectP.recordOf r) hrun rfl
    (Receives.handshake (x := bs (r.drop 5)) (ne_ccs (Or.inr ht))
      (by rw [open_pre, hc]; rfl)
      (Reads.message (msg := bs (hs0 ++ r.drop 5)) (rest := ByteArray.empty) (Reads.refl _)
        (by simp only [preConn]; rw [ByteArray.append_empty, ← bs_append])
        (SessionP.is_message hw) (Takes.handshake fresh hstep) (fun _ => rfl))
      (Or.inl (by simp)))
  rw [rec_bytes hr] at this
  simpa [preConn, startConn, hend] using this

end TlsClient.DualP
