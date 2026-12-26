import TlsClient.Proofs.Wire

/-!
# A connected client's messages (RFC 9846 section 4.7)

`post_handshake` is `Tls.Spec.postHandshake`, and `update_write_key` the client's own KeyUpdate.
-/

open Aeneas Aeneas.Std Result ControlFlow
open tls_client

namespace TlsClient.SessionP

open TlsClient.CodecP TlsClient.RecordP TlsClient.MessageP TlsClient.ChecksP TlsClient.SuiteP
  TlsClient.ProtectP TlsClient.AgreeP TlsClient.ScheduleP TlsClient.EncodeP TlsClient.MachineP
  TlsClient.HkdfP

variable {P V H K E D Pk : Type}

/-- The most records that the client protects under one key before it updates the key. -/
def keyUpdateAfter : Nat := 2 ^ 24

theorem update_seq {ws : Nat} (h : ws ≤ keyUpdateAfter) : ws ≤ Tls.Spec.maxSequenceNumber := by
  unfold keyUpdateAfter at h; unfold Tls.Spec.maxSequenceNumber; omega

theorem max_key_updates : connection.MAX_KEY_UPDATES ⦃ n => n.val = Tls.Spec.maxKeyUpdates ⦄ := by
  unfold connection.MAX_KEY_UPDATES
  step as ⟨i, hi⟩
  have hi : i.val = 2 ^ 48 := by
    rw [hi]; norm_num [U64.size, U64.numBits, Nat.shiftLeft_eq]
  step as ⟨n, hn⟩
  rw [hn, hi]; rfl

/-- `update_write_key`: a KeyUpdate under the old key, then the next generation's key. -/
theorem update_write_key_spec {inst : provider.Provider P H K E D} {p : P}
    (law : HmacLaw inst p) (klaw : KeyLaw inst p)
    (self : connection.Connection P H K E D) (cs : suite.CipherSuite) (cur : schedule.Secret)
    (hw : Wf cur) {ws : Nat} (hcap : self.io.out.val.length ≤ outCap)
    (hwr : ∃ w, self.io.write = some w ∧ DirRep inst (specSuite cs) (sec cur) ws w)
    (hseq : ws ≤ Tls.Spec.maxSequenceNumber) :
    connection.Connection.update_write_key inst self p cs cur ⦃ x =>
      x.2 = { self with io := x.2.io } ∧ x.2.io.out.val.length ≤ outCap ∧
      x.2.io.read = self.io.read ∧ (∃ o, bs x.2.io.out.val = bs self.io.out.val ++ o) ∧
      match x.1 with
      | .Ok next => Wf next ∧ Tls.Spec.nextApplicationTrafficSecret (specSuite cs).hash (sec cur) =
          some (sec next) ∧ (∃ w, x.2.io.write = some w ∧ DirRep inst (specSuite cs) (sec next) 0 w) ∧
          ∃ k r, Tls.Spec.trafficKeys (specSuite cs) (sec cur) = some k ∧
            Tls.Spec.protectRecord (specSuite cs) k.key k.iv ws .handshake Tls.Spec.keyUpdateMessage 0 =
              some r ∧ bs x.2.io.out.val = bs self.io.out.val ++ r
      | .Err e => Keyed inst x.2.io ∧
          ((e = .BufferFull ∧ outCap < self.io.out.val.length + 27) ∨
            (e = .Provider ∧ ProviderFails inst p) ∨
            (e = .Provider ∧ ∃ k, Tls.Spec.trafficKeys (specSuite cs) (sec cur) = some k ∧
              Tls.Spec.protectRecord (specSuite cs) k.key k.iv ws .handshake
                Tls.Spec.keyUpdateMessage 0 = none)) ⦄ := by
  obtain ⟨w, hwr, k, hk, hiv, hp⟩ := hwr
  unfold connection.Connection.update_write_key
  simp only [lift, bind_ok]
  have hkm : (Array.to_slice connection.KEY_UPDATE_MESSAGE).val.length = 5 := by
    simp [Array.to_slice]
  have hkb : bs (Array.to_slice connection.KEY_UPDATE_MESSAGE).val = Tls.Spec.keyUpdateMessage := by
    simp only [connection.KEY_UPDATE_MESSAGE]; decide +kernel
  step with send_handshake_spec self.io hcap hwr hp hiv hseq
    (Array.to_slice connection.KEY_UPDATE_MESSAGE) (by omega) (by omega) as ⟨r, io1, q1, q2, q3, q4⟩
  cases r with
  | Err e =>
    question
    refine ⟨trivial, q1, q2, ⟨ByteArray.empty, ?_⟩, q4.2.1,
      q4.2.2.imp (fun h => ⟨h.1, by omega⟩) (fun h => Or.inr ⟨h.1, k, hk, by rw [← hkb]; exact h.2⟩)⟩
    rw [show io1.out = self.io.out from q4.1]; simp
  | Ok u =>
  obtain ⟨o, hrec, ho, w1, hw1, hp1⟩ := q4
  rw [hkb] at hrec
  question
  step with SuiteP.hash_spec cs as ⟨alg, halg⟩
  step with next_application_traffic_secret_spec law alg cur hw as ⟨next, n1, n2, n3⟩
  rw [halg] at n3
  step with protection_spec law klaw cs next n1 as ⟨r1, hr1⟩
  cases r1 with
  | Err e => question; exact ⟨trivial, q1, q2, ⟨o, ho⟩, keyed_some hw1 hiv hp1, Or.inr (Or.inl hr1)⟩
  | Ok pr =>
  question
  simp only [connection.Io.install_write, bind_ok, WP.spec_ok]
  exact ⟨trivial, q1, q2, ⟨o, ho⟩, n1, n3, ⟨_, rfl, hr1⟩, k, o, hk, hrec, ho⟩

theorem spec_types : Tls.Spec.HandshakeType.newSessionTicket = 4 ∧
    Tls.Spec.HandshakeType.keyUpdate = 24 := ⟨rfl, rfl⟩

/-- The messages that appendix A.1 admits once connected. -/
theorem connected_admits {msg : ByteArray} :
    (msg[0]!.toNat = 4 ∨ msg[0]!.toNat = 24 → ∃ q, specRecv .connected (recvOf msg) = .ok q) ∧
    (¬ (msg[0]!.toNat = 4 ∨ msg[0]!.toNat = 24) →
      specRecv .connected (recvOf msg) = .error .unexpectedMessage) := by
  constructor
  · rintro (h | h) <;> rw [recv_type _ (by omega), h] <;>
      exact ⟨_, rfl⟩
  · intro h
    by_cases h2 : msg[0]!.toNat = 2
    · cases hr : Tls.Spec.isHelloRetryRequest msg with
      | true => rw [recv_hrr _ hr]; rfl
      | false => rw [recv_hello _ hr h2]; rfl
    · rw [recv_type _ h2]
      unfold typeOf
      repeat' split
      all_goals first | rfl | (simp_all [spec_types])

theorem post_handshake_spec {inst : provider.Provider P H K E D} {env : handshake.Env P V}
    (law : HmacLaw inst env.p) (klaw : KeyLaw inst env.p)
    (cfg : Tls.Spec.ClientConfig Pk)
    (self : connection.Connection P H K E D) (c : handshake.Connected)
    {e : Tls.Spec.Established} (he : EstRep env c e) {rs ws : Nat}
    (hl : Live inst e.suite self.io e.serverApp e.clientApp rs ws) (hws : ws ≤ keyUpdateAfter)
    (msg : Slice Std.U8) (hw : Whole msg.val) :
    connection.Connection.post_handshake inst self env.p c msg ⦃ x =>
      x.2 = { self with io := x.2.io } ∧ x.2.io.out.val.length ≤ outCap ∧
      (∃ o, bs x.2.io.out.val = bs self.io.out.val ++ o) ∧ match x.1 with
      | .Ok c' => ∃ e' ws', Tls.Spec.Takes cfg (.connected e) (bs msg.val) (.connected e') ∧
          EstRep env c' e' ∧ ws' ≤ keyUpdateAfter ∧
          Live inst e'.suite x.2.io e'.serverApp e'.clientApp
            (if Tls.Spec.endsRecord (bs msg.val) then 0 else rs) ws'
      | .Err err => (Refused (Tls.Spec.postHandshake e (bs msg.val)) err ∧ x.2.io = self.io) ∨
          MsgWhy inst vinst env x.2.io.out.val.length (.connected e) (bs msg.val) err ∧
            Keyed inst x.2.io ⦄ := by
  have same : ∃ o, bs self.io.out.val = bs self.io.out.val ++ o := ⟨ByteArray.empty, by simp⟩
  have h4 := hw.header
  unfold connection.Connection.post_handshake
  step with received_spec msg hw.header as ⟨r, hr⟩
  step with next_spec machine.Phase.Connected r as ⟨r1, hr1⟩
  rw [hr, show absPhase machine.Phase.Connected = .connected from rfl] at hr1
  obtain ⟨adm1, adm2⟩ := connected_admits (msg := bs msg.val)
  cases r1 with
  | Err err =>
    obtain ⟨a, ha, hea⟩ := hr1
    have hn : ¬ ((bs msg.val)[0]!.toNat = 4 ∨ (bs msg.val)[0]!.toNat = 24) := fun h => by
      obtain ⟨q, hq⟩ := adm1 h; rw [hq] at ha; cases ha
    rw [adm2 hn] at ha
    cases ha
    question
    refine ⟨trivial, hl.cap, same, Or.inl ⟨⟨_, ?_, hea⟩, trivial⟩⟩
    unfold Tls.Spec.postHandshake
    simp only [spec_types]
    push_neg at hn
    simp [hn]; rfl
  | Ok q =>
  have hadm : (bs msg.val)[0]!.toNat = 4 ∨ (bs msg.val)[0]!.toNat = 24 := by
    by_contra hn; rw [adm2 hn] at hr1; cases hr1
  question
  step as ⟨t, ht⟩
  have h0 : (bs msg.val)[0]!.toNat = t.val := by
    rw [bs_get0 _ (by omega), w8_toNat, getElem!_pos msg.val 0 (by omega), ← ht]
  have hns : messages.handshake_type.NEW_SESSION_TICKET.val = 4 := by
    simp [messages.handshake_type.NEW_SESSION_TICKET]
  by_cases htk : t = messages.handshake_type.NEW_SESSION_TICKET
  · rw [ite_of_pos htk]
    have ht4 : (bs msg.val)[0]!.toNat = 4 := by rw [h0, htk, hns]
    have hpost : Tls.Spec.postHandshake e (bs msg.val) = .ok (e, false) := by
      unfold Tls.Spec.postHandshake
      simp only [ht4, spec_types]
      rfl
    have hend : Tls.Spec.endsRecord (bs msg.val) = false := by
      unfold Tls.Spec.endsRecord; rw [ht4]; rfl
    question
    refine ⟨trivial, hl.cap, same, e, ws, .post hpost, he, hws, ?_⟩
    rw [hend]; exact hl
  · rw [ite_of_neg htk]
    have ht24 : (bs msg.val)[0]!.toNat = 24 := by
      rcases hadm with h | h
      · exact absurd (UScalar.val_eq_imp _ _ (by rw [hns, ← h0, h])) htk
      · exact h
    have hend : Tls.Spec.endsRecord (bs msg.val) = true := by
      unfold Tls.Spec.endsRecord; rw [ht24]; rfl
    have hpost : Tls.Spec.postHandshake e (bs msg.val) =
        (Tls.Spec.decoded (Tls.Spec.Decoder.run Tls.Spec.decodeKeyUpdateBody
          (bs (msg.val.drop 4)))).bind fun r =>
            (Tls.Spec.computed (Tls.Spec.nextApplicationTrafficSecret e.suite.hash
              e.serverApp)).bind fun server =>
                .ok ({ e with serverApp := server },
                  decide (r = .updateRequested ∧ e.keyUpdatesSent < Tls.Spec.maxKeyUpdates)) := by
      unfold Tls.Spec.postHandshake
      simp only [ht24, spec_types]
      rw [decode_whole 24 _ msg.val hw ht24]
      rfl
    step with body_spec msg hw as ⟨s, hs⟩
    step with decode_key_update_spec s as ⟨r2, hd⟩
    rw [hs] at hd
    cases r2 with
    | Err err =>
      question
      refine ⟨trivial, hl.cap, same, ?_⟩
      rw [hpost]
      have := steps_decodeW (r := fun (_ : Unit) _ => True)
        (fun r => (Tls.Spec.computed (Tls.Spec.nextApplicationTrafficSecret e.suite.hash
              e.serverApp)).bind fun server =>
                Except.ok ({ e with serverApp := server },
                  decide (r = .updateRequested ∧ e.keyUpdatesSent < Tls.Spec.maxKeyUpdates)))
        hd (W := MsgWhy inst vinst env self.io.out.val.length (.connected e) (bs msg.val))
        (fun h _ => h.elim)
      exact Or.imp (⟨·, trivial⟩) (⟨·, hl.keyed⟩) this
    | Ok requested =>
    obtain ⟨b, hb, hreq⟩ := hd
    question
    step with SuiteP.hash_spec c.suite as ⟨alg, halg⟩
    step with next_application_traffic_secret_spec law alg c.server_app he.serverW
      as ⟨s1, n1, n2, n3⟩
    rw [halg, he.suite, he.server] at n3
    rw [hb, n3] at hpost
    have hdec : decide (b = .updateRequested ∧ e.keyUpdatesSent < Tls.Spec.maxKeyUpdates) =
        decide (requested = true ∧ e.keyUpdatesSent < Tls.Spec.maxKeyUpdates) := by
      rw [hreq]; simp
    have hpost : Tls.Spec.postHandshake e (bs msg.val) =
        .ok ({ e with serverApp := sec s1 },
          decide (requested = true ∧ e.keyUpdatesSent < Tls.Spec.maxKeyUpdates)) := by
      rw [hpost, ← hdec]; rfl
    step with protection_spec law klaw c.suite s1 n1 as ⟨r3, hr3⟩
    cases r3 with
    | Err err => question; exact ⟨trivial, hl.cap, same, Or.inr ⟨by rw [hr3.1]; exact .provider hr3.2, hl.keyed⟩⟩
    | Ok pr =>
    question
    simp only [connection.Io.install_read, bind_ok]
    rw [hend]
    rw [he.suite] at hr3
    cases requested with
    | false =>
      simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
      have hpost : Tls.Spec.postHandshake e (bs msg.val) =
          .ok ({ e with serverApp := sec s1 }, false) := by rw [hpost]; simp
      refine ⟨trivial, hl.cap, same, _, ws, .post hpost, ?_, hws, hl.cap, ⟨_, rfl, hr3⟩, hl.write⟩
      exact { he with serverW := n1, server := rfl }
    | true =>
      simp only [ite_true]
      step with max_key_updates as ⟨m, hm⟩
      have hu := he.updates
      by_cases hlim : c.key_updates_sent < m
      swap
      · simp only [ite_of_neg hlim, WP.spec_ok]
        have hlim : ¬ e.keyUpdatesSent < Tls.Spec.maxKeyUpdates := by
          rw [← hu, ← hm]; exact hlim
        have hpost : Tls.Spec.postHandshake e (bs msg.val) =
            .ok ({ e with serverApp := sec s1 }, false) := by rw [hpost]; simp [hlim]
        refine ⟨trivial, hl.cap, same, _, ws, .post hpost, ?_, hws, hl.cap, ⟨_, rfl, hr3⟩, hl.write⟩
        exact { he with serverW := n1, server := rfl }
      rw [ite_of_pos hlim]
      have hlim' : c.key_updates_sent.val < Tls.Spec.maxKeyUpdates := by rw [← hm]; exact hlim
      have hmax : Tls.Spec.maxKeyUpdates = 281474976710655 := by
        norm_num [Tls.Spec.maxKeyUpdates]
      have hlim : e.keyUpdatesSent < Tls.Spec.maxKeyUpdates := by rw [← hu]; exact hlim'
      have hpost : Tls.Spec.postHandshake e (bs msg.val) =
          .ok ({ e with serverApp := sec s1 }, true) := by rw [hpost]; simp [hlim]
      step with update_write_key_spec law klaw { self with io := { self.io with read := some pr } }
        c.suite c.client_app he.clientW hl.cap
        (by rw [he.suite, he.client]; exact hl.write) (update_seq hws)
        as ⟨r4, self1, u1, u2, u3, o, uo, u5⟩
      have hself : self1 = { self with io := self1.io } := by rw [u1]
      cases r4 with
      | Err err =>
        question
        refine ⟨hself, u2, ⟨o, uo⟩, Or.inr ⟨?_, u5.1⟩⟩
        have hle : self.io.out.val.length ≤ self1.io.out.val.length := by
          have := congrArg ByteArray.size uo
          rw [ByteArray.size_append, bs_size, bs_size] at this; omega
        rcases u5.2 with ⟨rfl, hf⟩ | ⟨rfl, hp⟩ | ⟨rfl, k, hk, hn⟩
        · exact .full (n := 27) (by first | omega | (simp at hf; omega)) (.keyUpdate ⟨e, rfl⟩ ht24)
        · exact .provider hp
        · simp only [he.suite, he.client] at hk hn
          exact .unsealed rfl hk (update_seq hws) (by unfold Tls.Spec.keyUpdateMessage; decide) hn
      | Ok next =>
        question
        step as ⟨i3, hi3⟩
        obtain ⟨v1, v2, v3, -⟩ := u5
        rw [he.suite, he.client] at v2
        rw [he.suite] at v3
        refine ⟨hself, u2, ⟨o, uo⟩,
          { e with serverApp := sec s1, clientApp := sec next,
                   keyUpdatesSent := e.keyUpdatesSent + 1 }, 0,
          .update hpost (by unfold Tls.Spec.updateClient; simp only [hlim, ite_true, v2]; rfl), ?_,
          by unfold keyUpdateAfter; omega, u2, ⟨_, u3, hr3⟩, v3⟩
        exact
          { he with serverW := n1, server := rfl, clientW := v1, client := rfl,
                    updates := by show i3.val = e.keyUpdatesSent + 1; rw [hi3, hu] }

end TlsClient.SessionP
