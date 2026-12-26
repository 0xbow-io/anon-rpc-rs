import TlsClient.Proofs.DualFresh

/-!
# Plaintext records leave the handshake early

The records before the dual client's choice are plaintext: handshake, alert and
change_cipher_spec records of at most `2^14` octets. A run over such records reads at most the
ServerHello, so the client is in `WAIT_SH` or `WAIT_EE` and has received no application data.
-/

open Aeneas Aeneas.Std
open tls_client

namespace TlsClient.DualP

open Tls.Spec TlsClient.InboxP

/-- Plaintext records from the front. -/
inductive PlainL : List Std.U8 → Prop where
  | nil : PlainL []
  | cons {R z : List Std.U8} (hr : WholeRec R) (ht : typeOk (recType R)) (hl : recLen R ≤ 2 ^ 14)
      (hz : PlainL z) : PlainL (R ++ z)

theorem PlainL.snoc {W R : List Std.U8} (hW : PlainL W) (hr : WholeRec R)
    (ht : typeOk (recType R)) (hl : recLen R ≤ 2 ^ 14) : PlainL (W ++ R) := by
  induction hW with
  | nil => simpa using PlainL.cons hr ht hl .nil
  | cons h1 h2 h3 _ ih => rw [List.append_assoc]; exact .cons h1 h2 h3 ih

theorem plainL_of {W hs : List Std.U8} (h : Plain W hs) : PlainL W := by
  induction h with
  | nil => exact .nil
  | snoc _ hr ht hl ih => exact ih.snoc hr ht hl

theorem ofBA_bs (l : List Std.U8) : ofBA (bs l) = l := by
  apply bs_inj
  rw [bs_ofBA]

theorem cancel_left {a x y : ByteArray} (h : a ++ x = a ++ y) : x = y := by
  have e := congrArg ofBA h
  rw [ofBA_append, ofBA_append] at e
  rw [← bs_ofBA x, ← bs_ofBA y, List.append_cancel_left e]

/-- A record of the run is the next plaintext record. -/
theorem rec_eq {R z1 Y : List Std.U8} {t v : Nat} {f : ByteArray}
    (he : R ++ z1 = ofBA (encodeRecord t v f) ++ Y) (hr : WholeRec R) (ht : t < 256)
    (hf : f.size < 65536) : R = ofBA (encodeRecord t v f) ∧ z1 = Y := by
  obtain ⟨hw, hty, hln, -⟩ := enc_facts t v f ht hf
  have h1 := congrArg recLen he
  rw [recLen_app hr.1, recLen_app hw.1] at h1
  apply List.append_inj he
  rw [whole_len hr, whole_len hw, h1]

theorem rec_type_eq {R z1 Y : List Std.U8} {t v : Nat} {f : ByteArray}
    (he : R ++ z1 = ofBA (encodeRecord t v f) ++ Y) (hr : WholeRec R) :
    recType R = t % 256 := by
  have h1 := congrArg recType he
  rw [recType_app hr.1, recType_app (by rw [enc_data]; simp)] at h1
  rw [h1, enc_data]
  simp only [recType, List.getElem!_cons_zero, v8]

/-- The sessions a run over plaintext records reaches. -/
def Early (s : Session) : Prop := (∃ h, s = .waitSh h) ∨ ∃ n, s = .waitEe n

theorem early_hs {s : Session} (h : Early s) : s.handshaking = true := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

variable {K : Type} {cfg : ClientConfig K}

theorem sh_step_out {fresh : NamedGroup → ClientKey} {h : Hello} {msg : ByteArray} {s' : Session}
    {sent : List ByteArray} (hs : clientStep cfg fresh (.waitSh h) msg = .ok (s', sent)) :
    msg[0]!.toNat = HandshakeType.serverHello ∧ Early s' := by
  unfold clientStep at hs
  dsimp only at hs
  by_cases ht : msg[0]!.toNat ≠ HandshakeType.serverHello
  · rw [if_pos ht] at hs; cases hs
  rw [if_neg ht] at hs
  refine ⟨by omega, ?_⟩
  by_cases hq : (isHelloRetryRequest msg && h.retry.isSome) = true
  · rw [if_pos hq] at hs; cases hs
  rw [if_neg hq] at hs
  obtain ⟨sh, -, hs⟩ := ok_bind hs
  split at hs
  · obtain ⟨h', -, hs⟩ := ok_bind hs; cases hs; exact Or.inl ⟨_, rfl⟩
  · obtain ⟨n, -, hs⟩ := ok_bind hs; cases hs; exact Or.inr ⟨_, rfl⟩

theorem reads_early {c c' : Connection} (hr : Reads cfg c c') {h0 : Hello}
    (hs : c.session = .waitSh h0) :
    ((∃ h, c'.session = .waitSh h) ∨ (∃ n, c'.session = .waitEe n ∧ c'.pending = ByteArray.empty)) ∧
      c'.received = c.received ∧ c'.closed = c.closed := by
  induction hr with
  | refl => exact ⟨Or.inl ⟨_, hs⟩, rfl, rfl⟩
  | @message c1 s' msg rest hc hp hm ht hre ih =>
    obtain ⟨hq, h1, h2⟩ := ih
    refine ⟨?_, h1, h2⟩
    simp only
    rcases hq with ⟨h, hh⟩ | ⟨n, hh, he⟩
    · rw [hh] at ht
      cases ht with
      | handshake fresh hstep =>
        obtain ⟨h0', hearly⟩ := sh_step_out hstep
        have hend : endsRecord msg = true := by
          unfold endsRecord; simp [h0']
        rcases hearly with ⟨h', rfl⟩ | ⟨n', rfl⟩
        · exact Or.inl ⟨h', rfl⟩
        · exact Or.inr ⟨n', rfl, hre hend⟩
    · exfalso
      rw [he] at hp
      have e := congrArg ByteArray.size hp
      rw [ByteArray.size_append] at e
      have := hm.1
      simp only [ByteArray.size_empty] at e
      omega

theorem open_keyed {c : Connection} {n : Negotiated} (hs : c.session = .waitEe n) {r : Record}
    {p : ContentType × ByteArray} (ho : c.openRecord r = .ok p) : r.type = 23 := by
  unfold Connection.openRecord at ho
  rw [hs] at ho
  simp only [Session.serverSecret] at ho
  obtain ⟨k, -, ho⟩ := ok_bind ho
  unfold deprotectRecord at ho
  by_cases h1 : r.fragment.size > Aead.Spec.Tls13.maxCiphertextLength
  · rw [if_pos h1] at ho; cases ho
  rw [if_neg h1] at ho
  by_cases h2 : r.type ≠ ContentType.applicationData.code
  · rw [if_pos h2] at ho; cases ho
  exact not_not.mp h2

/-- A run over plaintext records: the rest of them follow, and the client is early in the
handshake with no application data. -/
theorem plain_run {h : Hello} {b : ByteArray} {c : Connection} (hr : Run cfg h b c) :
    ∀ P, PlainL P → (∃ y, bs P = b ++ y) →
      (∃ z, PlainL z ∧ bs P = b ++ bs z) ∧ c.received = ByteArray.empty ∧ c.closed = false ∧
        Early c.session := by
  induction hr with
  | start => intro P hP _; exact ⟨⟨P, hP, by simp⟩, rfl, rfl, Or.inl ⟨_, rfl⟩⟩
  | @record b c c1 r hc0 ho hrc ih =>
    intro P hP ⟨y, hy⟩
    obtain ⟨⟨z, hz, hbz⟩, hrv, hcl, hearly⟩ := ih P hP ⟨_, by rw [hy, ByteArray.append_assoc]⟩
    have hzs : bs z = encodeRecord r.type r.version r.fragment ++ y := by
      apply cancel_left (a := b)
      rw [← hbz, hy, ByteArray.append_assoc]
    have hzl : z = ofBA (encodeRecord r.type r.version r.fragment) ++ ofBA y := by
      rw [← ofBA_bs z, hzs, ofBA_append]
    cases hz with
    | nil =>
      exfalso
      have := congrArg ByteArray.size hzs
      rw [ByteArray.size_append, enc_size] at this
      simp at this
    | @cons R z1 hR hRt hRl hz1 =>
      have hty := rec_type_eq hzl hR
      -- The next record is `r`, so its octets are `R`; the rest are `z1`.
      have next : ∀ (h256 : r.type < 256) (hf : r.fragment.size < 65536),
          ∃ z, PlainL z ∧ bs P = b ++ encodeRecord r.type r.version r.fragment ++ bs z := by
        intro h256 hf
        obtain ⟨e1, e2⟩ := rec_eq hzl hR h256 hf
        refine ⟨z1, hz1, ?_⟩
        rw [hbz, hzs, e2, bs_ofBA, ByteArray.append_assoc]
      have keyed : ∀ n, c.session = .waitEe n → ∀ p, c.openRecord r = .ok p → False := by
        intro n hn p hp
        have := open_keyed hn hp
        rw [this] at hty
        unfold typeOk at hRt
        omega
      cases hrc with
      | changeCipherSpec ht ha hp =>
        have hsz : r.fragment.size = 1 := by
          unfold acceptChangeCipherSpec at ha
          split_ifs at ha with hq
          have := hq.2.2
          unfold bytesEq at this
          have e := beq_iff_eq.mp this
          have := congrArg Array.size e
          simpa [u8, uintBytes] using this
        exact ⟨next (by rw [ht]; decide) (by omega), hrv, hcl, hearly⟩
      | handshake ht hop hreads hpart =>
        rcases hearly with ⟨h0, hs0⟩ | ⟨n, hn⟩
        · obtain ⟨hf, hty', -⟩ := open_fresh hs0 hop
          obtain ⟨hq, h1, h2⟩ := reads_early hreads (h0 := h0) hs0
          refine ⟨next (by rw [hty']; decide) (by omega), by rw [h1]; exact hrv,
            by rw [h2]; exact hcl, ?_⟩
          rcases hq with ⟨h', e⟩ | ⟨n', e, -⟩
          · exact Or.inl ⟨h', e⟩
          · exact Or.inr ⟨n', e⟩
        · exact (keyed n hn _ hop).elim
      | userCanceled ht hop hp hx hd =>
        rcases hearly with ⟨h0, hs0⟩ | ⟨n, hn⟩
        · obtain ⟨hf, hty', -⟩ := open_fresh hs0 hop
          exact ⟨next (by rw [hty']; decide) (by omega), hrv, hcl, Or.inl ⟨h0, hs0⟩⟩
        · exact (keyed n hn _ hop).elim
      | closeNotify ht hop hp hx hd hh =>
        rw [early_hs hearly] at hh; cases hh
      | applicationData ht hop hp hh =>
        rw [early_hs hearly] at hh; cases hh
  | update hc0 he hu ih =>
    intro P hP hy
    obtain ⟨-, -, -, hearly⟩ := ih P hP hy
    rcases hearly with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [he] at e <;> cases e
  | ignored hc0 ho x ih =>
    intro P hP ⟨y, hy⟩
    obtain ⟨-, -, hcl, -⟩ := ih P hP ⟨_, by rw [hy, ByteArray.append_assoc]⟩
    rw [ho] at hcl; cases hcl

end TlsClient.DualP
